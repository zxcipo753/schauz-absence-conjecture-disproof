module

public import SchauzAbsence.CenterRounds

@[expose] public section

namespace SchauzAbsence.GroupPlan

open SpecGate Intervals CenterRounds Rows
open scoped Classical BigOperators

variable {p d : ℕ}

def bonus (a z : GroupCenter p) := if z = a then ε p else 0
def quota (a z : GroupCenter p) := 5 + fourth p z.1 - bonus a z
abbrev Ordinary (a : GroupCenter p) := Σ z : GroupCenter p, Fin (quota a z)
abbrev Dates (a : GroupCenter p) := Fin p ⊕ Ordinary a
def γ (a : GroupCenter p) : Fin p ↪ Dates a := ⟨Sum.inl,Sum.inl_injective⟩

def idle (a : GroupCenter p) : Dates a → GroupCenter p → Prop
  | .inl j,z => z.1 = j ∨ (fourth p j = 1 ∧ z = a)
  | .inr r,z => r.1 = z

theorem small (i : Fin p) : fourth p i ≤ 1 := by unfold fourth; split <;> decide
theorem tiny (p) : ε p ≤ 1 := by unfold ε; split <;> decide

theorem owner (a z : GroupCenter p) :
    pop (fun r : Ordinary a => r.1 = z) = quota a z := by
  rw [as_sum,Fintype.sum_sigma]
  trans ∑ x : GroupCenter p, if x = z then quota a x else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = z <;> simp [hx]
  · simp

theorem zero (a : GroupCenter p) (ha : a.1.val = 0) : fourth p a.1 = 0 := by
  unfold fourth
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h.2
    omega
  rfl

theorem idleDates (hp : 0 < p) (a : GroupCenter p) (ha : a.1.val = 0) (z : GroupCenter p) :
    pop (fun r => idle a r z) = 6 + fourth p z.1 := by
  have extra : pop (fun j : Fin p => fourth p j = 1 ∧ z = a) = bonus a z := by
    rw [as_sum]
    by_cases eq : z = a
    · rw [bonus,ite_eq_left eq,← fourth_sum hp]
      apply Finset.sum_congr rfl
      intro i _
      have := small i
      by_cases hi : fourth p i = 1
      · simp [eq,hi]
      · simp [eq,hi]; omega
    · simp [eq,bonus]
  have base : pop (fun j : Fin p => z.1 = j) = 1 := by
    rw [pop]
    trans ({z.1} : Finset (Fin p)).card
    · congr 1; ext j; simp [eq_comm]
    · simp
  have dis (i : Fin p) (h : z.1 = i) (k : fourth p i = 1 ∧ z = a) : False := by
    subst i
    obtain ⟨e,rfl⟩ := k
    rw [zero _ ha] at e
    contradiction
  rw [countSum]
  change pop (fun j : Fin p => z.1 = j ∨ fourth p j = 1 ∧ z = a) +
    pop (fun r : Ordinary a => r.1 = z) = _
  rw [Rows.join dis,base,extra,owner,quota]
  have : bonus a z ≤ 1 := by unfold bonus; split; exact tiny p; decide
  omega

theorem idleCenters (a : GroupCenter p) (ha : a.1.val = 0) (r : Dates a) : Odd (pop (idle a r)) := by
  cases r with
  | inl j =>
    have dis (z : GroupCenter p) (h : z.1 = j) (k : fourth p j = 1 ∧ z = a) : False := by
      subst j
      obtain ⟨e,rfl⟩ := k
      rw [zero _ ha] at e
      contradiction
    change Odd (pop (fun z : GroupCenter p => z.1 = j ∨ fourth p j = 1 ∧ z = a))
    rw [Rows.join dis,members]
    by_cases h : fourth p j = 1
    · have h' : pop (fun z => fourth p j = 1 ∧ z = a) = 1 := by
        rw [pop]
        trans ({a} : Finset (GroupCenter p)).card
        · congr 1; ext z; simp [h]
        · simp
      rw [h',h]
      decide
    · have h' : pop (fun z => fourth p j = 1 ∧ z = a) = 0 := by simp [pop,h]
      rw [h',show fourth p j = 0 by have := small j; omega]
      decide
  | inr r =>
    have eq : pop (idle a (.inr r)) = 1 := by
      rw [pop]
      trans ({r.1} : Finset (GroupCenter p)).card
      · congr 1; ext z; simp [idle,eq_comm]
      · simp
    rw [eq]
    decide

theorem size (hp : 0 < p) (a : GroupCenter p) :
    Fintype.card (Ordinary a) = 15*p+8*ε p := by
  have total : (∑ z : GroupCenter p, (4+fourth p z.1)) = groupedDeficit p := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,groupedDeficit]
  have sum : (∑ z, bonus a z) = ε p := by simp [bonus]
  have count (z) : quota a z + bonus a z = (4+fourth p z.1)+1 := by
    have : bonus a z ≤ 1 := by unfold bonus; split; exact tiny p; decide
    unfold quota
    omega
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => count z)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,total,sum,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,mul_one,deficit hp] at eq
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h : Fintype.card (GroupCenter p) = 3*p+ε p := number hp
  omega

theorem card (hp : 0 < p) (a : GroupCenter p) : Fintype.card (Dates a) = 16*p+8*ε p := by
  rw [Fintype.card_sum,Fintype.card_fin,size hp]
  omega

theorem assign (hp : 0 < p) (a : GroupCenter p) (ha : a.1.val = 0) :
    ∃ A : Layout (fun z : GroupCenter p => z.1) (Dates a) (γ a),
      ∀ z, pop (fun r => A.busy r z) + groupH p + 3 = Fintype.card (Dates a) := by
  classical
  let _ : Nonempty (Ordinary a) := Fintype.card_pos_iff.mp (by rw [size hp]; omega)
  have count (z : GroupCenter p) : pop (fun r : Ordinary a => r.1 = z) ≤ 6 := by
    rw [owner,quota]
    have := small z.1
    omega
  have space (i j : GroupCenter p) (ne : i.1 ≠ j.1) :
      2*Fintype.card (GroupCenter p) + 12 ≤ Fintype.card (Ordinary a) := by
    have : 2 ≤ p := by
      by_contra! h
      exact ne (Fin.ext (by omega))
    have k : Fintype.card (GroupCenter p) = 3*p+ε p := number hp
    rw [size hp]
    omega
  obtain ⟨w,sym,all,away,matchW,once⟩ := place (fun z : GroupCenter p => z.1)
    (fun r : Ordinary a => r.1) count space
  let W : Dates a → GroupCenter p → GroupCenter p → Prop
    | .inl _,_,_ => False
    | .inr r,i,j => w r i j
  have sym' (r i j) : W r i j → W r j i := by
    cases r
    · exact id
    · exact sym _ _ _
  have complete (i j : GroupCenter p) : i.1 ≠ j.1 ↔ ∃ r, W r i j := by
    rw [all]
    exact ⟨fun ⟨r,h⟩ => ⟨.inr r,h⟩,by rintro ⟨r | r,h⟩; exact False.elim h; exact ⟨r,h⟩⟩
  have no (r i j) : W r i j → ¬idle a r i := by
    cases r
    · exact fun h => False.elim h
    · exact away _ _ _
  have few (r i) : pop (W r i) ≤ 1 := by
    cases r
    · simp [pop,W]
    · exact matchW _ _
  have once' (i j r s) (h : W r i j) (k : W s i j) : r = s := by
    cases r <;> cases s
    · exact False.elim h
    · exact False.elim h
    · exact False.elim k
    · exact congrArg Sum.inr (once _ _ _ _ h k)
  obtain ⟨A,eq⟩ := layout (fun z : GroupCenter p => z.1) (γ a) (idle a)
    (fun _ => .inl rfl) (odd hp) (idleCenters a ha) W sym' complete no few once'
  refine ⟨A,?_⟩
  intro z
  have h := eq z
  rw [idleDates hp a ha] at h
  have sum := Rows.compl (fun j : GroupCenter p => j.1 = z.1)
  rw [members] at sum
  have e : pop (fun j : GroupCenter p => z.1 ≠ j.1) = pop (fun j : GroupCenter p => ¬j.1 = z.1) :=
    Rows.ext (fun _ => ne_comm)
  rw [e] at h
  unfold groupH
  omega

noncomputable def edits (p d : ℕ) :=
  (d-groupedDeficit p)/2 + groupLoss (fun z : GroupCenter p => z.1) - 2*groupH p

theorem half_complement {I : Type} [Fintype I] {P Q : I → Prop}
    (sub : ∀ i, Q i → P i) (half : 2*pop Q = pop P) :
    pop (fun i => P i ∧ ¬Q i) = pop Q := by
  have eq : pop P = pop Q + pop (fun i => P i ∧ ¬Q i) := by
    rw [← Rows.join (p := Q) (q := fun i => P i ∧ ¬Q i) (fun _ h k => k.2 h)]
    exact Rows.ext (fun i => by have := sub i; tauto)
  omega

theorem geometry_bound (hd : 14*(groupH p+1) ≤ d) : 12*(groupH p+1) ≤ d := by omega

theorem plan (hp : 0 < p) (hd : 14*(groupH p+1) ≤ d) (div : 6 ∣ d)
    (a : GroupCenter p) (ha : a.1.val = 0) :
    Nonempty (Calendar.Plan (system p d hp (geometry_bound hd)) (Dates a) (edits p d) (edits p d+groupH p)) := by
  classical
  obtain ⟨A,deg⟩ := assign hp a ha
  have n : groupH p = 3*p+ε p := number hp
  have h := card hp a
  have limit := tiny p
  have hd' := parity hp (geometry_bound hd) div
  obtain ⟨x,hx⟩ := odd hp
  have pal : Fintype.card (Dates a) + 2*(edits p d+groupH p) = d := by
    unfold edits
    rw [deficit hp,floors hp]
    omega
  have evenR (z) : Even (pop (fun r => A.busy r z)) := by
    have := deg z
    exact ⟨pop (fun r => A.busy r z)/2,by omega⟩
  obtain ⟨U,sub,ur,uc⟩ := Rows.halve A.busy A.even evenR
  let V (r z) := A.busy r z ∧ ¬U r z
  have row (r) : pop (U r) = pop (V r) := (half_complement (sub r) (ur r)).symm
  have col (z) : pop (fun r => V r z) = pop (fun r => U r z) :=
    half_complement (fun r => sub r z) (uc z)
  have restU (z) : Calendar.rest (groupActive p d) U z = edits p d+groupH p := by
    rw [Calendar.rest,active_count hp (geometry_bound hd)]
    have := deg z
    have := uc z
    omega
  have restV (z) : Calendar.rest (groupActive p d) V z = edits p d+groupH p := by
    rw [Calendar.rest,col]
    exact restU z
  obtain ⟨T,_,t⟩ := Finset.exists_subset_card_eq
    (show x ≤ (Finset.univ : Finset (GroupCenter p)).card by
      rw [Finset.card_univ]; change x ≤ groupH p; omega)
  let side (z : GroupCenter p) := z ∈ T
  have y : pop side = x := by simp [pop,side,t]
  have y' : pop (fun z => ¬side z) = x+1 := by
    have eq := Rows.compl side
    change pop side + _ = groupH p at eq
    omega
  have room (z) : groupH p + 1 + pop (fun r => U r z) ≤ pop (groupActive p d z) := by
    rw [active_count hp (geometry_bound hd)]
    have := deg z
    have := uc z
    omega
  refine ⟨{ γ := γ a, u := U, v := V, w := A.w, sym := A.sym, center := A.center
            idle := ?_, single := ?_, even := row, side := side, palette := ?_, small := ?_
            centers := ?_, dense := ?_, roomU := room, roomV := ?_, cap := ?_, balance := ?_
            space := ?_ }⟩
  · intro z
    exact ⟨fun h => (A.idle z).1 (sub _ _ h), fun h => (A.idle z).1 h.1,(A.idle z).2⟩
  · intro r z
    have := A.single r z
    have := sub r z
    unfold V
    split_ifs <;> grind
  · rw [Fintype.card_fin]
    exact pal
  · rw [Fintype.card_fin]
    change edits p d + groupH p ≤ d
    omega
  · rw [Fintype.card_fin]
    change 3*groupH p ≤ d
    omega
  · intro r
    rw [Fintype.card_fin]
    change 2*(groupH p+Fintype.card (Dates a)) + pop (U r) ≤ d
    have le : pop (A.busy r) ≤ groupH p := Finset.card_le_univ _
    have := ur r
    omega
  · intro z
    rw [col]
    exact room z
  · intro z
    exact ⟨le_of_eq (restU z),le_of_eq (restV z)⟩
  · let b := edits p d + groupH p
    have sum (q : GroupCenter p → Prop) (dec : ∀ z, Decidable (q z)) :
        (∑ z, @ite ℕ (q z) (dec z) b 0) = pop q * b := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,pop]
      congr 2
      ext z
      simp
    have hact : (system p d hp (by omega)).active = groupActive p d := rfl
    simp_rw [hact,restU,restV]
    rw [sum side,sum (fun z => ¬side z),y,y',Nat.add_mul,one_mul]
  · rw [Fintype.card_fin,y,y']
    omega

end SchauzAbsence.GroupPlan
