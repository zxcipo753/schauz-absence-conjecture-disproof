module

public import SchauzAbsence.CycleRound
public import SchauzAbsence.Split

@[expose] public section

namespace SchauzAbsence.Rounding

open SpecGate
open scoped Classical BigOperators

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V] {d : ℕ}

/-- Integer row weights with integral column sums after division by d.
Alternating cycles between the rows and columns preserve both margins. -/
theorem integral (hd : 0 < d) (w : E → V → ℕ) (cap : V → ℕ)
    (row : ∀ e, ∑ v, w e v = d) (col : ∀ v, (∑ e, w e v) = d * cap v) :
    ∃ f : E → V, (∀ e, 0 < w e (f e)) ∧
      ∀ v, (Finset.univ.filter (fun e => f e = v)).card = cap v := by
  classical
  let a (e : E × V) : E ⊕ V := .inl e.1
  let b (e : E × V) : E ⊕ V := .inr e.2
  let u (e : E × V) := w e.1 e.2
  have rows (m : E × V → ℕ) (i : E) :
      CycleRound.net a b (fun e => m e) (.inl i) = ((∑ j, m (i,j) : ℕ) : ℤ) := by
    rw [CycleRound.net,Fintype.sum_prod_type,Finset.sum_comm]
    simp [CycleRound.sign,CycleRound.unit,a,b,mul_ite]
  have cols (m : E × V → ℕ) (j : V) :
      CycleRound.net a b (fun e => m e) (.inr j) = -((∑ i, m (i,j) : ℕ) : ℤ) := by
    rw [CycleRound.net,Fintype.sum_prod_type]
    simp [CycleRound.sign,CycleRound.unit,a,b,mul_ite,Finset.sum_neg_distrib]
  have bound (e : E × V) : u e ≤ d :=
    (Finset.single_le_sum (f := w e.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e.2)).trans_eq (row e.1)
  have balance : ∀ x, (d : ℤ) ∣ CycleRound.net a b (fun e => u e) x := by
    rintro (i|j)
    · rw [rows]
      unfold u
      simpa only [row] using dvd_refl (d : ℤ)
    · rw [cols]
      unfold u
      rw [col,Nat.cast_mul]
      exact dvd_neg.mpr (dvd_mul_right _ _)
  obtain ⟨m,zero,full,eq⟩ := CycleRound.round a b u bound balance
  have rm (i : E) : ∑ j, m (i,j) = d := by
    have h := eq (.inl i)
    rw [rows,rows] at h
    unfold u at h
    rw [row] at h
    exact_mod_cast h
  have cm (j : V) : ∑ i, m (i,j) = d * cap j := by
    have h := eq (.inr j)
    rw [cols,cols,neg_inj] at h
    unfold u at h
    rw [col] at h
    exact_mod_cast h
  have pick (i : E) : ∃ j, m (i,j) = d := by
    by_contra! h
    have no := Finset.sum_eq_zero (s := Finset.univ) (f := fun j => m (i,j))
      (fun j _ => (full _).resolve_right (h j))
    have := rm i
    omega
  choose f hf using pick
  refine ⟨f,fun i => ?_,fun j => ?_⟩
  · by_contra! no
    have h := zero (i,f i) (Nat.eq_zero_of_le_zero no)
    have := hf i
    omega
  · have each (i : E) : m (i,j) = if f i = j then d else 0 := by
      by_cases h : f i = j
      · rw [ite_eq_left h,← h,hf]
      rw [ite_eq_right h]
      have t := (Finset.add_sum_erase Finset.univ (fun v => m (i,v))
        (Finset.mem_univ (f i))).trans (rm i)
      rw [hf] at t
      have le := Finset.single_le_sum (s := Finset.univ.erase (f i))
        (f := fun v => m (i,v)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩)
      omega
    have target := cm j
    simp_rw [each] at target
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ d] at target
    exact Nat.eq_of_mul_eq_mul_left hd target

/-- One extra row per column rounds its load up. Unused weight flows
to the final column. Removing the auxiliary rows cuts the alternating
cycles at the flexible columns into paths. Every original column then
lies strictly within one unit of its prescribed load. -/
theorem round_rows (hd : 0 < d) (w : E → V → ℕ) (row : ∀ e, ∑ v, w e v = d) :
    ∃ f : E → V, (∀ e, 0 < w e (f e)) ∧ ∀ v,
      let n := (Finset.univ.filter (fun e => f e = v)).card
      d*n < (∑ e, w e v) + d ∧ (∑ e, w e v) < d*n + d := by
  classical
  let load (v) := ∑ e, w e v
  let m (v) := (load v + d - 1)/d
  let gap (v) := d*m v - load v
  have bounds (v : V) : load v + gap v = d*m v ∧ gap v < d := by
    have h := Nat.mod_add_div (load v+d-1) d
    have l := Nat.mod_lt (load v+d-1) hd
    unfold gap m
    omega
  let W : E ⊕ V → Option V → ℕ
    | .inl _,none => 0
    | .inl e,some v => w e v
    | .inr v,none => d-gap v
    | .inr u,some v => if u = v then gap u else 0
  have rows (x : E ⊕ V) : ∑ j, W x j = d := by
    rw [Fintype.sum_option]
    cases x with
    | inl e => simpa [W] using row e
    | inr u => simpa [W] using Nat.sub_add_cancel (bounds u).2.le
  have cols (v : V) : (∑ x, W x (some v)) = d*m v := by
    rw [Fintype.sum_sum_type]
    simpa [W,load] using (bounds v).1
  let cap : Option V → ℕ
    | none => Fintype.card (E ⊕ V) - ∑ v, m v
    | some v => m v
  have all (j : Option V) : (∑ x, W x j) = d*cap j := by
    cases j with
    | some v => exact cols v
    | none =>
      have total : (∑ j, ∑ x, W x j) = d * Fintype.card (E ⊕ V) := by
        rw [Finset.sum_comm]
        simp [rows,Nat.mul_comm]
      rw [Fintype.sum_option] at total
      simp_rw [cols] at total
      rw [← Finset.mul_sum] at total
      change _ = d * (_ - _)
      rw [Nat.mul_sub,← total,Nat.add_sub_cancel]
  obtain ⟨g,pos,quota⟩ := integral hd W cap rows all
  have original (e : E) : ∃ v, g (.inl e) = some v := by
    have h := pos (.inl e)
    cases eq : g (.inl e) with
    | none => rw [eq] at h; exact False.elim ((Nat.lt_irrefl 0) h)
    | some v => exact ⟨v,rfl⟩
  choose f hf using original
  refine ⟨f,fun e => ?_,?_⟩
  · have h := pos (.inl e)
    rw [hf] at h
    exact h
  intro v
  let n := (Finset.univ.filter (fun e => f e = v)).card
  let A := Finset.univ.filter (fun u => g (.inr u) = some v)
  have eq : n + A.card = m v := by
    have h := quota (some v)
    rw [Finset.card_filter,Fintype.sum_sum_type] at h
    simpa only [n,A,Finset.card_filter,hf,Option.some.injEq,cap] using h
  have only (u : V) (hu : u ∈ A) : u = v ∧ 0 < gap v := by
    have h := pos (.inr u)
    rw [(Finset.mem_filter.mp hu).2] at h
    by_cases same : u = v
    · subst u
      exact ⟨rfl,by simpa [W] using h⟩
    · simp [W,same] at h
  obtain ⟨balance,small⟩ := bounds v
  rw [← eq,Nat.mul_add] at balance
  change d*n < load v + d ∧ load v < d*n+d
  by_cases ha : A.Nonempty
  · obtain ⟨u,hu⟩ := ha
    have h := only u hu
    have card : A.card = 1 := Finset.card_eq_one.mpr ⟨v,by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun hx => (only x hx).1,fun e => e.symm ▸ (h.1 ▸ hu : v ∈ A)⟩⟩
    rw [card,Nat.mul_one] at balance
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.card_empty,Nat.mul_zero] at balance
    omega

theorem proportional {t : ℕ} (hd : 0 < d) (ht : t ≤ d) (S : SimpleGraph V)
    (bip : S.IsBipartite) :
    ∃ T : Finset S.edgeSet, ∀ v,
      d*edgeDegree T v < t*S.degree v + d ∧ t*S.degree v < d*edgeDegree T v + d := by
  classical
  obtain ⟨C⟩ := bip
  let A := Finset.univ.filter (fun v => C v = 0)
  have part : S.IsBipartiteWith (↑A) (↑Aᶜ) := by
    refine ⟨Finset.disjoint_coe.mpr disjoint_compl_right,?_⟩
    intro u v h
    have two : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) := by decide
    simpa [A] using two _ _ (C.valid h)
  let weight (v : V) := if v ∈ A then t else d-t
  let w (e : S.edgeSet) (v : V) := if v ∈ e.val then weight v else 0
  have row (e : S.edgeSet) : ∑ v, w e v = d := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have adj := S.mem_edgeSet.mp he
      have eq : (Finset.univ.filter (fun v => v ∈ s(x,y))) = {x,y} := by
        ext v
        simp [Sym2.mem_iff]
      change (∑ v, if v ∈ s(x,y) then weight v else 0) = d
      rw [← Finset.sum_filter,eq,Finset.sum_insert (by simpa using adj.ne),Finset.sum_singleton]
      rcases part.mem_of_adj adj with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · unfold weight
        rw [ite_eq_left (Finset.mem_coe.mp hx), ite_eq_right (Finset.mem_compl.mp (Finset.mem_coe.mp hy))]
        omega
      · unfold weight
        rw [ite_eq_right (Finset.mem_compl.mp (Finset.mem_coe.mp hx)), ite_eq_left (Finset.mem_coe.mp hy)]
        omega
  obtain ⟨f,pos,near⟩ := round_rows hd w row
  have hit (e : S.edgeSet) : f e ∈ e.val := by
    by_contra bad
    have h := pos e
    simp [w,bad] at h
  let T := Finset.univ.filter (fun e => f e ∈ A)
  refine ⟨T,?_⟩
  intro v
  have h := near v
  have col : (∑ e, w e v) = weight v * S.degree v := by
    unfold w
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Join.incidence_card,Nat.mul_comm]
  dsimp only at h
  rw [col] at h
  by_cases hv : v ∈ A
  · unfold weight at h
    rw [ite_eq_left hv,← Split.directed part f hit v hv] at h
    exact h
  · have rev : Tᶜ = Finset.univ.filter (fun e => f e ∈ Aᶜ) := by ext; simp [T]
    unfold weight at h
    rw [ite_eq_right hv,← Split.directed part.symm f hit v (Finset.mem_compl.mpr hv),← rev] at h
    have sum := congrArg (fun x => d*x) (Split.split_count T v)
    rw [Nat.mul_add] at sum
    rw [Nat.sub_mul] at h
    have bound := Nat.mul_le_mul_right (S.degree v) ht
    omega

end SchauzAbsence.Rounding
