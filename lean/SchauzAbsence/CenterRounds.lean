module

public import SchauzAbsence.Intervals

@[expose] public section

namespace SchauzAbsence.CenterRounds

open SpecGate Rows Intervals
open scoped Classical BigOperators

variable {J K R : Type} [Fintype J] [Fintype K] [Fintype R]

def centerGraphOnly (group : J → K) : SimpleGraph J where
  Adj i j := group i ≠ group j
  symm.symm _ _ h := Ne.symm h
  loopless.irrefl _ h := h rfl

omit [Fintype K] in
/-- Assign ordinary dates to all edges between centers. -/
theorem place [Nonempty R] (group : J → K) (owner : R → J)
    (loads : ∀ j, pop (fun r => owner r = j) ≤ 6)
    (room : ∀ i j, group i ≠ group j → 2*Fintype.card J + 12 ≤ Fintype.card R) :
    ∃ w : R → J → J → Prop, (∀ r i j, w r i j → w r j i) ∧
      (∀ i j, group i ≠ group j ↔ ∃ r, w r i j) ∧
      (∀ r i j, w r i j → owner r ≠ i) ∧
      (∀ r i, pop (w r i) ≤ 1) ∧ (∀ i j r s, w r i j → w s i j → r = s) := by
  classical
  let G := centerGraphOnly group
  let N (e : G.edgeSet) := Finset.univ.filter (fun f : G.edgeSet => Meet e.val f.val)
  let A (e : G.edgeSet) := Finset.univ.filter (fun r => owner r ∉ e.val)
  have space (e : G.edgeSet) : (N e).card ≤ (A e).card ∧ e ∈ N e := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      let a : G.edgeSet := ⟨s(x,y),he⟩
      let hit (i : J) := Finset.univ.filter (fun f : G.edgeSet => i ∈ f.val)
      have bound (i : J) : (hit i).card ≤ Fintype.card J := by
        unfold hit
        rw [Join.incidence_card,← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_univ _
      have sub : N a ⊆ hit x ∪ hit y := by
        intro f hf
        obtain ⟨i,h,k⟩ := (Finset.mem_filter.mp hf).2
        rcases Sym2.mem_iff.mp h with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
      have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (bound x) (bound y)))
      let bad (i) := Finset.univ.filter (fun r => owner r = i)
      have comp : (A a)ᶜ = bad x ∪ bad y := by
        ext r
        simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
          A,a,bad,Sym2.mem_iff,not_not]
      have few : (bad x ∪ bad y).card ≤ 6+6 := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (loads x) (loads y))
      have size := Finset.card_compl_add_card (A a)
      rw [comp] at size
      have := room x y (G.mem_edgeSet.mp he)
      refine ⟨show (N a).card ≤ (A a).card by omega,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩⟩
  have sym (e : G.edgeSet) (_ : e ∈ Finset.univ) (f : G.edgeSet) (_ : f ∈ Finset.univ)
      (h : f ∈ N e) : e ∈ N f := by
    obtain ⟨v,k,l⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,l,k⟩
  obtain ⟨f,ok,proper⟩ := Reservations.greedy Finset.univ N A sym (fun e _ => space e)
  let w (r i j) := ∃ e : G.edgeSet, e.val = s(i,j) ∧ f e = r
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · rintro r i j ⟨e,h,k⟩
    exact ⟨e,h.trans Sym2.eq_swap,k⟩
  · intro i j
    constructor
    · intro ne
      exact ⟨_,⟨s(i,j),G.mem_edgeSet.mpr ne⟩,rfl,rfl⟩
    · rintro ⟨r,e,h,_⟩
      have he := e.property
      rw [h] at he
      exact G.mem_edgeSet.mp he
  · rintro r i j ⟨e,h,rfl⟩ eq
    apply (Finset.mem_filter.mp (ok e (Finset.mem_univ _))).2
    rw [eq,h]
    exact Sym2.mem_mk_left _ _
  · intro r i
    apply atMostOne
    rintro j k ⟨e,h,l⟩ ⟨a,b,c⟩
    have same := proper e (Finset.mem_univ _) a (Finset.mem_univ _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,by rw [h]; exact Sym2.mem_mk_left _ _,
        by rw [b]; exact Sym2.mem_mk_left _ _⟩) (l.trans c.symm)
    have eq := h.symm.trans ((congrArg Subtype.val same).trans b)
    rcases Sym2.eq_iff.mp eq with p | p <;> grind
  · rintro i j r s ⟨e,h,l⟩ ⟨a,b,c⟩
    exact l.symm.trans ((congrArg f (Subtype.ext (h.trans b.symm))).trans c)

structure Layout (group : J → K) (R : Type) [Fintype R] (γ : K ↪ R) where
  w : R → J → J → Prop
  busy : R → J → Prop
  sym : ∀ r i j, w r i j → w r j i
  center : ∀ i j, group i ≠ group j → ∃ r, w r i j
  idle : ∀ i, ¬busy (γ (group i)) i ∧ ∀ j, ¬w (γ (group i)) i j
  single : ∀ r i, (if busy r i then 1 else 0) + pop (w r i) ≤ 1
  even : ∀ r, Even (pop (busy r))

omit [Fintype K] in
theorem layout (group : J → K) (γ : K ↪ R) (idle : R → J → Prop)
    (own : ∀ z, idle (γ (group z)) z)
    (oddJ : Odd (Fintype.card J)) (oddR : ∀ r, Odd (pop (idle r)))
    (w : R → J → J → Prop) (sym : ∀ r i j, w r i j → w r j i)
    (center : ∀ i j, group i ≠ group j ↔ ∃ r, w r i j)
    (avoid : ∀ r i j, w r i j → ¬idle r i) (one : ∀ r i, pop (w r i) ≤ 1)
    (once : ∀ i j r s, w r i j → w s i j → r = s) :
    ∃ A : Layout group R γ, ∀ i, pop (fun r => A.busy r i) + pop (fun r => idle r i) +
      pop (fun j => group i ≠ group j) = Fintype.card R := by
  let busy (r i) := ¬idle r i ∧ ¬∃ j, w r i j
  have tally (r i) :
      (if busy r i then 1 else 0) + (if idle r i then 1 else 0) + pop (w r i) = 1 := by
    have bound := one r i
    by_cases h : ∃ j, w r i j
    · obtain ⟨j,hj⟩ := h
      have pos : 0 < pop (w r i) := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      rw [ite_eq_right (show ¬busy r i from fun k => k.2 ⟨j,hj⟩),ite_eq_right (avoid _ _ _ hj)]
      omega
    have zero : pop (w r i) = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      (fun j k => h ⟨j,(Finset.mem_filter.mp k).2⟩))
    have eq : busy r i ↔ ¬idle r i := ⟨And.left,fun a => ⟨a,h⟩⟩
    by_cases a : idle r i <;> simp [eq,a,zero]
  have even (r) : Even (pop (busy r)) := by
    let G : SimpleGraph J := {
      Adj := w r, symm := ⟨sym r⟩
      loopless := ⟨fun i h => (center i i).mpr ⟨r,h⟩ rfl⟩ }
    have deg (i) : G.degree i = pop (w r i) := by
      rw [← G.card_neighborFinset_eq_degree,pop]
      congr 1
      ext
      simp [G]
    have sum := G.sum_degrees_eq_twice_card_edges
    simp_rw [deg] at sum
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => tally r i)
    have hbusy : ∀ (d : ∀ i, Decidable (busy r i)),
        (∑ i, @ite ℕ (busy r i) (d i) 1 0) = pop (busy r) := fun _ => by
      rw [as_sum]; apply Finset.sum_congr rfl; intro i _; by_cases hb : busy r i <;> simp only [hb, ↓reduceIte]
    have hidle : ∀ (d : ∀ i, Decidable (idle r i)),
        (∑ i, @ite ℕ (idle r i) (d i) 1 0) = pop (idle r) := fun _ => by
      rw [as_sum]; apply Finset.sum_congr rfl; intro i _; by_cases hi : idle r i <;> simp only [hi, ↓reduceIte]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hbusy,hidle,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
    obtain ⟨a,ha⟩ := oddJ
    obtain ⟨b,hb⟩ := oddR r
    exact ⟨pop (busy r)/2,by omega⟩
  refine ⟨⟨w,busy,sym,fun i j => (center i j).mp,fun i => ⟨fun h => h.1 (own i),
    fun j k => avoid _ _ _ k (own i)⟩,fun r i => by
      have h := tally r i
      by_cases hb : busy r i <;> by_cases hi : idle r i <;> simp only [hb,hi,↓reduceIte] at h ⊢ <;> omega,
    even⟩,?_⟩
  intro i
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => tally r i)
  have hbusy : ∀ (d : ∀ r, Decidable (busy r i)),
      (∑ r, @ite ℕ (busy r i) (d r) 1 0) = pop (fun r => busy r i) := fun _ => by
    rw [as_sum]; apply Finset.sum_congr rfl; intro r _; by_cases hb : busy r i <;> simp only [hb, ↓reduceIte]
  have hidle : ∀ (d : ∀ r, Decidable (idle r i)),
      (∑ r, @ite ℕ (idle r i) (d r) 1 0) = pop (fun r => idle r i) := fun _ => by
    rw [as_sum]; apply Finset.sum_congr rfl; intro r _; by_cases hi : idle r i <;> simp only [hi, ↓reduceIte]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hbusy,hidle,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
  have eq : pop (fun j => group i ≠ group j) = ∑ r, pop (w r i) :=
    (Rows.ext (fun j => center i j)).trans (collect (fun j r => w r i j) (once i))
  rw [eq]
  exact h

end SchauzAbsence.CenterRounds
