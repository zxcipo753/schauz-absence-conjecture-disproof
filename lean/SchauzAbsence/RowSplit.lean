module

public import SchauzAbsence.Rows

@[expose] public section

namespace SchauzAbsence.Rows

open SpecGate
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

theorem color {b : ℕ} (M : I → J → Prop) (row : ∀ i, pop (M i) ≤ b)
    (col : ∀ j, pop (fun i => M i j) ≤ b) :
    ∃ f : I → J → ℕ, (∀ i j, M i j → f i j < b) ∧
      (∀ i j k, M i j → M i k → f i j = f i k → j = k) ∧
      (∀ j i k, M i j → M k j → f i j = f k j → i = k) := by
  classical
  obtain ⟨φ,hφ⟩ := BipartiteEdges.coloring (graph M) (bip M) (d := b) (by
    rintro (i | j)
    · rw [left]; exact row i
    · rw [right]; exact col j)
  let e (i : I) (j : J) (h : M i j) : (graph M).edgeSet :=
    ⟨s(Sum.inl i,Sum.inr j),(graph M).mem_edgeSet.mpr h⟩
  let f (i : I) (j : J) := if h : M i j then (φ (e i j h)).val else 0
  have same (i k : I) (j l : J) (h : M i j) (t : M k l) (eq : f i j = f k l)
      (touch : Meet (e i j h).val (e k l t).val) : i = k ∧ j = l := by
    unfold f at eq
    rw [dite_eq_left h,dite_eq_left t] at eq
    have id : e i j h = e k l t := Classical.byContradiction
      fun ne => hφ _ _ ne touch (Fin.ext eq)
    have pairEq : s((Sum.inl i : I ⊕ J),Sum.inr j) = s(Sum.inl k,Sum.inr l) :=
      congrArg Subtype.val id
    rcases Sym2.eq_iff.mp pairEq with a | a
    · exact ⟨Sum.inl.inj a.1,Sum.inr.inj a.2⟩
    · cases a.1
  refine ⟨f,?_,?_,?_⟩
  · intro i j h
    unfold f
    rw [dite_eq_left h]
    exact Fin.isLt _
  · intro i j k h t eq
    exact (same _ _ _ _ h t eq ⟨Sum.inl i,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩).2
  · intro j i k h t eq
    exact (same _ _ _ _ h t eq ⟨Sum.inr j,Sym2.mem_mk_right _ _,Sym2.mem_mk_right _ _⟩).1

theorem demand (M : I → I → Prop) (a b : I → ℕ)
    (balance : ∑ i, a i = ∑ j, b j)
    (row : ∀ i, a i ≤ pop (M i) ∧ Fintype.card I ≤ 4*a i ∧
      Fintype.card I ≤ 4*(pop (M i)-a i))
    (col : ∀ j, b j ≤ pop (fun i => M i j) ∧ Fintype.card I ≤ 4*b j ∧
      Fintype.card I ≤ 4*(pop (fun i => M i j)-b j)) :
    ∃ T : I → I → Prop, (∀ i j, T i j → M i j) ∧
      (∀ i, pop (T i) = a i) ∧ (∀ j, pop (fun i => T i j) = b j) := by
  classical
  let A : Finset (I ⊕ I) := Finset.univ.image Sum.inl
  let B : Finset (I ⊕ I) := Finset.univ.image Sum.inr
  have part : (graph M).IsBipartiteWith (↑A) (↑B) := by
    refine ⟨Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr ?_),?_⟩
    · rintro (i | j) <;> simp [A,B]
    · rintro (i | j) (k | l) h <;> simp [A,B,graph] at h ⊢
  have allV : A ∪ B = Finset.univ := by ext v; cases v <;> simp [A,B]
  let p : I ⊕ I → ℕ
    | .inl i => a i
    | .inr j => pop (fun i => M i j) - b j
  let r : I ⊕ I → ℕ
    | .inl i => pop (M i) - a i
    | .inr j => b j
  have sizes (v) (_ : v ∈ A ∪ B) :
      p v + r v = (graph M).degree v ∧ Fintype.card I ≤ 4*p v ∧ Fintype.card I ≤ 4*r v := by
    cases v with
    | inl i =>
      rw [left]
      exact ⟨Nat.add_sub_of_le (row i).1,(row i).2⟩
    | inr j =>
      rw [right]
      exact ⟨Nat.sub_add_cancel (col j).1,(col j).2.2,(col j).2.1⟩
  have total : (∑ v ∈ A ∪ B, p v) = Fintype.card (graph M).edgeSet := by
    rw [allV,Fintype.sum_sum_type]
    change (∑ i, a i) + _ = _
    rw [balance,← Finset.sum_add_distrib]
    have eq := (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' part).trans
      SimpleGraph.edgeFinset_card
    unfold B at eq
    rw [Finset.sum_image Sum.inr_injective.injOn] at eq
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro j _
    rw [right]
    exact Nat.add_sub_of_le (col j).1
  have order : (A ∪ B).card = 2*Fintype.card I := by simp [allV,two_mul]
  obtain ⟨f,hit,load⟩ := Allocation.orient part order p r total sizes
  let U := Finset.univ.filter (fun e => f e ∈ A)
  obtain ⟨sub,u,v⟩ := picked M U
  refine ⟨pick M U,sub,?_,?_⟩
  · intro i
    have ha : Sum.inl i ∈ A := by simp [A]
    exact (u i).trans ((Split.directed part f hit _ ha).trans
      (load _ (Finset.mem_union_left B ha)))
  · intro j
    have rev : Uᶜ = Finset.univ.filter (fun e => f e ∈ B) := by
      ext e
      cases eq : f e <;> simp [U,eq,A,B]
    have eq := Split.split_count U (Sum.inr j)
    have hb : Sum.inr j ∈ B := by simp [B]
    rw [rev,Split.directed part.symm f hit _ hb,load _ (Finset.mem_union_right A hb),right] at eq
    rw [v]
    change _ + (pop (fun i => M i j) - b j) = _ at eq
    have := (col j).1
    omega

omit [Fintype I] [Fintype J] in
/-- A dense square relation on prescribed subsets has a spanning matching. -/
theorem hall (E : I → J → Prop) (A : Finset I) (B : Finset J) (eq : A.card = B.card)
    (row : ∀ i ∈ A, B.card ≤ 2*(B.filter (E i)).card)
    (col : ∀ j ∈ B, A.card ≤ 2*(A.filter (fun i => E i j)).card) :
    ∃ T : I → J → Prop, (∀ i j, T i j → i ∈ A ∧ j ∈ B ∧ E i j) ∧
      (∀ i j k, T i j → T i k → j = k) ∧ (∀ j i k, T i j → T k j → i = k) ∧
      (∀ i, (∃ j, T i j) ↔ i ∈ A) ∧ (∀ j, (∃ i, T i j) ↔ j ∈ B) := by
  classical
  let N (x : A) := B.filter (E x.val)
  have test (S : Finset ↥A) : S.card ≤ (S.biUnion N).card := by
    by_cases h : 2*S.card ≤ B.card
    · by_cases live : S.Nonempty
      · obtain ⟨i,hi⟩ := live
        have le : (N i).card ≤ (S.biUnion N).card := Finset.card_le_card (Finset.subset_biUnion_of_mem N hi)
        have lb : B.card ≤ 2*(N i).card := row _ i.property
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp live,Finset.card_empty]
        exact Nat.zero_le _
    have cover : B ⊆ S.biUnion N := by
      intro j hj
      by_contra no
      let D := A.filter (fun i => E i j)
      have dis : Disjoint (S.image Subtype.val) D := by
        apply Finset.disjoint_left.mpr
        intro i hi hd
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
        exact no (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hj,(Finset.mem_filter.mp hd).2⟩⟩)
      have sub : S.image Subtype.val ∪ D ⊆ A := by
        refine Finset.union_subset ?_ (Finset.filter_subset _ _)
        intro i hi
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
        exact x.property
      have le := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ Subtype.val_injective] at le
      have lb : A.card ≤ 2*D.card := col _ hj
      omega
    exact (Finset.card_le_univ S).trans ((Fintype.card_coe A).le.trans (eq.le.trans (Finset.card_le_card cover)))
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp test
  let T (i j) := ∃ h : i ∈ A, f ⟨i,h⟩ = j
  have onto : Finset.univ.image f = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp (hf x)).1
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,eq]
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · rintro i j ⟨h,rfl⟩
    exact ⟨h,Finset.mem_filter.mp (hf _)⟩
  · rintro i j k ⟨h,rfl⟩ ⟨_,rfl⟩
    rfl
  · rintro j i k ⟨h,a⟩ ⟨l,b⟩
    exact congrArg Subtype.val (inj (a.trans b.symm))
  · exact fun i => ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
  · intro j
    constructor
    · rintro ⟨i,h,rfl⟩
      exact (Finset.mem_filter.mp (hf _)).1
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show j ∈ Finset.univ.image f by rw [onto]; exact h)
      exact ⟨i.val,i.property,rfl⟩

end SchauzAbsence.Rows
