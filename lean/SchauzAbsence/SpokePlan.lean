module

public import SchauzAbsence.Connector

@[expose] public section

namespace SchauzAbsence.SpokePlan

open SpecGate Deletion Connector
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {P : Fin 3 → Finset ℕ} {d t q k : ℕ}

structure Plan (I : Type*) [Fintype I] (P : Fin 3 → Finset ℕ)
    (q : ℕ) (used : Finset ℕ) (budget : ℕ) where
  left : I → ℕ
  right : I → ℕ
  left_ok : ∀ i, left i ∈ (P 1 ∪ ordinary P q) \ used
  right_ok : ∀ i, right i ∈ (P 0 ∪ ordinary P q) \ used
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  cross : ∀ i j, left i ≠ right j
  changes : Finset I
  mark : ∀ i, i ∈ changes ↔ left i ∉ P 1 ∧ right i ∉ P 0
  bound : changes.card ≤ budget

theorem place (A : Finset I) (U D : Finset ℕ) (dis : Disjoint U D)
    (up : A.card ≤ U.card) (low : Aᶜ.card ≤ D.card) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, (i ∈ A → f i ∈ U) ∧ (i ∉ A → f i ∈ D) := by
  classical
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥U) (by simpa using up)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(Aᶜ)) (β := ↥D)
    (by rw [Fintype.card_coe, Fintype.card_coe]; exact low)
  let f (i : I) := if h : i ∈ A then (u ⟨i,h⟩).val else (v ⟨i,Finset.mem_compl.mpr h⟩).val
  have ok (i) : (i ∈ A → f i ∈ U) ∧ (i ∉ A → f i ∈ D) := by
    constructor
    · intro h
      unfold f
      rw [dite_eq_left h]
      exact Subtype.property _
    · intro h
      unfold f
      rw [dite_eq_right h]
      exact Subtype.property _
  refine ⟨f,?_,ok⟩
  intro i j eq
  by_cases a : i ∈ A <;> by_cases b : j ∈ A
  · unfold f at eq
    rw [dite_eq_left a,dite_eq_left b] at eq
    exact congrArg Subtype.val (u.injective (Subtype.ext eq))
  · exact False.elim (Finset.disjoint_left.mp dis ((ok i).1 a) (eq ▸ (ok j).2 b))
  · exact False.elim (Finset.disjoint_left.mp dis ((ok j).1 b) (eq ▸ (ok i).2 a))
  · unfold f at eq
    rw [dite_eq_right a,dite_eq_right b] at eq
    exact congrArg Subtype.val (v.injective (Subtype.ext eq))

theorem cover (I : Type*) [Fintype I] (u v : ℕ) :
    ∃ A B : Finset I, A.card = min u (Fintype.card I) ∧ B.card = min v (Fintype.card I) ∧
      (A ∪ B)ᶜ.card ≤ Fintype.card I - (u+v) := by
  classical
  let m := Fintype.card I
  obtain ⟨A,_,a⟩ := Finset.exists_subset_card_eq
    (show min u m ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; exact min_le_right _ _)
  obtain ⟨C,sub,c⟩ := Finset.exists_subset_card_eq (show min v Aᶜ.card ≤ Aᶜ.card from min_le_right _ _)
  obtain ⟨B,extend,_,b⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C)
    (show C.card ≤ min v m by rw [c,Finset.card_compl]; unfold m; omega)
    (show min v m ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; exact min_le_right _ _)
  have dis : Disjoint A C :=
    Finset.disjoint_left.mpr (fun _ ha hc => Finset.mem_compl.mp (sub hc) ha)
  have less := Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl A) extend)
  rw [Finset.card_union_of_disjoint dis] at less
  refine ⟨A,B,a,b,?_⟩
  rw [Finset.card_compl] at c ⊢
  unfold m at a
  omega

theorem make (I : Type*) [Fintype I] (B : RoundBlocks t (d+2*t) P) (used : Finset ℕ)
    (total : used.card + 2*Fintype.card I = d) (limit : k ≤ t)
    (rest : used.card ≤ d-t+k) (cut : (used ∩ double P).card = k)
    (legal : ∀ a ∈ used, a < d+2*t ∧ a ∉ P 2) :
    Nonempty (Plan I P (d+2*t) used (Fintype.card I+k-2*t)) := by
  classical
  let U := P 1 \ used
  let V := P 0 \ used
  let D := ordinary P (d+2*t) \ used
  have eqUV : U.card + V.card + k = 2*t := by
    have eq : double P \ used = V ∪ U := by ext; simp only [V,U,double,Finset.mem_sdiff,Finset.mem_union]; tauto
    have dis : Disjoint V U := Disjoint.mono (Finset.sdiff_subset) (Finset.sdiff_subset)
      (B.disjoint 0 1 (by decide))
    have h := Finset.card_sdiff_add_card_inter (double P) used
    rw [eq,Finset.card_union_of_disjoint dis,Finset.inter_comm,cut,double_size B] at h
    omega
  have u : U.card ≤ t := (Finset.card_le_card Finset.sdiff_subset).trans (B.size 1).le
  have v : V.card ≤ t := (Finset.card_le_card Finset.sdiff_subset).trans (B.size 0).le
  have eqD : D.card + used.card = d-t+k := by
    have eq : used \ double P = ordinary P (d+2*t) ∩ used := by
      ext a
      constructor
      · intro h
        obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (legal a ha).1,
          fun hs => (Finset.mem_union.mp hs).elim hn (legal a ha).2⟩,ha⟩
      · intro h
        obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
        exact Finset.mem_sdiff.mpr ⟨hb,fun hs => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ hs)⟩
    have a := Finset.card_sdiff_add_card_inter used (double P)
    rw [cut,eq] at a
    have b := Finset.card_sdiff_add_card_inter (ordinary P (d+2*t)) used
    rw [size B] at b
    unfold D
    omega
  obtain ⟨A,C,hA,hC,hAC⟩ := cover I U.card V.card
  have room : Aᶜ.card + Cᶜ.card ≤ D.card := by
    rw [Finset.card_compl,Finset.card_compl]
    omega
  obtain ⟨D₁,sub,count⟩ := Finset.exists_subset_card_eq (show Aᶜ.card ≤ D.card by omega)
  have ud (i : Fin 3) : Disjoint (P i \ used) D := Finset.disjoint_left.mpr
    (fun _ a b => outside (Finset.mem_sdiff.mp b).1 i (Finset.mem_sdiff.mp a).1)
  obtain ⟨l,li,hl⟩ := place A U D₁ (Disjoint.mono_right sub (ud 1)) (hA.le.trans (min_le_left _ _)) count.ge
  obtain ⟨r,ri,hr⟩ := place C V (D \ D₁) (Disjoint.mono_right Finset.sdiff_subset (ud 0))
    (hC.le.trans (min_le_left _ _)) (by rw [Finset.card_sdiff_of_subset sub]; omega)
  have hl' (i) : l i ∈ U ∨ l i ∈ D₁ := (em (i ∈ A)).imp (hl i).1 (hl i).2
  have hr' (i) : r i ∈ V ∨ r i ∈ D \ D₁ := (em (i ∈ C)).imp (hr i).1 (hr i).2
  refine ⟨⟨l,r,?_,?_,li,ri,?_,(A ∪ C)ᶜ,?_,?_⟩⟩
  · intro i
    have h := (hl' i).imp_right (fun k => sub k)
    simp only [U,D,Finset.mem_sdiff,Finset.mem_union] at h ⊢
    tauto
  · intro i
    have h := (hr' i).imp_right (fun k => (Finset.mem_sdiff.mp k).1)
    simp only [V,D,Finset.mem_sdiff,Finset.mem_union] at h ⊢
    tauto
  · intro i j eq
    rcases hl' i with a | a <;> rcases hr' j with b | b
    · exact Finset.disjoint_left.mp (B.disjoint 1 0 (by decide)) (Finset.mem_sdiff.mp a).1
        (eq ▸ (Finset.mem_sdiff.mp b).1)
    · exact Finset.disjoint_left.mp (ud 1) a (eq ▸ (Finset.mem_sdiff.mp b).1)
    · exact Finset.disjoint_left.mp (ud 0) b (eq ▸ sub a)
    · exact (Finset.mem_sdiff.mp b).2 (eq ▸ a)
  · intro i
    rw [Finset.mem_compl,Finset.mem_union,not_or]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨outside (Finset.mem_sdiff.mp (sub ((hl i).2 a))).1 1,
        outside (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ((hr i).2 b)).1).1 0⟩
    · rintro ⟨a,b⟩
      exact ⟨fun h => a (Finset.mem_sdiff.mp ((hl i).1 h)).1,
        fun h => b (Finset.mem_sdiff.mp ((hr i).1 h)).1⟩
  · omega

end SchauzAbsence.SpokePlan
