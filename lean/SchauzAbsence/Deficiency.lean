module

public import SchauzAbsence.Transition

@[expose] public section

namespace SchauzAbsence.Deficiency

open SpecGate
open scoped Classical BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W] {S : SimpleGraph W}

def incident (T : Finset S.edgeSet) (v : W) := T.filter fun e => v ∈ e.val

omit [Fintype W] [DecidableEq W] in
theorem at_two (e : S.edgeSet) (x y z : W) (hx : x ∈ e.val) (hy : y ∈ e.val)
    (hz : z ∈ e.val) (ne : x ≠ y) : z = x ∨ z = y := by
  rw [(Sym2.mem_and_mem_iff ne).mp ⟨hx,hy⟩] at hz
  exact Sym2.mem_iff.mp hz

/-- Grow a capacitated matching from a specified feasible subset. -/
theorem maximal_extension (Z : Finset W) (m : W → ℕ) (t : ℕ) (F U : Finset S.edgeSet)
    (sub : F ⊆ U) (ok : BMatching Z m t F) :
    ∃ T : Finset S.edgeSet, F ⊆ T ∧ T ⊆ U ∧ BMatching Z m t T ∧
      ∀ e ∈ U, e ∉ T → ∃ v ∈ e.val, edgeDegree T v = portCapacity Z m t v := by
  classical
  let sets := Finset.univ.filter (fun T => F ⊆ T ∧ T ⊆ U ∧ BMatching Z m t T)
  have mem : F ∈ sets := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _,sub,ok⟩
  obtain ⟨T,hT,maximal⟩ := Finset.exists_max_image sets Finset.card ⟨F,mem⟩
  obtain ⟨f,g,h⟩ := (Finset.mem_filter.mp hT).2
  refine ⟨T,f,g,h,?_⟩
  intro e he out
  by_contra! spare
  have legal : BMatching Z m t (insert e T) := by
    intro v
    have le := h v
    by_cases hv : v ∈ e.val
    · have lt := lt_of_le_of_ne le (spare v hv)
      unfold edgeDegree at lt ⊢
      rw [Finset.filter_insert,ite_eq_left hv]
      exact (Finset.card_insert_le _ _).trans lt
    · simpa only [edgeDegree,Finset.filter_insert,ite_eq_right hv] using le
  have k := maximal (insert e T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    f.trans (Finset.subset_insert _ _),Finset.insert_subset he g,legal⟩)
  rw [Finset.card_insert_of_notMem out] at k
  omega

/-- A is the set of special games. C consists of those games in A
that do not require a deletion on the connector. Start with all clean
center edges, and allow every center edge but only clean links. -/
theorem lower (Z : Finset W) (m : W → ℕ) (t : ℕ) (A C : Finset S.edgeSet)
    (sub : C ⊆ A) (enough : ∀ y ∉ Z, t ≤ edgeDegree A y)
    (initial : BMatching Z m t (C.filter (fun e => ∀ v ∈ e.val, v ∉ Z)))
    (loss : W → ℕ)
    (localCost : ∀ z ∈ Z, (m z-2*t) + (edgeDegree C z - portCapacity Z m t z) ≤ loss z) :
    repairFormula S Z m t ≤ (A \ C).card + ∑ z ∈ Z, loss z := by
  classical
  let inner (e : S.edgeSet) := ∀ v ∈ e.val, v ∉ Z
  let U := A.filter (fun e => inner e ∨ e ∈ C)
  have start : C.filter inner ⊆ U := fun _ he =>
    Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp he).1,.inl (Finset.mem_filter.mp he).2⟩
  obtain ⟨T,keep,eligible,ok,blocked⟩ := maximal_extension Z m t _ U start initial
  have ta : T ⊆ A := eligible.trans (Finset.filter_subset _ _)
  let missing (y : W) := if edgeDegree T y < t then incident (A \ T) y else ∅
  have info (y : W) (e : S.edgeSet) (h : e ∈ missing y) :
      edgeDegree T y < t ∧ y ∈ e.val ∧ e ∈ A ∧ e ∉ T := by
    unfold missing at h
    split at h
    · obtain ⟨he,hy⟩ := Finset.mem_filter.mp h
      exact ⟨by assumption,hy,Finset.mem_sdiff.mp he⟩
    · simp at h
  have demand (y : W) (hy : y ∈ Zᶜ) : t ≤ edgeDegree T y + (missing y).card := by
    by_cases h : edgeDegree T y < t
    · unfold missing
      rw [ite_eq_left h]
      have eq : incident (A \ T) y = incident A y \ incident T y := by
        ext e
        simp only [incident,Finset.mem_filter,Finset.mem_sdiff]
        tauto
      have sm : incident T y ⊆ incident A y := Finset.filter_subset_filter _ ta
      rw [eq,Nat.add_comm]
      exact (enough y (Finset.mem_compl.mp hy)).trans (Finset.card_sdiff_add_card_eq_card sm).ge
    · exact le_trans (le_of_not_gt h) (Nat.le_add_right _ _)
  have loose (y : W) (hy : y ∈ Zᶜ) (h : edgeDegree T y < t) :
      edgeDegree T y ≠ portCapacity Z m t y := by
    rw [portCapacity,ite_eq_right (Finset.mem_compl.mp hy)]
    exact h.ne
  have dis : ((Zᶜ : Finset W) : Set W).PairwiseDisjoint missing := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro e a b
    obtain ⟨lx,ex,he,notT⟩ := info x e a
    obtain ⟨ly,ey,_,_⟩ := info y e b
    have r : inner e := by
      intro z hz
      rcases at_two e x y z ex ey hz ne with rfl | rfl
      · exact Finset.mem_compl.mp hx
      · exact Finset.mem_compl.mp hy
    obtain ⟨v,hv,eq⟩ := blocked e (Finset.mem_filter.mpr ⟨he,.inl r⟩) notT
    rcases at_two e x y v ex ey hv ne with rfl | rfl
    · exact loose _ hx lx eq
    · exact loose _ hy ly eq
  let M := Zᶜ.biUnion missing
  have short : t*Zᶜ.card ≤ maxWeight S Z m t + M.card := by
    have h := Finset.sum_le_sum (s := Zᶜ) demand
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm,Finset.sum_add_distrib,← Finset.card_biUnion dis] at h
    have w : incidenceWeight Z T ≤ maxWeight S Z m t :=
      Finset.le_sup (f := incidenceWeight Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩)
    exact h.trans (Nat.add_le_add w le_rfl)
  let clean := M ∩ C
  have missed {e : S.edgeSet} (he : e ∈ M) : e ∈ A ∧ e ∉ T := by
    obtain ⟨y,_,h⟩ := Finset.mem_biUnion.mp he
    exact (info y e h).2.2
  have splitM : M.card ≤ (A \ C).card + clean.card := by
    have sm : M \ C ⊆ A \ C := fun e he => Finset.mem_sdiff.mpr
      ⟨(missed (Finset.mem_sdiff.mp he).1).1,(Finset.mem_sdiff.mp he).2⟩
    rw [← Finset.card_sdiff_add_card_inter M C]
    exact Nat.add_le_add (Finset.card_le_card sm) le_rfl
  have atRoot (e : S.edgeSet) (he : e ∈ clean) :
      ∃ z ∈ Z, z ∈ e.val ∧ edgeDegree T z = portCapacity Z m t z := by
    obtain ⟨hm,hc⟩ := Finset.mem_inter.mp he
    obtain ⟨y,hy,k⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨lt,ey,ha,hn⟩ := info y e k
    obtain ⟨z,hz,eq⟩ := blocked e (Finset.mem_filter.mpr ⟨ha,.inr hc⟩) hn
    have ne : y ≠ z := by
      intro e'
      subst z
      exact loose _ hy lt eq
    refine ⟨z,?_,hz,eq⟩
    by_contra nz
    refine hn (keep (Finset.mem_filter.mpr ⟨hc,?_⟩))
    intro v hv
    rcases at_two e y z v ey hz hv ne with rfl | rfl
    · exact Finset.mem_compl.mp hy
    · exact nz
  let B (z : W) := if edgeDegree T z = portCapacity Z m t z then incident clean z else ∅
  have cover : clean ⊆ Z.biUnion B := by
    intro e he
    obtain ⟨z,hz,mem,eq⟩ := atRoot e he
    exact Finset.mem_biUnion.mpr ⟨z,hz,by unfold B; rw [ite_eq_left eq]; exact Finset.mem_filter.mpr ⟨he,mem⟩⟩
  have cap (z : W) (hz : z ∈ Z) : (m z-2*t) + (B z).card ≤ loss z := by
    have goal := localCost z hz
    unfold B
    split
    · have sm : incident clean z ∪ incident T z ⊆ incident C z := by
        intro e he
        rcases Finset.mem_union.mp he with a | b
        · obtain ⟨h,hz'⟩ := Finset.mem_filter.mp a
          exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h).2,hz'⟩
        · obtain ⟨h,hz'⟩ := Finset.mem_filter.mp b
          have c := (Finset.mem_filter.mp (eligible h)).2.resolve_left (fun r => r z hz' hz)
          exact Finset.mem_filter.mpr ⟨c,hz'⟩
      have ds : Disjoint (incident clean z) (incident T z) := by
        exact Finset.disjoint_left.mpr (fun e a b =>
          (missed (Finset.mem_inter.mp (Finset.mem_filter.mp a).1).1).2 (Finset.mem_filter.mp b).1)
      have h := Finset.card_le_card sm
      rw [Finset.card_union_of_disjoint ds] at h
      change (incident clean z).card + edgeDegree T z ≤ edgeDegree C z at h
      omega
    · rw [Finset.card_empty]
      omega
  have localSum := Finset.sum_le_sum (s := Z) cap
  rw [Finset.sum_add_distrib] at localSum
  have count : clean.card ≤ ∑ z ∈ Z, (B z).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  unfold repairFormula
  omega

end SchauzAbsence.Deficiency
