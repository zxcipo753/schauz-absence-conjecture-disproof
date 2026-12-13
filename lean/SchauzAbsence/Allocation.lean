module

public import SchauzAbsence.Join
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

namespace SchauzAbsence.Allocation

open SpecGate
open scoped Classical BigOperators

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Assign each object to one eligible vertex. The capacity test runs on
sets of objects and their entire sets of possible destinations. -/
theorem allocate (U : E → Finset V) (cap : V → ℕ)
    (hall : ∀ T : Finset E, T.card ≤ ∑ v ∈ T.biUnion U, cap v) :
    ∃ f : E → V, (∀ e, f e ∈ U e) ∧
      ∀ v, (Finset.univ.filter (fun e => f e = v)).card ≤ cap v := by
  classical
  let slots (v : V) := Finset.univ.image (fun i : Fin (cap v) => (⟨v,i⟩ : Σ w, Fin (cap w)))
  have key (v : V) (x : Σ w, Fin (cap w)) (h : x ∈ slots v) : x.1 = v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  have count (v : V) : (slots v).card = cap v := by
    have inj : Function.Injective (fun i : Fin (cap v) => (⟨v,i⟩ : Σ w, Fin (cap w))) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
    unfold slots
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  let choices (e : E) := (U e).biUnion slots
  have test (T : Finset E) : T.card ≤ (T.biUnion choices).card := by
    have dis : ((T.biUnion U : Finset V) : Set V).PairwiseDisjoint slots := by
      intro x _ y _ ne
      exact Finset.disjoint_left.mpr (fun a hx hy =>
        ne ((key x a hx).symm.trans (key y a hy)))
    have eq : (T.biUnion U).biUnion slots = T.biUnion choices := by
      ext a
      simp only [choices,Finset.mem_biUnion]
      constructor
      · rintro ⟨v,⟨e,h,k⟩,x⟩
        exact ⟨e,h,v,k,x⟩
      · rintro ⟨e,h,v,k,x⟩
        exact ⟨v,⟨e,h,k⟩,x⟩
    rw [← eq,Finset.card_biUnion dis]
    simpa only [count] using hall T
  obtain ⟨f,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp test
  refine ⟨fun e => (f e).1,?_,?_⟩
  · intro e
    obtain ⟨v,hv,h⟩ := Finset.mem_biUnion.mp (hit e)
    dsimp only
    exact (key v _ h).symm ▸ hv
  · intro v
    rw [← count v]
    apply Finset.card_le_card_of_injOn f _ inj.injOn
    intro e he
    have eq : (f e).1 = v := (Finset.mem_filter.mp he).2
    subst v
    exact Finset.mem_image.mpr ⟨(f e).2,Finset.mem_univ _,rfl⟩

omit [Fintype V] in
theorem exact_load (U : E → Finset V) (D : Finset V) (cap : V → ℕ)
    (sub : ∀ e, U e ⊆ D) (balance : ∑ v ∈ D, cap v = Fintype.card E)
    (hall : ∀ T : Finset E, T.card ≤ ∑ v ∈ T.biUnion U, cap v) :
    ∃ f : E → V, (∀ e, f e ∈ U e) ∧
      ∀ v ∈ D, (Finset.univ.filter (fun e => f e = v)).card = cap v := by
  obtain ⟨f,h,le⟩ := allocate U cap hall
  refine ⟨f,h,?_⟩
  intro v hv
  by_contra ne
  have lt := Finset.sum_lt_sum (s := D) (fun w _ => le w) ⟨v,hv,lt_of_le_of_ne (le v) ne⟩
  rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := D) (f := f)
    (fun e _ => sub e (h e)),Finset.card_univ,balance] at lt
  exact lt_irrefl _ lt

variable {Q : SimpleGraph V}

noncomputable def inside (Q : SimpleGraph V) (X : Finset V) : Finset Q.edgeSet :=
  Finset.univ.filter fun e => e.val.toFinset ⊆ X

theorem internal_bound {A B : Finset V} (bip : Q.IsBipartiteWith (↑A) (↑B)) (X : Finset V) :
    4*(inside Q X).card ≤ X.card*X.card := by
  classical
  let L := X ∩ A
  let R := X ∩ B
  have dis : Disjoint L R := by
    exact (Finset.disjoint_coe.mp bip.disjoint).mono Finset.inter_subset_right Finset.inter_subset_right
  have size : L.card + R.card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  let pairs := (L ×ˢ R).image (fun p => s(p.1,p.2))
  have sub : (inside Q X).image Subtype.val ⊆ pairs := by
    intro e he
    obtain ⟨⟨e,h⟩,hi,rfl⟩ := Finset.mem_image.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have all : s(x,y).toFinset ⊆ X := (Finset.mem_filter.mp hi).2
      have hx := all (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
      have hy := all (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
      rcases bip.mem_of_adj (Q.mem_edgeSet.mp h) with ⟨a,b⟩ | ⟨b,a⟩
      · exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨hx,a⟩,Finset.mem_inter.mpr ⟨hy,b⟩⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨hy,a⟩,Finset.mem_inter.mpr ⟨hx,b⟩⟩,Sym2.eq_swap⟩
  have le : (inside Q X).card ≤ L.card * R.card := by
    rw [← Finset.card_product,← Finset.card_image_of_injective (inside Q X) Subtype.val_injective]
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have sq := Nat.mul_le_mul size size
  have bal : 4*(L.card*R.card) ≤ (L.card+R.card)*(L.card+R.card) := by
    zify
    nlinarith [sq_nonneg ((L.card : ℤ) - R.card)]
  omega

theorem count_incident (Y : Finset V) (T : Finset Q.edgeSet)
    (avoid : ∀ e ∈ T, ∀ v ∈ e.val, v ∉ Y) :
    (∑ v ∈ Y, Q.degree v) + T.card ≤ Fintype.card Q.edgeSet + (inside Q Y).card := by
  classical
  let count (e : Q.edgeSet) := (Y.filter (fun v => v ∈ e.val)).card
  have sum : (∑ v ∈ Y, Q.degree v) = ∑ e, count e := by
    simp_rw [← Join.incidence_card Q]
    unfold count
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have point (e : Q.edgeSet) :
      count e + (if e ∈ T then 1 else 0) ≤ 1 + (if e ∈ inside Q Y then 1 else 0) := by
    by_cases he : e ∈ T
    · have empty : Y.filter (fun v => v ∈ e.val) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          avoid e he v (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv).1
      simp [count,empty,he]
    have sub : Y.filter (fun v => v ∈ e.val) ⊆ e.val.toFinset :=
      fun _ h => Sym2.mem_toFinset.mpr (Finset.mem_filter.mp h).2
    have card := Sym2.card_toFinset_of_not_isDiag _ (Q.not_isDiag_of_mem_edgeSet e.property)
    rw [ite_eq_right he]
    by_cases hy : e ∈ inside Q Y
    · rw [ite_eq_left hy]
      exact (Nat.add_zero _).le.trans ((Finset.card_le_card sub).trans card.le)
    · rw [ite_eq_right hy]
      have strict : Y.filter (fun v => v ∈ e.val) ⊂ e.val.toFinset := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
        intro eq
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← eq]; exact Finset.filter_subset _ _⟩)
      have lt := Finset.card_lt_card strict
      unfold count
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => point e)
  rw [sum]
  simpa only [Finset.sum_add_distrib,← Finset.card_filter,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one,Finset.filter_mem_eq_inter,Finset.univ_inter] using h

/-- Each vertex has a capacity for receiving edges and a complementary
capacity for sending them. On the smaller side the internal edge bound
suffices. On the larger side use the sending capacities on the complement. -/
theorem orient {A B : Finset V} (bip : Q.IsBipartiteWith (↑A) (↑B))
    {d : ℕ} (order : (A ∪ B).card = 2*d) (p r : V → ℕ)
    (total : ∑ v ∈ A ∪ B, p v = Fintype.card Q.edgeSet)
    (sizes : ∀ v ∈ A ∪ B, p v + r v = Q.degree v ∧ d ≤ 4*p v ∧ d ≤ 4*r v) :
    ∃ f : Q.edgeSet → V, (∀ e, f e ∈ e.val) ∧
      ∀ v ∈ A ∪ B, (Finset.univ.filter (fun e => f e = v)).card = p v := by
  classical
  let D := A ∪ B
  let U (e : Q.edgeSet) := e.val.toFinset
  have cover (e : Q.edgeSet) : U e ⊆ D := by
    intro v hv
    obtain ⟨w,he⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hv)
    have h := e.property
    rw [he] at h
    exact Finset.mem_union.mpr ((bip.mem_of_adj (Q.mem_edgeSet.mp h)).imp And.left And.left)
  have small (X : Finset V) (hX : X ⊆ D) (size : X.card ≤ d) (c : V → ℕ)
      (big : ∀ v ∈ D, d ≤ 4*c v) : (inside Q X).card ≤ ∑ v ∈ X, c v := by
    have le := Finset.sum_le_sum (s := X) (fun v hv => big v (hX hv))
    rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at le
    have h := (internal_bound bip X).trans ((Nat.mul_le_mul_left _ size).trans le)
    omega
  have hall (T : Finset Q.edgeSet) : T.card ≤ ∑ v ∈ T.biUnion U, p v := by
    let X := T.biUnion U
    have sub : X ⊆ D := by
      intro v hv
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hv
      exact cover e he
    by_cases h : X.card ≤ d
    · have contained : T ⊆ inside Q X := by
        intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hv => Finset.mem_biUnion.mpr ⟨e,he,hv⟩⟩
      exact (Finset.card_le_card contained).trans (small X sub h p (fun v hv => (sizes v hv).2.1))
    let Y := D \ X
    have subY : Y ⊆ D := Finset.sdiff_subset
    have size : Y.card ≤ d := by
      rw [show Y = D \ X from rfl,Finset.card_sdiff_of_subset sub]
      change D.card = 2*d at order
      omega
    have le := small Y subY size r (fun v hv => (sizes v hv).2.2)
    have cnt := count_incident Y T (by
      intro e he v hv hy
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hv⟩))
    have eq : (∑ v ∈ Y, (p v + r v)) = ∑ v ∈ Y, Q.degree v :=
      Finset.sum_congr rfl (fun v hv => (sizes v (subY hv)).1)
    rw [Finset.sum_add_distrib] at eq
    have all : (∑ v ∈ Y, p v) + (∑ v ∈ X, p v) = Fintype.card Q.edgeSet :=
      (Finset.sum_sdiff sub).trans total
    change T.card ≤ ∑ v ∈ X, p v
    omega
  obtain ⟨f,hf,hit⟩ := exact_load U D p cover total hall
  exact ⟨f,fun e => Sym2.mem_toFinset.mp (hf e),hit⟩

end SchauzAbsence.Allocation
