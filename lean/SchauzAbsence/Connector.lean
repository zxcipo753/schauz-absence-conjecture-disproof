module

public import SchauzAbsence.Optimizer
public import SchauzAbsence.Deletion

@[expose] public section

namespace SchauzAbsence.Connector

open SpecGate Deletion
open scoped Classical BigOperators

universe u

def ordinary (P : Fin 3 → Finset ℕ) (q : ℕ) := Finset.range q \ special P

variable {P : Fin 3 → Finset ℕ} {t d q : ℕ}

theorem size (B : RoundBlocks t (d+2*t) P) : (ordinary P (d+2*t)).card = d-t := by
  rw [ordinary,Finset.card_sdiff_of_subset (special_in B),Finset.card_range,special_size B]
  omega

theorem outside {a : ℕ} (h : a ∈ ordinary P q) (i : Fin 3) : a ∉ P i := by
  have h' := (Finset.mem_sdiff.mp h).2
  simp only [special,double,Finset.mem_union] at h'
  fin_cases i <;> tauto

theorem not_same (B : RoundBlocks t q P) {a : ℕ} {i j : Fin 3}
    (h : a ∈ P i) (k : a ∈ P j) : i = j :=
  Classical.byContradiction fun ne => Finset.disjoint_left.mp (B.disjoint i j ne) h k

theorem cast_ne (i : Fin 2) : i.castSucc ≠ (2 : Fin 3) := by revert i; decide

def block (P : Fin 3 → Finset ℕ) (q : ℕ) : Option (Fin 3) → Finset ℕ
  | none => ordinary P q
  | some i => P i

theorem same_block (B : RoundBlocks t q P) {a : ℕ} {i j : Option (Fin 3)}
    (h : a ∈ block P q i) (k : a ∈ block P q j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact False.elim (outside h _ k)
  · exact False.elim (outside k _ h)
  · exact congrArg some (not_same B h k)

variable {W : Type u} [Fintype W] [DecidableEq W] {S : SimpleGraph W}

/-- A color class request on just one edge set, including the empty palette. -/
theorem restricted (bip : S.IsBipartite) (T : Finset S.edgeSet) (U : Finset ℕ)
    (deg : ∀ v, edgeDegree T v ≤ U.card) :
    ∃ f : S.edgeSet → ℕ, (∀ e ∈ T, f e ∈ U) ∧
      ∀ e ∈ T, ∀ a ∈ T, Meet e.val a.val → f e = f a → e = a := by
  classical
  let D : Set (Sym2 W) := {e | e ∉ T.image Subtype.val}
  let G := S.deleteEdges D
  have mem (e : S.edgeSet) : e.val ∈ G.edgeSet ↔ e ∈ T := by
    rw [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff]
    simp [D,e.property]
  have bound (x : W) : G.degree x ≤ U.card := by
    have eq : G.incidenceFinset x = (T.filter (fun e => x ∈ e.val)).image Subtype.val := by
      ext z
      rw [SimpleGraph.mem_incidenceFinset]
      constructor
      · rintro ⟨hz,hx⟩
        have hs : z ∈ S.edgeSet := by
          rw [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff] at hz
          exact hz.1
        let e : S.edgeSet := ⟨z,hs⟩
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨(mem e).mp hz,hx⟩,rfl⟩
      · intro h
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
        exact ⟨(mem e).mpr (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
    rw [← G.card_incidenceFinset_eq_degree,eq,Finset.card_image_of_injective _ Subtype.val_injective]
    exact deg x
  obtain ⟨C⟩ := bip
  have bipG : G.IsBipartite := ⟨SimpleGraph.Coloring.mk C (fun h => C.valid
    (SimpleGraph.deleteEdges_adj.mp h).1)⟩
  obtain ⟨φ,proper⟩ := BipartiteEdges.coloring G bipG bound
  let b := Fintype.equivFinOfCardEq (show Fintype.card U = U.card by simp)
  let f (e : S.edgeSet) := if h : e ∈ T then (b.symm (φ ⟨e.val,(mem e).mpr h⟩)).val else 0
  refine ⟨f,?_,?_⟩
  · intro e he
    unfold f
    rw [dite_eq_left he]
    exact Subtype.property _
  · intro e he a ha meet eq
    unfold f at eq
    rw [dite_eq_left he,dite_eq_left ha] at eq
    by_contra ne
    exact proper _ _ (fun h => ne (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 W) h))) meet
      (b.symm.injective (Subtype.ext eq))

theorem assign (bip : S.IsBipartite) (B : RoundBlocks t q P)
    (tag : S.edgeSet → Option (Fin 3))
    (deg : ∀ i v, edgeDegree (Finset.univ.filter fun e => tag e = i) v ≤ (block P q i).card) :
    ∃ f : S.edgeSet → ℕ, (∀ e, f e ∈ block P q (tag e)) ∧
      ∀ e a, Meet e.val a.val → f e = f a → e = a := by
  classical
  choose φ ok proper using fun i => restricted bip _ _ (deg i)
  let f (e) := φ (tag e) e
  have atE (e) : e ∈ Finset.univ.filter (fun a => tag a = tag e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have h (e) : f e ∈ block P q (tag e) := ok _ e (atE e)
  refine ⟨f,h,?_⟩
  intro e a meet eq
  have same := same_block B (h e) (show f e ∈ block P q (tag a) by rw [eq]; exact h a)
  unfold f at eq
  rw [← same] at eq
  exact proper _ e (atE e) a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm⟩) meet eq

noncomputable def tags (Z : Finset W) (C : S.Coloring (Fin 2)) (R L : Finset S.edgeSet)
    (e : S.edgeSet) : Option (Fin 3) := by
  classical
  exact if e ∈ R then some 2 else
    if e ∈ L then
      if h : ∃ z ∈ Z, z ∈ e.val then some (C (Classical.choose h)).castSucc else none
    else none

theorem connector (B : RoundBlocks t (d+2*t) P) (Z : Finset W) (C : S.Coloring (Fin 2))
    (R L : Finset S.edgeSet) (inner : ∀ e ∈ R, ∀ v ∈ e.val, v ∉ Z)
    (links : ∀ e ∈ L, ∃ z ∈ Z, z ∈ e.val)
    (deg : ∀ v, edgeDegree R v ≤ t ∧ edgeDegree L v ≤ t ∧ edgeDegree (R ∪ L)ᶜ v ≤ d-t) :
    ∃ f : S.edgeSet → ℕ, (∀ e, f e < d+2*t) ∧ (∀ e a, Meet e.val a.val → f e = f a → e = a) ∧
      (∀ e, ∀ v ∈ e.val, f e ∉ P (if v ∈ Z then 2 else (C v).castSucc)) ∧
      ∀ z ∈ Z, ∀ e, z ∈ e.val → (f e ∈ double P ↔ e ∈ L) := by
  classical
  let tag := tags Z C R L
  have onL (e) (h : e ∈ L) : ∃ z ∈ Z, z ∈ e.val ∧ tag e = some (C z).castSucc := by
    have hz := links e h
    obtain ⟨a,b⟩ := Classical.choose_spec hz
    have no : e ∉ R := fun k => inner e k _ b a
    exact ⟨_,a,b,by rw [show tag = tags Z C R L from rfl,tags,ite_eq_right no,ite_eq_left h,dite_eq_left hz]⟩
  have onR (e) (h : e ∈ R) : tag e = some 2 := by unfold tag tags; rw [ite_eq_left h]
  have other (e) (h : e ∉ R) (k : e ∉ L) : tag e = none := by
    unfold tag tags
    rw [ite_eq_right h,ite_eq_right k]
  have bound (i : Option (Fin 3)) (v : W) :
      edgeDegree (Finset.univ.filter fun e => tag e = i) v ≤ (block P (d+2*t) i).card := by
    let T := Finset.univ.filter fun e => tag e = i
    have mono (A : Finset S.edgeSet) (sub : ∀ e, tag e = i → e ∈ A) : edgeDegree T v ≤ edgeDegree A v :=
      Finset.card_le_card (Finset.filter_subset_filter _ (fun e he => sub e (Finset.mem_filter.mp he).2))
    revert mono
    cases i with
    | none =>
      intro mono
      rw [block,size B]
      refine (mono _ ?_).trans (deg v).2.2
      intro e eq
      apply Finset.mem_compl.mpr
      intro h
      rcases Finset.mem_union.mp h with hr | hl
      · rw [onR e hr] at eq
        contradiction
      · obtain ⟨_,_,_,k⟩ := onL e hl
        rw [k] at eq
        contradiction
    | some i =>
      intro mono
      rw [block,B.size]
      by_cases hi : i = 2
      · refine (mono _ ?_).trans (deg v).1
        intro e eq
        by_contra hr
        by_cases hl : e ∈ L
        · obtain ⟨z,_,_,k⟩ := onL e hl
          exact cast_ne _ ((Option.some.inj (k.symm.trans eq)).trans hi)
        rw [other e hr hl] at eq
        contradiction
      · refine (mono _ ?_).trans (deg v).2.1
        intro e eq
        by_contra hl
        by_cases hr : e ∈ R
        · exact hi (Option.some.inj (eq.symm.trans (onR e hr)))
        rw [other e hr hl] at eq
        contradiction
  obtain ⟨f,hf,proper⟩ := assign ⟨C⟩ B tag bound
  have used (e) (h : e ∈ L) : ∃ z ∈ Z, z ∈ e.val ∧ f e ∈ P (C z).castSucc := by
    obtain ⟨z,hz,he,eq⟩ := onL e h
    have := hf e
    rw [eq] at this
    exact ⟨z,hz,he,this⟩
  refine ⟨f,?_,proper,?_,?_⟩
  · intro e
    have := hf e
    apply Finset.mem_range.mp
    cases eq : tag e with
    | some i => rw [eq] at this; exact B.inside i this
    | none => rw [eq] at this; exact (Finset.mem_sdiff.mp this).1
  · intro e v hv bad
    by_cases hr : e ∈ R
    · have := hf e
      rw [onR e hr] at this
      rw [ite_eq_right (inner e hr v hv)] at bad
      exact cast_ne _ (not_same B bad this)
    by_cases hl : e ∈ L
    · obtain ⟨z,hz,he,k⟩ := used e hl
      have eq := not_same B k bad
      split at eq
      · exact cast_ne _ eq
      · rename_i hn
        have ne : z ≠ v := fun h => hn (h ▸ hz)
        have adj := e.property
        rw [(Sym2.mem_and_mem_iff ne).mp ⟨he,hv⟩] at adj
        exact C.valid (S.mem_edgeSet.mp adj) (Fin.castSucc_injective _ eq)
    have := hf e
    rw [other e hr hl] at this
    exact outside this _ bad
  · intro z hz e he
    constructor
    · intro dbl
      by_contra hl
      have := hf e
      rw [other e (fun hr => inner e hr z he hz) hl] at this
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_union_left _ dbl)
    · intro hl
      obtain ⟨w,_,_,h⟩ := used e hl
      have two : ∀ a : Fin 2, a.castSucc = 0 ∨ a.castSucc = 1 := by decide
      rcases two (C w) with a | a
      · rw [a] at h
        exact Finset.mem_union_left _ h
      · rw [a] at h
        exact Finset.mem_union_right _ h

end SchauzAbsence.Connector
