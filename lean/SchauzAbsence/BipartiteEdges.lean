module

public import SchauzAbsence.Vizing

@[expose] public section

namespace SchauzAbsence.BipartiteEdges

open SpecGate Vizing Vizing.Fan Vizing.PartialMatching
open scoped Classical

variable {n d : ℕ} {G : SimpleGraph (Fin n)}

private theorem free (φ : PartialEdgeColoring G d) (deg : ∀ x, G.degree x ≤ d)
    {x y : Fin n} (h : G.Adj x y) (blank : φ.color (mkEdge h) = none) :
    ∃ a, IsFree φ x a := by
  classical
  by_contra no
  unfold IsFree at no
  push Not at no
  choose w hw eq using no
  let U := (G.neighborFinset x).erase y
  have sub : Finset.univ.image w ⊆ U := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_erase.mpr ⟨?_,(G.mem_neighborFinset _ _).mpr (hw a)⟩
    intro ha
    have same : mkEdge (hw a) = mkEdge h := Subtype.ext (congrArg (s(x, ·)) ha)
    have h' := eq a
    rw [same,blank] at h'
    contradiction
  have inj : Function.Injective w := by
    intro a b h'
    have same : mkEdge (hw a) = mkEdge (hw b) := Subtype.ext (congrArg (s(x, ·)) h')
    exact Option.some.inj ((eq a).symm.trans ((congrArg φ.color same).trans (eq b)))
  have lb := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at lb
  have ub : U.card + 1 = G.degree x :=
    (Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr h)).trans (G.card_neighborFinset_eq_degree x)
  have := deg x
  omega

/-- The walk starts with color b. Every vertex on the opposite shore
that it reaches has a b-edge, namely the edge used to enter it. -/
private theorem parity (φ : PartialEdgeColoring G d) (C : G.Coloring (Fin 2))
    (a b : Fin d) (x : Fin n) (k : ℕ) {v : Fin n}
    (path : altWalk (colorMatching φ b) (colorMatching φ a) x k = some v) :
    (Even k ∧ C v = C x) ∨ (¬Even k ∧ C v ≠ C x ∧ ¬IsFree φ v b) := by
  induction k generalizing v with
  | zero =>
    have eq : x = v := Option.some.inj path
    exact .inl ⟨⟨0, rfl⟩, congrArg C eq.symm⟩
  | succ k ih =>
    obtain ⟨u,prev⟩ := altWalk_exists_of_le path (Nat.le_succ k)
    rw [altWalk_succ_of_some prev] at path
    rcases ih prev with ⟨hk,same⟩ | ⟨hk,diff,_⟩
    · rw [ite_eq_left hk] at path
      obtain ⟨h,e⟩ := (colorMatching_mate_eq_some_iff _ _ _ _).mp path
      refine .inr ⟨?_,fun he => C.valid h (same.trans he.symm),?_⟩
      · rw [Nat.even_iff] at hk ⊢
        omega
      · intro hf
        exact hf _ h.symm (by rwa [mkEdge_symm])
    · rw [ite_eq_right hk] at path
      obtain ⟨h,_⟩ := (colorMatching_mate_eq_some_iff _ _ _ _).mp path
      have two : ∀ i j l : Fin 2, i ≠ j → i ≠ l → l = j := by decide
      refine .inl ⟨?_,two _ _ _ diff (C.valid h)⟩
      rw [Nat.even_iff] at hk ⊢
      omega

private theorem improve (φ : PartialEdgeColoring G d) (C : G.Coloring (Fin 2))
    (deg : ∀ x, G.degree x ≤ d) {x y : Fin n} (h : G.Adj x y)
    (blank : φ.color (mkEdge h) = none) :
    ∃ ψ : PartialEdgeColoring G d, uncoloredCount ψ < uncoloredCount φ := by
  obtain ⟨a,ha⟩ := free φ deg h blank
  obtain ⟨b,hb⟩ := free φ deg h.symm (by rwa [mkEdge_symm])
  by_cases ne : a = b
  · subst b
    exact ⟨_,uncoloredCount_colorEdge φ h a blank ha hb⟩
  let A := colorMatching φ a
  let B := colorMatching φ b
  have start : A.mate x = none := (colorMatching_mate_eq_none_iff _ _ _).mpr ha
  let W := altVerts B A x start
  have hx : x ∈ W := start_mem_altVerts start
  have hy : y ∉ W := by
    intro inside
    obtain ⟨k,_,walk⟩ := (mem_altVerts_iff start).mp inside
    rcases parity φ C a b x k walk with ⟨_,eq⟩ | ⟨_,_,absent⟩
    · exact C.valid h eq.symm
    · exact absent hb
  have ca : ∀ u v, u ∈ W → A.mate u = some v → v ∈ W :=
    fun _ _ hu hm => mem_altVerts_of_mate₂ start hu hm
  have cb : ∀ u v, u ∈ W → B.mate u = some v → v ∈ W :=
    fun _ _ hu hm => mem_altVerts_of_mate₁ start hu hm
  let ψ := kempeSwap φ a b ne W ca cb
  have blank' : ψ.color (mkEdge h) = none :=
    (kempeSwap_color_eq_none_iff φ a b ne W ca cb _).mpr blank
  have hx' := kempeSwap_isFree_inside_β φ a b ne W ca cb hx ha
  have hy' := (kempeSwap_isFree_outside φ a b ne W ca cb hy b).mpr hb
  exact ⟨_,(uncoloredCount_colorEdge ψ h b blank' hx' hy').trans_eq
    (uncoloredCount_kempeSwap φ a b ne W ca cb)⟩

private theorem finish (C : G.Coloring (Fin 2)) (deg : ∀ x, G.degree x ≤ d)
    (k : ℕ) (φ : PartialEdgeColoring G d) (hk : uncoloredCount φ = k) : HasEdgeColoring G d := by
  classical
  induction k using Nat.strong_induction_on generalizing φ with
  | h k ih =>
    by_cases done : ∀ e, (φ.color e).isSome
    · refine ⟨fun e => (φ.color e).get (done e),?_⟩
      intro e f ne meet eq
      have a : φ.color e = some ((φ.color e).get (done e)) := (Option.some_get _).symm
      have b : φ.color f = some ((φ.color f).get (done f)) := (Option.some_get _).symm
      dsimp only at eq
      rw [← eq] at b
      exact φ.proper _ _ ne meet _ a b
    push Not at done
    obtain ⟨⟨e,he⟩,blank⟩ := done
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨ψ,lt⟩ := improve φ C deg (G.mem_edgeSet.mp he) (Option.not_isSome_iff_eq_none.mp blank)
      exact ih _ (lt.trans_eq hk) ψ rfl

theorem coloring {V : Type*} [Fintype V] (S : SimpleGraph V) [DecidableRel S.Adj]
    (bip : S.IsBipartite) (deg : ∀ x, S.degree x ≤ d) : HasEdgeColoring S d := by
  classical
  let b := Fintype.equivFin V
  let H := S.comap b.symm
  let I : S ≃g H := (SimpleGraph.Iso.comap b.symm S).symm
  obtain ⟨C⟩ := bip
  have bound (v) : H.degree v ≤ d := (I.symm.degree_eq v).ge.trans (deg _)
  let empty : PartialEdgeColoring H d :=
    ⟨fun _ => none,fun _ _ _ _ _ h => by cases h⟩
  obtain ⟨φ,hφ⟩ := finish (C.comp I.symm.toHom) (by convert bound) _ empty rfl
  refine ⟨φ ∘ I.mapEdgeSet,?_⟩
  rintro e f ne ⟨v,he,hf⟩
  exact hφ _ _ (fun h => ne (I.mapEdgeSet.injective h))
    ⟨I v,Sym2.mem_map.mpr ⟨v,he,rfl⟩,Sym2.mem_map.mpr ⟨v,hf,rfl⟩⟩

end SchauzAbsence.BipartiteEdges
