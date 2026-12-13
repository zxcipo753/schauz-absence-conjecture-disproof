module

public import SchauzAbsence.Piece

@[expose] public section

namespace SchauzAbsence.Glue

open SpecGate Piece
open scoped Classical BigOperators

universe u

variable {W V Z : Type u} [Fintype W] [DecidableEq W]
    {S : SimpleGraph W} {G : SimpleGraph V} {d t : ℕ} {root : Z → W}
    {X : Z → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : ∀ i, SimpleGraph (X i)} {R : ∀ i, Finset (Sym2 (X i))}
    (J : Joined S G d root X H R)
    {P : Fin 3 → Finset ℕ} {c₀ : AbsenceAssignment V} (C : Canonical J P c₀)
    (f : S.edgeSet → ℕ) (k : Z → ℕ)

noncomputable def used (S : SimpleGraph W) (f : S.edgeSet → ℕ) (z : W) :=
  (Finset.univ.filter fun e : S.edgeSet => z ∈ e.val).image f

abbrev Local (i : Z) := Paint (H i) (R i) (C.piece i) (J.factors i) (J.label i)
    P t (used S f (root i)) (k i)

theorem liftSets (A : ∀ i, Local (t := t) J C f k i) :
    ∃ c : AbsenceAssignment V, (∀ x, c (J.core x) = c₀ (J.core x)) ∧
      ∀ i x, c (J.embed i x) = (A i).missing x := by
  let c (v : V) := if h : ∃ i x, J.embed i (some x) = v then
    (A (Classical.choose h)).bans (Classical.choose (Classical.choose_spec h)) else c₀ v
  have core (y : W) : c (J.core y) = c₀ (J.core y) := by
    have no : ¬∃ i x, J.embed i (some x) = J.core y := fun ⟨i,x,h⟩ => J.fresh i x y h
    unfold c
    rw [dite_eq_right no]
  refine ⟨c,core,?_⟩
  rintro i (_ | x)
  · change c (J.embed i none) = P 2
    rw [J.glue,core,C.roots]
  · have h : ∃ j y, J.embed j (some y) = J.embed i (some x) := ⟨i,x,rfl⟩
    have eq (j : Z) (y : X j) (e : J.embed j (some y) = J.embed i (some x)) :
        (A j).bans y = (A i).bans x := by
      have ij := J.separate _ _ _ _ e
      subst j
      rw [Option.some.inj (J.embed_inj i e)]
    unfold c
    rw [dite_eq_left h]
    exact eq _ _ (Classical.choose_spec (Classical.choose_spec h))

def Played (g : ∀ i, (Join.part H R i).edgeSet → ℕ) (e : G.edgeSet) (r : ℕ) :=
  (∃ a, J.core.mapEdgeSet a = e ∧ f a = r) ∨
    ∃ i b, (J.embed i).mapEdgeSet b = e ∧ g i b = r

theorem schedule (A : ∀ i, Local (t := t) J C f k i) (c : AbsenceAssignment V)
    (embed : ∀ i x, c (J.embed i x) = (A i).missing x)
    (small : ∀ e, f e < d+2*t) (proper : ∀ e a, Meet e.val a.val → f e = f a → e = a)
    (free : ∀ e, ∀ x ∈ e.val, f e ∉ c (J.core x)) :
    HasAvoidingEdgeColoring G c (d+2*t) := by
  classical
  choose g unique valid using fun i => (A i).solution
  have cover (e : G.edgeSet) : ∃ r, Played J f g e r := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      rcases J.edges x y (G.mem_edgeSet.mp he) with ⟨v,w,h,rfl,rfl⟩ | ⟨i,v,w,h,rfl,rfl⟩
      · exact ⟨_,.inl ⟨⟨s(v,w),S.mem_edgeSet.mpr h⟩,rfl,rfl⟩⟩
      · exact ⟨_,.inr ⟨i,⟨s(v,w),(Join.part H R i).mem_edgeSet.mpr h⟩,rfl,rfl⟩⟩
  have ok (e : G.edgeSet) (r : ℕ) (p : Played J f g e r) (v : V) (hv : v ∈ e.val) :
      r < d+2*t ∧ r ∉ c v := by
    rcases p with ⟨a,rfl,rfl⟩ | ⟨i,b,rfl,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
      exact ⟨small _,free _ _ hx⟩
    · obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
      rw [embed]
      exact ⟨(valid i b x hx).1,(valid i b x hx).2.1⟩
  have cross (i : Z) (b : (Join.part H R i).edgeSet) (a : S.edgeSet)
      (meet : Meet ((J.embed i).mapEdgeSet b).val (J.core.mapEdgeSet a).val) : g i b ≠ f a := by
    obtain ⟨v,hv,hv'⟩ := meet
    obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
    obtain ⟨y,hy,eq⟩ := Sym2.mem_map.mp hv'
    obtain ⟨rfl,rfl⟩ := Join.intersection J i x y eq.symm
    intro same
    exact (valid i b none hx).2.2 rfl
      (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,same.symm⟩)
  have single (e a : G.edgeSet) (r : ℕ) (p : Played J f g e r) (q : Played J f g a r)
      (meet : Meet e.val a.val) : e = a := by
    rcases p with ⟨b,rfl,rfl⟩ | ⟨i,b,rfl,rfl⟩ <;> rcases q with ⟨l,rfl,eq⟩ | ⟨j,l,rfl,eq⟩
    · obtain ⟨v,hv,hv'⟩ := meet
      obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
      obtain ⟨y,hy,same⟩ := Sym2.mem_map.mp hv'
      exact congrArg J.core.mapEdgeSet (proper b l ⟨x,hx,J.core_inj same ▸ hy⟩ eq.symm)
    · obtain ⟨v,hv,hv'⟩ := meet
      exact False.elim (cross j l b ⟨v,hv',hv⟩ eq)
    · exact False.elim (cross i b l meet eq.symm)
    · obtain ⟨v,hv,hv'⟩ := meet
      obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hv
      obtain ⟨y,hy,same⟩ := Sym2.mem_map.mp hv'
      have ij := J.separate _ _ _ _ same
      subst j
      exact congrArg (J.embed i).mapEdgeSet (unique i b l ⟨x,hx,J.embed_inj i same ▸ hy⟩ eq.symm)
  choose φ game using cover
  have bound (e : G.edgeSet) : φ e < d+2*t := by
    obtain ⟨z,hz⟩ := e
    induction z using Sym2.ind with
    | _ x y => exact (ok ⟨s(x,y),hz⟩ _ (game _) x (Sym2.mem_mk_left _ _)).1
  refine ⟨fun e => ⟨φ e,bound e⟩,?_,fun e v h => (ok e _ (game e) v h).2⟩
  intro e a ne meet eq
  have same : φ e = φ a := congrArg Fin.val eq
  exact ne (single e a _ (game e) (same ▸ game a) meet)

theorem changes [Fintype V] [DecidableEq V] [Fintype Z] (A : ∀ i, Local (t := t) J C f k i) (c : AbsenceAssignment V)
    (core : ∀ x, c (J.core x) = c₀ (J.core x))
    (embed : ∀ i x, c (J.embed i x) = (A i).missing x) :
    deletionCost c₀ c ≤ ∑ i, k i ∧
    ∀ v, c v ≠ c₀ v → (c₀ v \ c v).card = 1 ∧
      ∃ i x, J.embed i (some x) = v ∧ IsPort (R i) x ∧ C.piece i x = 0 := by
  classical
  let D := Finset.univ.filter (fun v => c v ≠ c₀ v)
  let T (i : Z) := (A i).plan.changes.image (fun j => J.embed i (some ((A i).a j)))
  have localInfo (v : V) (hv : c v ≠ c₀ v) : (c₀ v \ c v).card = 1 ∧
      ∃ i x, J.embed i (some x) = v ∧ IsPort (R i) x ∧ C.piece i x = 0 ∧ v ∈ T i := by
    rcases J.vertices v with ⟨y,rfl⟩ | ⟨i,x,rfl⟩
    · exact False.elim (hv (core _))
    rw [embed,C.old,Paint.missing] at hv ⊢
    have a := ((A i).modified x).2.2
    have hit := of_not_not (fun h => hv (a.2 h))
    obtain ⟨port,left,one⟩ := a.1 hit
    exact ⟨one,i,x,rfl,port,left,Finset.mem_image.mpr ⟨_,hit.1,congrArg (fun y => J.embed i (some y)) hit.2.symm⟩⟩
  constructor
  · have sub : D ⊆ Finset.univ.biUnion T := by
      intro v hv
      obtain ⟨_,i,_,_,_,_,h⟩ := localInfo v (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩
    calc
      deletionCost c₀ c = ∑ v ∈ D, (c₀ v \ c v).card := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v hv no
        have eq : c v = c₀ v := Classical.byContradiction fun h => no (Finset.mem_filter.mpr ⟨hv,h⟩)
        simp [eq]
      _ = ∑ _v ∈ D, 1 := Finset.sum_congr rfl (fun v hv => (localInfo v (Finset.mem_filter.mp hv).2).1)
      _ = D.card := by simp
      _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card sub
      _ ≤ ∑ i, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, k i := Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (A i).plan.bound)
  · intro v hv
    obtain ⟨a,i,x,h,hp,l,_⟩ := localInfo v hv
    exact ⟨a,i,x,h,hp,l⟩

end SchauzAbsence.Glue
