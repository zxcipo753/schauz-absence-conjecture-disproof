module

public import SchauzAbsence.Deficiency

@[expose] public section

namespace SchauzAbsence.Deletion

open SpecGate Deficiency
open scoped Classical BigOperators

universe u

section Cost

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

def clean (φ : G.edgeSet → Fin q) (c₀ : AbsenceAssignment V) (e : G.edgeSet) : Prop :=
  ∀ v ∈ e.val, (φ e).val ∉ c₀ v

theorem charge [Fintype V] (φ : G.edgeSet → Fin q) (proper : IsProperEdgeColoring G q φ)
    (c₀ c : AbsenceAssignment V) (avoid : ∀ e : G.edgeSet, ∀ v ∈ e.val, (φ e).val ∉ c v)
    (T : Finset G.edgeSet) (bad : ∀ e ∈ T, ¬clean φ c₀ e) : T.card ≤ deletionCost c₀ c := by
  classical
  have endpoint (e : T) : ∃ v ∈ e.val.val, (φ e.val).val ∈ c₀ v := by
    by_contra! all
    exact bad _ e.property all
  choose x hx used using endpoint
  have distinct (v : V) : (T.attach.filter (fun e => x e = v)).card ≤ (c₀ v \ c v).card := by
    apply Finset.card_le_card_of_injOn (fun e : T => (φ e.val).val)
    · intro e he
      rw [← (Finset.mem_filter.mp he).2]
      exact Finset.mem_sdiff.mpr ⟨used e,avoid _ _ (hx e)⟩
    · intro e he f hf eq
      have same : x e = x f := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
      apply Subtype.ext
      by_contra ne
      exact proper _ _ ne ⟨_,hx e,same ▸ hx f⟩ (Fin.ext eq)
  calc
    T.card = T.attach.card := Finset.card_attach.symm
    _ = ∑ v, (T.attach.filter (fun e => x e = v)).card :=
      Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    _ ≤ _ := Finset.sum_le_sum (fun v _ => distinct v)

theorem injection {W : Type*} {S : SimpleGraph W} (f : S →g G) (inj : Function.Injective f)
    (φ : G.edgeSet → Fin q) (proper : IsProperEdgeColoring G q φ)
    (v : W) (T : Finset S.edgeSet) (hit : ∀ e ∈ T, v ∈ e.val) :
    Set.InjOn (fun e => (φ (f.mapEdgeSet e)).val) (↑T) := by
  intro e he k hk h
  by_contra ne
  exact proper _ _ (fun eq => ne (SimpleGraph.Hom.mapEdgeSet.injective f inj eq))
    ⟨f v,Sym2.mem_map.mpr ⟨v,hit e he,rfl⟩,Sym2.mem_map.mpr ⟨v,hit k hk,rfl⟩⟩ (Fin.ext h)

theorem single_vertex {W : Type*} {S : SimpleGraph W} (f : S →g G) (inj : Function.Injective f)
    (φ : G.edgeSet → Fin q) (proper : IsProperEdgeColoring G q φ)
    (v : W) (T : Finset S.edgeSet) (hit : ∀ e ∈ T, v ∈ e.val)
    (U : Finset ℕ) (uses : ∀ e ∈ T, (φ (f.mapEdgeSet e)).val ∈ U) : T.card ≤ U.card :=
  Finset.card_le_card_of_injOn _ uses (injection f inj φ proper v T hit)

theorem cross_cost [Fintype V] [DecidableEq V] {N : ℕ} (order : Fintype.card V = 2*N+1)
    (φ : G.edgeSet → Fin q) (proper : IsProperEdgeColoring G q φ)
    (T : Finset G.edgeSet) (U : Finset ℕ) (uses : ∀ e ∈ T, (φ e).val ∈ U) :
    T.card ≤ U.card*N := by
  let F (i : ℕ) := T.filter fun e => (φ e).val = i
  have bound (i : ℕ) : (F i).card ≤ N := by
    have dis : ∀ e ∈ F i, ∀ k ∈ F i, e ≠ k → ¬Meet e.val k.val := by
      intro e he k hk ne meet
      exact proper e k ne meet (Fin.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hk).2.symm))
    have h := DenseFamily.matching_size (F i) dis
    rw [order] at h
    omega
  calc
    T.card = ∑ i ∈ U, (F i).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun e => (φ e).val) uses
    _ ≤ ∑ _i ∈ U, N := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

end Cost

section Blocks

variable {P : Fin 3 → Finset ℕ} {d t : ℕ}

def double (P : Fin 3 → Finset ℕ) := P 0 ∪ P 1
def special (P : Fin 3 → Finset ℕ) := double P ∪ P 2

theorem double_size (h : RoundBlocks t (d+2*t) P) : (double P).card = 2*t := by
  rw [double,Finset.card_union_of_disjoint (h.disjoint 0 1 (by decide)),h.size,h.size,two_mul]

theorem special_size (h : RoundBlocks t (d+2*t) P) : (special P).card = 3*t := by
  have dis : Disjoint (double P) (P 2) := Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
    (Finset.mem_union.mp h₁).elim
      (fun a => Finset.disjoint_left.mp (h.disjoint 0 2 (by decide)) a h₂)
      (fun a => Finset.disjoint_left.mp (h.disjoint 1 2 (by decide)) a h₂))
  rw [special,Finset.card_union_of_disjoint dis,double_size h,h.size]
  omega

theorem special_in (h : RoundBlocks t (d+2*t) P) : special P ⊆ Finset.range (d+2*t) :=
  Finset.union_subset (Finset.union_subset (h.inside 0) (h.inside 1)) (h.inside 2)

theorem opposite {i j : Fin 2} (ne : i ≠ j) {a : ℕ}
    (x : a ∉ P i.castSucc) (y : a ∉ P j.castSucc) : a ∉ double P := by
  have labels : ∀ i j : Fin 2, i ≠ j →
      (i.castSucc = 0 ∧ j.castSucc = 1) ∨ (i.castSucc = 1 ∧ j.castSucc = 0) := by decide
  intro h
  rcases labels _ _ ne with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rw [hi] at x
    rw [hj] at y
    exact (Finset.mem_union.mp h).elim x y
  · rw [hi] at x
    rw [hj] at y
    exact (Finset.mem_union.mp h).elim y x

end Blocks

section Assembly

variable {W V Z : Type u} [Fintype W] [DecidableEq W]
    {S : SimpleGraph W} {G : SimpleGraph V} {d t : ℕ} {root : Z → W}
    {X : Z → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : ∀ i, SimpleGraph (X i)} {R : ∀ i, Finset (Sym2 (X i))}
    (J : Joined S G d root X H R)
    {P : Fin 3 → Finset ℕ} {c₀ : AbsenceAssignment V} (C : Canonical J P c₀)
    (φ : G.edgeSet → Fin (d+2*t)) (proper : IsProperEdgeColoring G _ φ)

abbrev label (e : S.edgeSet) := (φ (J.core.mapEdgeSet e)).val
noncomputable def marked (P : Fin 3 → Finset ℕ) :=
  Finset.univ.filter (fun e : S.edgeSet => label J φ e ∈ special P)
noncomputable def good (_C : Canonical J P c₀) (φ : G.edgeSet → Fin (d+2*t)) :=
  (marked J φ P).filter fun e => clean φ c₀ (J.core.mapEdgeSet e)
noncomputable def spoiled (c₀ : AbsenceAssignment V) (i : Z) :=
  Finset.univ.filter (fun e : (Join.part H R i).edgeSet => ¬clean φ c₀ ((J.embed i).mapEdgeSet e))

omit [DecidableEq W] in
theorem distinct_edges (i : Z) (e : (Join.part H R i).edgeSet) (a : S.edgeSet) :
    (J.embed i).mapEdgeSet e ≠ J.core.mapEdgeSet a := by
  have old : ∃ x, some x ∈ e.val := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | some x => exact ⟨x,Sym2.mem_mk_left _ _⟩
      | none =>
        cases v with
        | some x => exact ⟨x,Sym2.mem_mk_right _ _⟩
        | none => exact False.elim he
  obtain ⟨x,hx⟩ := old
  intro eq
  have h : J.embed i (some x) ∈ ((J.embed i).mapEdgeSet e).val := Sym2.mem_map.mpr ⟨_,hx,rfl⟩
  rw [eq] at h
  obtain ⟨y,_,hy⟩ := Sym2.mem_map.mp h
  exact J.fresh i x y hy.symm

include proper in
theorem demand [Fintype Z] (blocks : RoundBlocks t (d+2*t) P)
    (y : W) (hy : y ∉ Finset.univ.image root) : t ≤ edgeDegree (marked J φ P) y := by
  classical
  let E := Finset.univ.filter (fun e : S.edgeSet => y ∈ e.val)
  let A := incident (marked J φ P) y
  have eq : E.card = d := (Join.incidence_card S y).trans
    (J.centers y (fun i h => hy (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)))
  have sub : A ⊆ E := fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have bound : (E \ A).card ≤ (Finset.range (d+2*t) \ special P).card := by
    apply single_vertex J.core J.core_inj φ proper y _ (fun _ h =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2)
    intro e he
    obtain ⟨hE,hA⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (φ _).isLt,?_⟩
    exact fun k => hA (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩,
      (Finset.mem_filter.mp hE).2⟩)
  have hle : 3 * t ≤ d + 2 * t := by
    have := Finset.card_le_card (special_in blocks)
    rw [special_size blocks, Finset.card_range] at this
    exact this
  rw [Finset.card_sdiff_of_subset (special_in blocks),Finset.card_range,special_size blocks] at bound
  have part := (Finset.card_sdiff_add_card_eq_card sub).trans eq
  change t ≤ A.card
  omega

omit [DecidableEq W] in
theorem allowed (e : S.edgeSet) (h : e ∈ good J C φ) :
    label J φ e ∈ special P ∧ ∀ x ∈ e.val, label J φ e ∉ c₀ (J.core x) := by
  obtain ⟨inA,ok⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_filter.mp inA).2,
    fun x hx => ok _ (Sym2.mem_map.mpr ⟨x,hx,rfl⟩)⟩

include proper in
theorem seed [Fintype Z] (blocks : RoundBlocks t (d+2*t) P) (m : W → ℕ) :
    BMatching (Finset.univ.image root) m t ((good J C φ).filter
      (fun e => ∀ v ∈ e.val, v ∉ Finset.univ.image root)) := by
  classical
  intro v
  let T := (good J C φ).filter (fun e => ∀ x ∈ e.val, x ∉ Finset.univ.image root)
  by_cases h : v ∈ Finset.univ.image root
  · have none : incident T v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨ht,hv⟩ := Finset.mem_filter.mp he
      exact (Finset.mem_filter.mp ht).2 v hv h
    change (incident T v).card ≤ _
    rw [none,Finset.card_empty]
    exact Nat.zero_le _
  rw [portCapacity,ite_eq_right h]
  refine (single_vertex J.core J.core_inj φ proper v (incident T v)
    (fun e he => (Finset.mem_filter.mp he).2) (P 2) ?_).trans (blocks.size 2).le
  intro e he
  obtain ⟨hc,inner⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
  obtain ⟨hs,hf⟩ := allowed J C φ e hc
  apply (Finset.mem_union.mp hs).resolve_left
  have side (x : W) (hx : x ∈ e.val) : label J φ e ∉ P (C.side x).castSucc := by
    have hl := hf x hx
    rw [C.centers x (fun i eq => inner x hx
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩))] at hl
    exact hl
  obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
  have adj := e.property
  rw [ey] at adj
  exact opposite (C.side.valid (S.mem_edgeSet.mp adj))
    (side v (by rw [ey]; exact Sym2.mem_mk_left _ _))
    (side y (by rw [ey]; exact Sym2.mem_mk_right _ _))

theorem link_color (i : Z) (e : S.edgeSet) (he : e ∈ incident (good J C φ) (root i)) :
    label J φ e ∈ double P ∧ label J φ e ∈ P (C.side (root i)).castSucc := by
  obtain ⟨hc,hz⟩ := Finset.mem_filter.mp he
  obtain ⟨hs,ok⟩ := allowed J C φ e hc
  have notK := ok _ hz
  rw [C.roots i] at notK
  have dbl := (Finset.mem_union.mp hs).resolve_right notK
  obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hz
  have adj := e.property
  rw [ey] at adj
  have a := S.mem_edgeSet.mp adj
  have hy := ok y (by rw [ey]; exact Sym2.mem_mk_right _ _)
  have center : ∀ j, y ≠ root j := by
    rintro j rfl
    exact J.independent i j a
  rw [C.centers y center] at hy
  exact ⟨dbl,by
    by_contra no
    exact opposite (C.side.valid a) no hy dbl⟩

omit [DecidableEq W] in
include C in
theorem on_spoke (i : Z) (e : (Join.part H R i).edgeSet)
    (ok : clean φ c₀ ((J.embed i).mapEdgeSet e))
    (specialRound : (φ ((J.embed i).mapEdgeSet e)).val ∈ double P) : none ∈ e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    cases x with
    | none => exact Sym2.mem_mk_left _ _
    | some x =>
      cases y with
      | none => exact Sym2.mem_mk_right _ _
      | some y =>
        have a := ok _ (Sym2.mem_map.mpr ⟨some x,Sym2.mem_mk_left _ _,rfl⟩)
        have b := ok _ (Sym2.mem_map.mpr ⟨some y,Sym2.mem_mk_right _ _,rfl⟩)
        rw [C.old] at a b
        exact False.elim (opposite ((C.piece i).valid he.1) a b specialRound)

include proper in
theorem lobe_cost (blocks : RoundBlocks t (d+2*t) P) (i : Z) :
    ((R i).card - 2*t) + (edgeDegree (good J C φ) (root i) -
      min t (2*t-(R i).card)) ≤ (spoiled J φ c₀ i).card := by
  classical
  let L := Join.part H R i
  let N := ((J.factors i).factor (J.label i)).card
  let ψ := φ ∘ (J.embed i).mapEdgeSet
  let links := incident (good J C φ) (root i)
  let D := spoiled J φ c₀ i
  let surviving := Finset.univ \ D
  let spokes := surviving.filter (fun e => (ψ e).val ∈ double P)
  have count : Fintype.card L.edgeSet = d*N+(R i).card := by
    have order : Fintype.card (X i) = 2*N := GirthLobes.factor_order (J.factors i) (J.label i)
    obtain ⟨a,b⟩ := Join.local_degree J i
    have sum := L.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_option,a,SimpleGraph.edgeFinset_card] at sum
    have hb' : ∀ x : X i, L.degree (some x) = d := fun x => by convert b x
    simp_rw [hb'] at sum
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,order] at sum
    nlinarith
  have order : Fintype.card (Option (X i)) = 2*N+1 := by
    rw [Fintype.card_option,GirthLobes.factor_order (J.factors i) (J.label i)]
  have goodψ : IsProperEdgeColoring L _ ψ := by
    rintro e f ne ⟨v,he,hf⟩
    exact proper _ _ (fun eq => ne (SimpleGraph.Hom.mapEdgeSet.injective _ (J.embed_inj i) eq))
      ⟨J.embed i v,Sym2.mem_map.mpr ⟨v,he,rfl⟩,Sym2.mem_map.mpr ⟨v,hf,rfl⟩⟩
  have ordinary : (surviving \ spokes).card ≤ d*N := by
    have card : (Finset.range (d+2*t) \ double P).card = d := by
      rw [double, Finset.card_sdiff_of_subset (Finset.union_subset (blocks.inside 0) (blocks.inside 1)),
        Finset.card_range, ← double, double_size blocks]
      omega
    refine (cross_cost order ψ goodψ _ (Finset.range (d+2*t) \ double P) ?_).trans_eq
      (congrArg (· * N) card)
    intro e he
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (ψ e).isLt,fun h =>
      hn (Finset.mem_filter.mpr ⟨hs,h⟩)⟩
  have hits (e : L.edgeSet) (he : e ∈ spokes) : none ∈ e.val := by
    obtain ⟨hs,hspec⟩ := Finset.mem_filter.mp he
    refine on_spoke J C φ i e ?_ hspec
    by_contra bad
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)
  have few : links.card ≤ t := (single_vertex J.core J.core_inj φ proper (root i) links
    (fun _ h => (Finset.mem_filter.mp h).2) _ (fun e h => (link_color J C φ i e h).2)).trans
      (blocks.size _).le
  have limit : spokes.card + links.card ≤ 2*t := by
    let l := links.image (label J φ)
    let s := spokes.image (fun e => (ψ e).val)
    have sl : s ∪ l ⊆ double P := by
      intro x hx
      rcases Finset.mem_union.mp hx with a | a
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp a
        exact (Finset.mem_filter.mp he).2
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp a
        exact (link_color J C φ i e he).1
    have dis : Disjoint s l := by
      apply Finset.disjoint_left.mpr
      intro x hs hl
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hl
      have spoke : J.core (root i) ∈ ((J.embed i).mapEdgeSet e).val :=
        Sym2.mem_map.mpr ⟨none,hits e he,J.glue i⟩
      exact proper _ _ (distinct_edges J i e a)
        ⟨_,spoke,Sym2.mem_map.mpr ⟨root i,(Finset.mem_filter.mp ha).2,rfl⟩⟩ (Fin.ext eq.symm)
    have sc : s.card = spokes.card :=
      Finset.card_image_of_injOn (injection _ (J.embed_inj i) φ proper none spokes hits)
    have lc : l.card = links.card := Finset.card_image_of_injOn
      (injection _ J.core_inj φ proper (root i) links (fun _ h => (Finset.mem_filter.mp h).2))
    have k := Finset.card_le_card sl
    rwa [Finset.card_union_of_disjoint dis,sc,lc,double_size blocks] at k
  have sum : surviving.card + D.card = d*N+(R i).card :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)).trans (Finset.card_univ.trans count)
  have part : (surviving \ spokes).card + spokes.card = surviving.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change ((R i).card-2*t) + (links.card-min t (2*t-(R i).card)) ≤ D.card
  omega

include proper in
theorem total_cost [Fintype V] [DecidableEq V] [Fintype Z] (c : AbsenceAssignment V) (avoid : ∀ e : G.edgeSet, ∀ v ∈ e.val, (φ e).val ∉ c v) :
    (marked J φ P \ good J C φ).card + (∑ i, (spoiled J φ c₀ i).card) ≤ deletionCost c₀ c := by
  classical
  let A := marked J φ P \ good J C φ
  let F := A.image J.core.mapEdgeSet
  let D (i : Z) := (spoiled J φ c₀ i).image (J.embed i).mapEdgeSet
  have dis : ((Finset.univ : Finset Z) : Set Z).PairwiseDisjoint D := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,eq⟩ := Finset.mem_image.mp hj
    obtain ⟨a,ha⟩ := a
    induction a using Sym2.ind with
    | _ x y =>
      have mem : J.embed i x ∈ ((J.embed j).mapEdgeSet b).val := by
        rw [eq]
        exact Sym2.mem_map.mpr ⟨x,Sym2.mem_mk_left _ _,rfl⟩
      obtain ⟨z,_,h⟩ := Sym2.mem_map.mp mem
      exact ne (J.separate i j x z h.symm)
  have sep : Disjoint F (Finset.univ.biUnion D) := by
    apply Finset.disjoint_left.mpr
    intro e he hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,_,k⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨b,_,eq⟩ := Finset.mem_image.mp k
    exact distinct_edges J i b a eq
  have bad (e : G.edgeSet) (he : e ∈ F ∪ Finset.univ.biUnion D) : ¬clean φ c₀ e := by
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp ha
      exact fun ok => hn (Finset.mem_filter.mpr ⟨hs,ok⟩)
    · obtain ⟨i,_,k⟩ := Finset.mem_biUnion.mp h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp k
      exact (Finset.mem_filter.mp hb).2
  have h := charge φ proper c₀ c avoid _ bad
  have size (i : Z) : (D i).card = (spoiled J φ c₀ i).card :=
    Finset.card_image_of_injective _ (SimpleGraph.Hom.mapEdgeSet.injective _ (J.embed_inj i))
  have top : F.card = A.card :=
    Finset.card_image_of_injective _ (SimpleGraph.Hom.mapEdgeSet.injective _ J.core_inj)
  rw [Finset.card_union_of_disjoint sep,Finset.card_biUnion dis,top] at h
  simpa only [size] using h

end Assembly

theorem theorem4_deletion : Theorem4_DeletionStmt.{u} := by
  classical
  intro W V Z _ _ _ _ _ S G d t root X _ _ H R J P c₀ _ _ blocks C c schedule
  obtain ⟨φ,proper,avoid⟩ := schedule
  let roots := Finset.univ.image root
  let m := Function.extend root (fun i => (R i).card) (fun _ => 0)
  let loss := Function.extend root (fun i => (spoiled J φ c₀ i).card) (fun _ => 0)
  have localCost (v : W) (hv : v ∈ roots) :
      (m v-2*t) + (edgeDegree (good J C φ) v - portCapacity roots m t v) ≤ loss v := by
    rw [portCapacity,ite_eq_left hv]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    unfold m loss
    rw [J.distinct.extend_apply,J.distinct.extend_apply]
    exact lobe_cost J C φ proper blocks i
  have total : (∑ v ∈ roots, loss v) = ∑ i, (spoiled J φ c₀ i).card := by
    rw [show roots = Finset.univ.image root from rfl,Finset.sum_image J.distinct.injOn]
    exact Finset.sum_congr rfl (fun i _ => J.distinct.extend_apply _ _ i)
  have bound := Deficiency.lower roots m t (marked J φ P) (good J C φ)
    (Finset.filter_subset _ _) (demand J φ proper blocks) (seed J C φ proper blocks m) loss localCost
  rw [total] at bound
  exact bound.trans (total_cost J C φ proper c avoid)

end SchauzAbsence.Deletion
