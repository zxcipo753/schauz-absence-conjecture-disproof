module

public import SchauzAbsence.Vizing
public import SchauzAbsence.EditDistance
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.UniqueColorable

open SchauzAbsence.SpecGate
open scoped BigOperators Classical

/-- Retain the prescribed three-coloring. Use d fresh names for d edge classes
and color the final matching with vertex names absent at both endpoints. -/
theorem extend_three {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : maxDegree G = d) (f : G.Coloring (Fin 3)) :
    HasRestrictedTotalColoring G (d+3) 3 := by
  classical
  obtain ⟨ψ, proper⟩ := hd ▸ Vizing.edgeColoring G
  have spare (e : G.edgeSet) : ∃ c : Fin 3, ∀ v ∈ e.val, c ≠ f v := by
    obtain ⟨e,_⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have three : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
      obtain ⟨c, ha, hb⟩ := three (f x) (f y)
      exact ⟨c, fun v hv => (Sym2.mem_iff.mp hv).elim (fun h => h ▸ ha) (fun h => h ▸ hb)⟩
  let c (e : G.edgeSet) := Classical.choose (spare e)
  let name (i : Fin 3) : Fin (d+3) := i.castLE (by omega)
  let edge (e : G.edgeSet) : Fin (d+3) :=
    if h : (ψ e).val < d then ⟨3+(ψ e).val,by omega⟩ else name (c e)
  have edge_val (e : G.edgeSet) :
      (edge e).val = if (ψ e).val < d then 3+(ψ e).val else (c e).val := by
    by_cases h : (ψ e).val < d
    · rw [ite_eq_left h]
      exact congrArg Fin.val (show edge e = ⟨3+(ψ e).val, by omega⟩ from dite_eq_left h)
    · rw [ite_eq_right h]
      exact congrArg Fin.val (show edge e = name (c e) from dite_eq_right h)
  let Φ : TotalColoring G (d+3) := {
    vColor := fun v => name (f v)
    eColor := edge
    vertices := fun h eq => f.valid h (Fin.castLE_injective (by omega : 3 ≤ d+3) eq)
    edges := by
      intro e j ne meet eq
      have n := proper e j ne meet
      have q : (edge e).val = (edge j).val := congrArg Fin.val eq
      have he := (ψ e).isLt
      have hj := (ψ j).isLt
      have ce := (c e).isLt
      have cj := (c j).isLt
      apply n
      apply Fin.ext
      rw [edge_val e, edge_val j] at q
      split_ifs at q <;> omega
    incidence := by
      intro e v hv eq
      have q : (f v).val = (edge e).val := congrArg Fin.val eq
      rw [edge_val] at q
      have lt := (f v).isLt
      by_cases h : (ψ e).val < d
      · rw [ite_eq_left h] at q
        omega
      · rw [ite_eq_right h] at q
        exact Classical.choose_spec (spare e) v hv (Fin.ext q.symm) }
  refine ⟨Φ, ?_⟩
  have sub : Finset.univ.image Φ.vColor ⊆ Finset.univ.image name := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (f x))
  exact (Finset.card_le_card sub).trans (by simpa using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := name)))

/-- A total coloring that uses at most the chromatic number on its vertices
induces an optimal coloring with an injection of its names into the full palette. -/
theorem optimal_of_restricted {V : Type*} [Fintype V] {G : SimpleGraph V} {k q : ℕ}
    (chromatic : ChromaticNumberEq G k) (Φ : TotalColoring G q)
    (few : (Finset.univ.image Φ.vColor).card ≤ k) :
    ∃ (f : G.Coloring (Fin k)) (ι : Fin k ↪ Fin q), ∀ v, ι (f v) = Φ.vColor v := by
  classical
  let S := Finset.univ.image Φ.vColor
  let r := Fintype.card S
  let toS (v : V) : S := ⟨Φ.vColor v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  let b := Fintype.equivFin S
  let f : G.Coloring (Fin r) := SimpleGraph.Coloring.mk (b ∘ toS) (by
    intro u v h eq
    exact Φ.vertices h (congrArg Subtype.val (b.injective eq)))
  have le : r ≤ k := by simpa [r,S] using few
  have eq : k = r := le_antisymm (le_of_not_gt (fun h => chromatic.2 r h ⟨f⟩)) le
  subst k
  let ι : Fin r ↪ Fin q := b.symm.toEmbedding.trans (Function.Embedding.subtype _)
  exact ⟨f, ι, fun v => congrArg Subtype.val (b.symm_apply_apply (toS v))⟩

theorem obstruct_optimal {V : Type*} [Fintype V] {G : SimpleGraph V} {k q : ℕ}
    (chromatic : ChromaticNumberEq G k)
    (changed : ∀ (f : G.Coloring (Fin k)) (ι : Fin k ↪ Fin q) (Φ : TotalColoring G q),
      0 < editCount Φ (ι ∘ f)) : ¬HasRestrictedTotalColoring G q k := by
  rintro ⟨Φ, few⟩
  obtain ⟨f,ι,h⟩ := optimal_of_restricted chromatic Φ few
  have pos := changed f ι Φ
  simp [editCount, h] at pos

theorem restricted_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {k p q : ℕ}
    (le : p ≤ q) (h : HasRestrictedTotalColoring G p k) : HasRestrictedTotalColoring G q k := by
  obtain ⟨Φ, few⟩ := h
  let inc (i : Fin p) := i.castLE le
  let Ψ : TotalColoring G q := {
    vColor := inc ∘ Φ.vColor
    eColor := inc ∘ Φ.eColor
    vertices := fun h eq => Φ.vertices h (Fin.castLE_injective le eq)
    edges := fun e f ne meet eq => Φ.edges e f ne meet (Fin.castLE_injective le eq)
    incidence := fun e v hv eq => Φ.incidence e v hv (Fin.castLE_injective le eq) }
  refine ⟨Ψ, ?_⟩
  change (Finset.univ.image (inc ∘ Φ.vColor)).card ≤ k
  rw [← Finset.image_image]
  exact Finset.card_image_le.trans few

theorem restricted_three_minimum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (degree : maxDegree G = d) (color : G.Coloring (Fin 3))
    (lower : ¬HasRestrictedTotalColoring G (d+2) 3) : MinRestrictedTotalPaletteEq G 3 (d+3) :=
  ⟨extend_three G d degree color, fun r hr h => lower (restricted_mono (by omega : r ≤ d+2) h)⟩

namespace Centers

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

abbrev original (b : Bool) (i : I) : CenterVertices I J := .inl (b,i)
abbrev center (j : J) : CenterVertices I J := .inr j

structure System (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] where
  group : J → K
  active : J → I → Prop
  partner : J → I → I
  permutes : ∀ c, Set.BijOn (partner c) {i | active c i} {i | active c i}
  separate : ∀ {c b i}, active c i → active b i → partner c i = partner b i → c = b

variable (S : System I J K)

namespace System

abbrev graph := centerGraph S.group S.active S.partner
abbrev cross (i j : I) := (S.graph).Adj (original false i) (original true j)

def kind : CenterVertices I J → Bool ⊕ K
  | .inl (b,_) => .inl b
  | .inr c => .inr (S.group c)

def canonical : S.graph.Coloring (Bool ⊕ K) := SimpleGraph.Coloring.mk S.kind (by
  rintro (⟨b,i⟩ | c) (⟨t,j⟩ | e) h eq
  · obtain rfl := Sum.inl.inj eq
    cases b <;> exact h
  · cases eq
  · cases eq
  · exact h (Sum.inr.inj eq))

end System

open _root_.SchauzAbsence.UniqueColorable.Centers.System

/-- At a shore vertex the missing cross neighbors correspond bijectively to its incident centers. -/
theorem original_degree (b : Bool) (i : I) : S.graph.degree (original b i) = Fintype.card I := by
  classical
  let C := Finset.univ.filter (fun c => S.active c i)
  let mate (c : C) : I := if b = false then S.partner c.val i else
    Classical.choose ((S.permutes c.val).surjOn (Finset.mem_filter.mp c.property).2)
  have other (c : C) (hb : b = true) : S.active c.val (mate c) ∧ S.partner c.val (mate c) = i := by
    simpa [mate,hb] using Classical.choose_spec ((S.permutes c.val).surjOn (Finset.mem_filter.mp c.property).2)
  have inj : Function.Injective mate := by
    intro c e eq
    apply Subtype.ext
    cases hb : b with
    | false =>
      apply S.separate (Finset.mem_filter.mp c.property).2 (Finset.mem_filter.mp e.property).2
      simpa [mate,hb] using eq
    | true =>
      obtain ⟨hc,ec⟩ := other c hb
      obtain ⟨he,ee⟩ := other e hb
      apply S.separate hc (eq ▸ he)
      exact ec.trans (by simpa [eq] using ee.symm)
  let lost := Finset.univ.image mate
  have iff (j : I) : S.graph.Adj (original b i) (original (!b) j) ↔ j ∉ lost := by
    cases hb : b with
    | false =>
      change (¬∃ c, S.active c i ∧ S.partner c i = j) ↔ _
      simp only [lost,Finset.mem_image,Finset.mem_univ,true_and,mate,hb,ite_true]
      exact not_congr ⟨fun ⟨c,hc,eq⟩ => ⟨⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩,eq⟩,
        fun ⟨c,eq⟩ => ⟨c.val,(Finset.mem_filter.mp c.property).2,eq⟩⟩
    | true =>
      change (¬∃ c, S.active c j ∧ S.partner c j = i) ↔ _
      apply not_congr
      constructor
      · rintro ⟨c,hc,eq⟩
        have ai : S.active c i := eq ▸ (S.permutes c).mapsTo hc
        let k : C := ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai⟩⟩
        obtain ⟨hk,ek⟩ := other k hb
        exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(S.permutes c).injOn hk hc (ek.trans eq.symm)⟩
      · intro h
        obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨c.val,other c hb⟩
  let o (j : I) : CenterVertices I J := original (!b) j
  let z (c : J) : CenterVertices I J := center c
  have nb : S.graph.neighborFinset (original b i) = (lostᶜ.image o) ∪ (C.image z) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨t,j⟩ | c
    · by_cases e : t = !b
      · subst t
        simp [o,z,iff]
      · have eq : t=b := by cases t <;> cases b <;> simp_all
        subst t
        cases b <;> simp [o,z,graph,centerGraph]
    · cases b <;> simp [o,z,C,graph,centerGraph]
  have dis : Disjoint (lostᶜ.image o) (C.image z) := by
    apply Finset.disjoint_left.mpr
    rintro v ho hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨c,_,bad⟩ := Finset.mem_image.mp hz
    cases bad
  rw [← SimpleGraph.card_neighborFinset_eq_degree,nb,Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (show Function.Injective o from fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)),
    Finset.card_image_of_injective _ (show Function.Injective z from fun _ _ e => Sum.inr.inj e)]
  have lost_size : lost.card = C.card := by simp [lost,Finset.card_image_of_injective _ inj]
  have sum := Finset.card_compl_add_card lost
  omega

theorem center_degree (c : J) : S.graph.degree (center c) =
    2*(Finset.univ.filter (S.active c)).card + (Finset.univ.filter (fun j => S.group j ≠ S.group c)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let p := S.graph.Adj (center c)
  have nb : S.graph.neighborFinset (center c) = Finset.univ.filter p := by ext v; simp [p]
  rw [nb, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [p, graph, centerGraph, ne_comm, Finset.card_filter, two_mul]
  congr! 2; split_ifs <;> simp_all

def System.overlap (c e : J) : Prop := S.group c = S.group e ∧ ∃ i j, S.cross i j ∧
  S.active c i ∧ S.active c j ∧ S.active e i ∧ S.active e j ∧
  ∀ k, ∃ b, S.group b = k ∧ S.active b i ∧ S.active b j

/-- A cross edge together with one common center from every group is a clique
with one representative of each color. -/
structure Geometry where
  leftBase : I
  rightBase : I
  baseEdge : S.cross leftBase rightBase
  baseCenter : K → J
  baseGroup : ∀ k, S.group (baseCenter k) = k
  baseLeft : ∀ k, S.active (baseCenter k) leftBase
  baseRight : ∀ k, S.active (baseCenter k) rightBase
  cover : ∀ i k, ∃ c, S.group c = k ∧ S.active c i
  centerActive : ∀ c, ∃ i, S.active c i
  leftCommon : ∀ i j, ∃ l, S.cross i l ∧ S.cross j l
  rightCommon : ∀ i j, ∃ l, S.cross l i ∧ S.cross l j
  compareCenters : ∀ c e, S.group c = S.group e → Relation.ReflTransGen S.overlap c e

variable (T : Geometry S)

def representative : Bool ⊕ K → CenterVertices I J
  | .inl false => original false T.leftBase
  | .inl true => original true T.rightBase
  | .inr k => center (T.baseCenter k)

theorem rep_clique {a b : Bool ⊕ K} (he : a ≠ b) :
    S.graph.Adj (representative S T a) (representative S T b) := by
  rcases a with a | a <;> rcases b with b | b
  · cases a <;> cases b
    · exact False.elim (he rfl)
    · exact T.baseEdge
    · exact T.baseEdge.symm
    · exact False.elim (he rfl)
  · cases a <;> first | exact T.baseLeft _ | exact T.baseRight _
  · cases b <;> first | exact T.baseLeft _ | exact T.baseRight _
  · change S.group _ ≠ S.group _
    simpa [T.baseGroup] using (show a ≠ b from fun h => he (congrArg Sum.inr h))

noncomputable def palette {k : ℕ} (card : Fintype.card K+2=k) (f : S.graph.Coloring (Fin k)) :
    (Bool ⊕ K) ≃ Fin k :=
  Equiv.ofBijective (f ∘ representative S T) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ eq => by by_contra ne; exact f.valid (rep_clique S T ne) eq,
      by simpa [Nat.add_comm] using card⟩)

include T in
private theorem force_step {k : ℕ} (card : Fintype.card K+2=k) (f : S.graph.Coloring (Fin k))
    (c e : J) (touch : S.overlap c e) : f (center c) = f (center e) := by
  obtain ⟨same,i,j,hij,ci,cj,ei,ej,all⟩ := touch
  classical
  choose w group hitI hitJ using all
  let pick (a : K) := if a = S.group c then c else w a
  have gr (a : K) : S.group (pick a) = a := by by_cases h : a=S.group c <;> simp [pick,h,group]
  have ai (a : K) : S.active (pick a) i := by by_cases h : a=S.group c <;> simp [pick,h,ci,hitI]
  have aj (a : K) : S.active (pick a) j := by by_cases h : a=S.group c <;> simp [pick,h,cj,hitJ]
  let T' : Geometry S := { T with
    leftBase := i
    rightBase := j
    baseEdge := hij
    baseCenter := pick
    baseGroup := gr
    baseLeft := ai
    baseRight := aj }
  let p := palette S T' card f
  obtain ⟨u,eq⟩ := p.surjective (f (center e))
  rcases u with b | a
  · cases b
    · exact False.elim (f.valid (show S.graph.Adj (original false i) (center e) from ei) eq)
    · exact False.elim (f.valid (show S.graph.Adj (original true j) (center e) from ej) eq)
  · by_cases h : a=S.group c
    · subst a
      simpa [p,palette,representative,T',pick] using eq
    · have ed : S.graph.Adj (center (pick a)) (center e) := by
        change S.group (pick a) ≠ S.group e
        rw [gr,←same]
        exact h
      exact False.elim (f.valid ed eq)

include T in
theorem force_group {k : ℕ} (card : Fintype.card K+2=k) (f : S.graph.Coloring (Fin k))
    (c e : J) (same : S.group c = S.group e) : f (center c) = f (center e) := by
  have h : Relation.ReflTransGen S.overlap c e := T.compareCenters c e same
  clear same
  induction h with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (force_step S T card f _ _ edge)

theorem rigid {k : ℕ} (card : Fintype.card K+2=k) (f : S.graph.Coloring (Fin k))
    (v : CenterVertices I J) : f v = palette S T card f (S.kind v) := by
  let p := palette S T card f
  have originalKind (b : Bool) (i : I) : ∃ t : Bool, f (original b i) = p (.inl t) := by
    obtain ⟨u,eq⟩ := p.surjective (f (original b i))
    rcases u with t | a
    · exact ⟨t,eq.symm⟩
    · obtain ⟨c,g,act⟩ := T.cover i a
      have h := force_group S T card f c (T.baseCenter a) (g.trans (T.baseGroup a).symm)
      have ed : S.graph.Adj (original b i) (center c) := by cases b <;> exact act
      exact False.elim (f.valid ed (eq.symm.trans h.symm))
  have equal (b : Bool) (i j : I) : f (original b i) = f (original b j) := by
    obtain ⟨t,hi,hj⟩ : ∃ t, S.graph.Adj (original b i) (original (!b) t) ∧
        S.graph.Adj (original b j) (original (!b) t) := by
      cases b
      · exact T.leftCommon _ _
      · obtain ⟨t,hi,hj⟩ := T.rightCommon i j
        exact ⟨t,hi.symm,hj.symm⟩
    obtain ⟨u,eu⟩ := originalKind b i
    obtain ⟨v,ev⟩ := originalKind b j
    obtain ⟨w,ew⟩ := originalKind (!b) t
    have hu : u ≠ w := fun eq => f.valid hi (eu.trans (eq ▸ ew.symm))
    have hv : v ≠ w := fun eq => f.valid hj (ev.trans (eq ▸ ew.symm))
    have h : u=v := by cases u <;> cases v <;> cases w <;> simp_all
    exact eu.trans (h ▸ ev.symm)
  rcases v with ⟨b,i⟩ | c
  · cases b
    · exact equal false i T.leftBase
    · exact equal true i T.rightBase
  · exact force_group S T card f c _ (T.baseGroup _).symm

include T in
theorem unique {k : ℕ} (card : Fintype.card K+2=k) : IsUniquelyKColorable S.graph k := by
  let e : (Bool ⊕ K) ≃ Fin k := Fintype.equivFinOfCardEq (by simpa [Nat.add_comm] using card)
  have color : S.graph.Coloring (Fin k) := SimpleGraph.Coloring.mk (e ∘ S.kind) (by
    intro x y h eq
    exact S.canonical.valid h (e.injective eq))
  refine ⟨⟨⟨color⟩,?_⟩,?_⟩
  · rintro r hr ⟨f⟩
    have inj : Function.Injective (f ∘ representative S T) := by
      intro a b eq
      by_contra ne
      exact f.valid (rep_clique S T ne) eq
    have h := Fintype.card_le_of_injective _ inj
    simp [Nat.add_comm] at h
    omega
  · intro f g
    let p := palette S T card f
    let q := palette S T card g
    exact ⟨p.symm.trans q,fun v => by
      simp [p, q, rigid S T card f v, rigid S T card g v]⟩

include T in
theorem connected : S.graph.Connected := by
  have left (i : I) : S.graph.Reachable (original false T.leftBase) (original false i) := by
    obtain ⟨j,l,r⟩ := T.leftCommon T.leftBase i
    exact l.reachable.trans r.symm.reachable
  refine DenseFamily.connected_of_reach (G := S.graph) (original false T.leftBase) ?_
  rintro (⟨b,i⟩ | c)
  · cases b
    · exact left i
    · obtain ⟨j,adj,_⟩ := T.rightCommon i i
      exact (left j).trans adj.reachable
  · obtain ⟨i,adj⟩ := T.centerActive c
    exact (left i).trans ((show S.graph.Adj (original false i) (center c) from adj).reachable)

private theorem matching_hits {V A : Type*} [Fintype A] {G : SimpleGraph V} (T : Finset G.edgeSet)
    (vertex : A → V) (hits : ∀ e ∈ T, ∃ i, vertex i ∈ e.val)
    (dis : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) : T.card ≤ Fintype.card A := by
  classical
  let key (e : T) := Classical.choose (hits e.val e.property)
  have hit (e : T) : vertex (key e) ∈ e.val.val := Classical.choose_spec (hits e.val e.property)
  have inj : Function.Injective key := by
    intro e f eq
    apply Subtype.ext
    by_contra ne
    exact dis _ e.property _ f.property ne ⟨vertex (key e),hit e,eq ▸ hit f⟩
  simpa using Fintype.card_le_of_injective key inj

theorem ordinary_ends (e : S.graph.edgeSet) (hn : ∀ j, center j ∉ e.val) :
    ∃ i j, original false i ∈ e.val ∧ original true j ∈ e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    rcases u with ⟨b,i⟩ | c <;> rcases v with ⟨t,j⟩ | a
    · cases b <;> cases t
      · exact False.elim he
      · exact ⟨i,j,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
      · exact ⟨j,i,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _⟩
      · exact False.elim he
    · exact False.elim (hn a (Sym2.mem_mk_right _ _))
    · exact False.elim (hn c (Sym2.mem_mk_left _ _))
    · exact False.elim (hn c (Sym2.mem_mk_left _ _))

theorem shore_capacity [DecidableEq I] [DecidableEq J] {q : ℕ} (name : (Bool ⊕ K) ↪ Fin q) (b : Bool) :
    CapacityBound (⊤ : S.graph.Subgraph) (name ∘ S.kind) (name (.inl b)) (Fintype.card J) := by
  intro A _ avail dis
  refine matching_hits A center (fun e he => ?_) dis
  by_contra! none
  obtain ⟨i,j,hi,hj⟩ := ordinary_ends S e none
  cases b
  · exact avail _ he _ hi rfl
  · exact avail _ he _ hj rfl

theorem center_capacity [DecidableEq I] [DecidableEq J] {q : ℕ} (name : (Bool ⊕ K) ↪ Fin q) (k : K) (one : ∀ j, S.group j=k) :
    CapacityBound (⊤ : S.graph.Subgraph) (name ∘ S.kind) (name (.inr k)) (Fintype.card I) := by
  intro A _ avail dis
  refine matching_hits A (original false) (fun e he => ?_) dis
  have hn (j : J) (mem : center j ∈ e.val) : False :=
    avail _ he _ mem (congrArg (fun a => name (.inr a)) (one j))
  obtain ⟨i,_,hi,_⟩ := ordinary_ends S e hn
  exact ⟨i,hi⟩

private theorem sum_three {q : ℕ} (a b c : Fin q) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x y z N : ℕ) :
    (∑ i : Fin q, if i=a then x else if i=b then y else if i=c then z else N) =
      x+y+z+(q-3)*N := by
  classical
  let U : Finset (Fin q) := Finset.univ
  let A := U.erase a
  let B := A.erase b
  let C := B.erase c
  let w (i : Fin q) := if i=a then x else if i=b then y else if i=c then z else N
  have aU : a∈U := Finset.mem_univ _
  have bA : b∈A := by simp [A,U,ab.symm]
  have cB : c∈B := by simp [B,A,U,ac.symm,bc.symm]
  have ca := Finset.card_erase_add_one aU
  have cb := Finset.card_erase_add_one bA
  have cc := Finset.card_erase_add_one cB
  have cardC : C.card=q-3 := by
    change A.card+1=U.card at ca
    change B.card+1=A.card at cb
    change C.card+1=B.card at cc
    have cu : U.card=q := by simp [U]
    omega
  have rest : (∑ i ∈ C, w i)=C.card*N := by
    calc
      _ = ∑ _i ∈ C, N := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [C,B,A,U,Finset.mem_erase,Finset.mem_univ,and_true] at hi
        simp [w,hi.1,hi.2.1,hi.2.2]
      _ = _ := by simp
  have Aeq := Finset.add_sum_erase U w aU
  have Beq := Finset.add_sum_erase A w bA
  have Ceq := Finset.add_sum_erase B w cB
  change w a + (∑ i ∈ A, w i) = ∑ i ∈ U, w i at Aeq
  change w b + (∑ i ∈ B, w i) = ∑ i ∈ A, w i at Beq
  change w c + (∑ i ∈ C, w i) = ∑ i ∈ B, w i at Ceq
  change (∑ i ∈ U, w i) = _
  rw [← Aeq,← Beq,← Ceq,rest,cardC]
  simp [w,ab.symm,ac.symm,bc.symm,Nat.add_assoc]

include T in
theorem edit_capacity [DecidableEq I] [DecidableEq J] {k d N s : ℕ} (card : Fintype.card K + 2 = k) (c₀ : K)
    (order : Fintype.card (CenterVertices I J) = 2*N+1)
    (third : ∀ name : (Bool ⊕ K) ↪ Fin (d+2),
      CapacityBound (⊤ : S.graph.Subgraph) (name ∘ S.kind) (name (.inr c₀)) s)
    (f : S.graph.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)) (Φ : TotalColoring S.graph (d+2)) :
    Fintype.card S.graph.edgeSet ≤ 2*Fintype.card J+s+(d+2-3)*N+editCount Φ (ι ∘ f) := by
  let name := (palette S T card f).toEmbedding.trans ι
  have fn : ι ∘ f = name ∘ S.kind := funext (fun x => congrArg ι (rigid S T card f x))
  let a := name (.inl false)
  let b := name (.inl true)
  let c := name (.inr c₀)
  let w (i : Fin (d+2)) := if i=a then Fintype.card J else if i=b then Fintype.card J else if i=c then s else N
  have ab : a ≠ b := fun h => Bool.false_ne_true (Sum.inl.inj (name.injective h))
  have ac : a ≠ c := fun h => by cases name.injective h
  have bc : b ≠ c := fun h => by cases name.injective h
  have all (i : Fin (d+2)) : CapacityBound (⊤ : S.graph.Subgraph) (name ∘ S.kind) i (w i) := by
    by_cases ha : i=a
    · subst i
      simpa [w] using shore_capacity S name false
    by_cases hb : i=b
    · subst i
      simpa [w,ha] using shore_capacity S name true
    by_cases hc : i=c
    · subst i
      simpa [w,ha,hb] using third name
    · intro A _ _ dis
      have e := DenseFamily.matching_size A dis
      rw [order] at e
      simpa [w,ha,hb,hc] using (show A.card ≤ N by omega)
  have bound := EditDistance.capacity_bound (⊤ : S.graph.Subgraph) (name ∘ S.kind) w Φ all
  have wsum := sum_three a b c ab ac bc (Fintype.card J) (Fintype.card J) s N
  change (∑ i, w i) = _ at wsum
  rw [EditDistance.subEdges_top,Finset.card_univ,wsum,←fn] at bound
  omega

theorem overfull_class_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {d N : ℕ} (mx : maxDegree G = d) (order : Fintype.card V=2*N+1)
    (edges : d*N < Fintype.card G.edgeSet) : IsClassTwo G := by
  classical
  let q := chromaticIndex G
  have up := Vizing.appendixA G
  obtain ⟨φ,hφ⟩ : HasEdgeColoring G q :=
    Nat.sInf_mem (s := {r | HasEdgeColoring G r}) ⟨_,Vizing.edgeColoring G⟩
  have total := DenseFamily.edge_count_le_palette_mul Finset.univ φ hφ order.le
  rw [Finset.card_univ] at total
  have le : d < q := by
    by_contra! bad
    have := Nat.mul_le_mul_right N bad
    omega
  change q = maxDegree G+1
  change q ≤ maxDegree G+1 at up
  omega

theorem degree_sum (d : ℕ) (size : Fintype.card I=d) :
    2*Fintype.card S.graph.edgeSet = 2*d*d + ∑ c : J, S.graph.degree (center c) := by
  classical
  have h := S.graph.sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at h
  rw [← h,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have old (b : Bool) (i : I) : S.graph.degree (.inl (b,i)) = d :=
    (original_degree S b i).trans size
  simp only [old,Finset.sum_const,Finset.card_univ,smul_eq_mul,size]
  ring

end Centers

namespace Many

open Centers

def extra (u : ℕ) (i : Fin u) := if i.val+1=u ∧ Even u then 1 else 0
abbrev J (u : ℕ) := Σ i : Fin u, Fin (3+extra u i)
abbrev H (u : ℕ) := Fintype.card (J u)
abbrev Block (t : ℕ) := Fin 3 × Fin (2*t+1)
abbrev I (u t : ℕ) := Block t × Fin (H u+1)

theorem number {u : ℕ} (hu : 0<u) : H u = 3*u + if Even u then 1 else 0 := by
  classical
  rw [H,Fintype.card_sigma]
  simp only [Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  let last : Fin u := ⟨u-1,by omega⟩
  have eq (i : Fin u) : i.val+1=u ↔ i=last := by
    rw [Fin.ext_iff]
    change i.val+1=u ↔ i.val=u-1
    omega
  by_cases ev : Even u <;> simp [extra,eq,ev,Nat.mul_comm]

theorem number_odd {u : ℕ} (hu : 0<u) : Odd (H u) := by
  rw [number hu]
  rcases Nat.even_or_odd u with e | o
  · obtain ⟨a,ea⟩ := e
    refine ⟨3*a,?_⟩
    simp [show Even u from ⟨a,ea⟩]
    omega
  · obtain ⟨a,ea⟩ := o
    have en : ¬Even u := by rintro ⟨v,ev⟩; omega
    refine ⟨3*a+1,?_⟩
    simp [en]
    omega

def stripe {u : ℕ} (c : J u) : Fin 3 :=
  if hn : c.2.val<3 then ⟨_,hn⟩ else 1

def atType {u : ℕ} (k : Fin u) (v : Fin 3) : J u :=
  ⟨k,⟨v.val,by have := v.isLt; omega⟩⟩

@[simp] theorem stripe_at {u : ℕ} (k : Fin u) (v : Fin 3) : stripe (atType k v) = v := by
  simp [atType,stripe,v.isLt]

def sees {t : ℕ} (c : Fin 3) (i : Block t) : Prop :=
  i.1 = c ∨ i.1 = c+1 ∧ i.2.val < t

noncomputable def code {u : ℕ} (c : J u) : Fin (H u+1) := (Fintype.equivFin (J u) c).castSucc

noncomputable def system (u t : ℕ) : System (I u t) (J u) (Fin u) where
  group := Sigma.fst
  active c i := sees (stripe c) i.1
  partner c i := (i.1,i.2+code c)
  permutes c := by
    refine ⟨fun _ h => h,?_,?_⟩
    · intro i _ j _ eq
      have h1 : i.1 = j.1 := (Prod.ext_iff.mp eq).1
      have h2 : i.2 + code c = j.2 + code c := (Prod.ext_iff.mp eq).2
      exact Prod.ext h1 (add_right_cancel h2)
    · intro i hi
      exact ⟨(i.1,i.2-code c),hi,Prod.ext rfl (sub_add_cancel _ _)⟩
  separate := by
    intro c e i _ _ eq
    apply (Fintype.equivFin (J u)).injective
    have h2 : i.2 + code c = i.2 + code e := (Prod.ext_iff.mp eq).2
    exact Fin.castSucc_injective _ (add_left_cancel h2)

theorem cross_of_block {u t : ℕ} (i j : I u t) (diff : i.1 ≠ j.1) : (system u t).cross i j := by
  rintro ⟨c,_,eq⟩
  exact diff (Prod.ext_iff.mp eq).1

theorem has_stripe (a b : Fin 3) : ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by
  exact (by decide : ∀ a b : Fin 3, ∃ j : Fin 3, j ≠ a ∧ j ≠ b) a b

theorem overlap_stripe (a b : Fin 3) :
    ∃ j : Fin 3, (j=a ∨ j=a+1) ∧ (j=b ∨ j=b+1) := by
  exact (by decide : ∀ a b : Fin 3, ∃ j : Fin 3, (j=a ∨ j=a+1) ∧ (j=b ∨ j=b+1)) a b

def point (u t : ℕ) (s : Fin 3) (a : Fin (2*t+1)) : I u t := ((s,a),0)

theorem adjacent_points {u t : ℕ} (s : Fin 3) (a b : Fin (2*t+1)) (ne : a ≠ b) :
    (system u t).cross (point u t s a) (point u t s b) :=
  cross_of_block _ _ (fun e => ne (congrArg Prod.snd e))

noncomputable def geometry {u t : ℕ} (ht : 2 ≤ t) : Geometry (system u t) := by
  let a : Fin (2*t+1) := 0
  let b : Fin (2*t+1) := ⟨1,by omega⟩
  have ne : a ≠ b := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  refine {
    leftBase := point u t 0 a, rightBase := point u t 0 b
    baseEdge := adjacent_points 0 a b ne
    baseCenter := fun k => atType k 0
    baseGroup := fun _ => rfl
    baseLeft := fun k => Or.inl (stripe_at k 0).symm
    baseRight := fun k => Or.inl (stripe_at k 0).symm
    cover := ?_,centerActive := ?_,leftCommon := ?_,rightCommon := ?_, compareCenters := ?_ }
  · intro i k
    exact ⟨atType k i.1.1,rfl,Or.inl (stripe_at _ _).symm⟩
  · intro c
    exact ⟨point u t (stripe c) a,Or.inl rfl⟩
  · intro i j
    obtain ⟨s,si,sj⟩ := has_stripe i.1.1 j.1.1
    exact ⟨point u t s a,cross_of_block _ _ (fun eq => si (congrArg Prod.fst eq).symm),
      cross_of_block _ _ (fun eq => sj (congrArg Prod.fst eq).symm)⟩
  · intro i j
    obtain ⟨s,si,sj⟩ := has_stripe i.1.1 j.1.1
    exact ⟨point u t s a,cross_of_block _ _ (fun eq => si (congrArg Prod.fst eq)),
      cross_of_block _ _ (fun eq => sj (congrArg Prod.fst eq))⟩
  · intro c e same
    obtain ⟨s,hc,he⟩ := overlap_stripe (stripe c) (stripe e)
    have mem (k : Fin 3) (hk : s=k ∨ s=k+1) (l : Fin (2*t+1)) (small : l.val<t) :
        sees k (s,l) := hk.elim Or.inl (fun h => Or.inr ⟨h,small⟩)
    apply Relation.ReflTransGen.single
    exact ⟨same,point u t s a,point u t s b,adjacent_points _ _ _ ne,
      mem _ hc a (by dsimp [a]; omega),mem _ hc b (by dsimp [b]; omega),
      mem _ he a (by dsimp [a]; omega),mem _ he b (by dsimp [b]; omega),
      fun k => ⟨atType k s,rfl,Or.inl (stripe_at k s).symm,Or.inl (stripe_at k s).symm⟩⟩

private theorem seen_count (u t : ℕ) (c : J u) :
    (Finset.univ.filter ((system u t).active c)).card = (3*t+1)*(H u+1) := by
  classical
  let z := stripe c
  have ne : z ≠ z+1 := (by decide : ∀ z : Fin 3, z ≠ z+1) z
  let seg := Finset.univ.filter (fun l : Fin (2*t+1) => l.val<t)
  have seg_card : seg.card=t := by
    let emb : Fin t ↪ Fin (2*t+1) := Fin.castLEEmb (by omega)
    have eq : seg=Finset.univ.map emb := by
      ext i
      simp only [seg,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,
        fun ⟨j,eq⟩ => by have := congrArg Fin.val eq; dsimp [emb] at this; omega⟩
    simp [eq]
  let Q : Finset (Block t) :=
    ({z} : Finset (Fin 3)) ×ˢ Finset.univ ∪ ({z+1} : Finset (Fin 3)) ×ˢ seg
  have dis : Disjoint (({z} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin (2*t+1))))
      (({z+1} : Finset (Fin 3)) ×ˢ seg) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_univ,and_true] at a b
    exact ne (a.symm.trans b.1)
  have size : Q.card=3*t+1 := by
    change (({z} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin (2*t+1))) ∪
      ({z+1} : Finset (Fin 3)) ×ˢ seg).card = 3*t+1
    rw [Finset.card_union_of_disjoint dis]
    simp [seg_card]
    omega
  have eq : (Finset.univ.filter ((system u t).active c)) =
      Q ×ˢ (Finset.univ : Finset (Fin (H u+1))) := by
    ext ⟨⟨s, l⟩, r⟩
    simp [Q,seg,system,sees,z,eq_comm,and_comm]
  simp [eq,size]

private theorem group_count {u : ℕ} (c : J u) :
    (Finset.univ.filter (fun b : J u => b.1=c.1)).card = 3+extra u c.1 := by
  classical
  let emb : Fin (3+extra u c.1) ↪ J u :=
    ⟨fun x => ⟨c.1, x⟩, fun _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp e).2⟩
  have eq : (Finset.univ.filter (fun b : J u => b.1=c.1)) = Finset.univ.map emb := by
    ext b
    rcases b with ⟨i,l⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro e
      subst i
      exact ⟨l,rfl⟩
    · rintro ⟨j,e⟩
      exact (congrArg Sigma.fst e).symm
  simp [eq]

theorem family (k D₀ : ℕ) (hk : 3 ≤ k) :
    ∃ d ≥ D₀, ∃ (V : Type) (fin : Fintype V) (de : DecidableEq V),
      letI := fin
      letI := de
      ∃ G : SimpleGraph V, G.Connected ∧ maxDegree G=d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
        ¬HasRestrictedTotalColoring G (d+2) k ∧
        ∀ (f : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)) (Φ : TotalColoring G (d+2)),
          d ≤ 2*editCount Φ (ι ∘ f)+27*k := by
  classical
  let u := k-2
  let t := D₀+3
  let S := system u t
  let T : Geometry S := geometry (by dsimp [t]; omega)
  let d := Fintype.card (I u t)
  let E := Fintype.card S.graph.edgeSet
  have hu : 0<u := by dsimp [u]; omega
  have card : Fintype.card (Fin u)+2=k := by simp [u]; omega
  have ds : d = 3*(2*t+1)*(H u+1) := by simp [d,Block]
  have large : 9*H u < d ∧ D₀ ≤ d := by rw [ds]; dsimp [t]; constructor <;> nlinarith [Nat.zero_le (D₀*H u)]
  have Hbound : H u ≤ 3*(k-2)+1 := by rw [number hu]; dsimp [u]; split <;> omega
  let k₀ : Fin u := ⟨0,hu⟩
  have degree (c : J u) : S.graph.degree (center c) + (1+(3+extra u c.1)) = d := by
    have part := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (J u)))
      (fun b => b.1=c.1)
    rw [group_count c,Finset.card_univ] at part
    rw [Centers.center_degree,seen_count]
    have hgrp (inst : DecidablePred (fun j : J u => S.group j ≠ S.group c)) :
        (@Finset.filter _ (fun j : J u => S.group j ≠ S.group c) inst Finset.univ).card =
        (Finset.univ.filter (fun b : J u => b.1 ≠ c.1)).card := by
      congr 1; ext b; simp [S, system]
    rw [hgrp, ds]
    have part' : 3 + extra u c.1 + (Finset.univ.filter (fun b : J u => b.1 ≠ c.1)).card = H u := by
      simpa using part
    nlinarith
  have maxD : maxDegree S.graph = d := by
    refine le_antisymm (S.graph.maxDegree_le_of_forall_degree_le d ?_) ?_
    · rintro (⟨b,i⟩ | c)
      · exact (Centers.original_degree S b i).le
      · have h := degree c
        dsimp only [center] at h
        omega
    · have busy := Centers.original_degree S false T.leftBase
      dsimp only [d]
      rw [← busy]
      exact S.graph.degree_le_maxDegree (original false T.leftBase)
  have deficit (c : J u) : d ≤ S.graph.degree (center c)+5 := by
    rw [← degree c]
    unfold extra
    split_ifs <;> omega
  have deficitSum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => deficit c)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at deficitSum
  change H u*d ≤ (∑ c : J u, S.graph.degree (center c)) + H u*5 at deficitSum
  have total := Centers.degree_sum S d rfl
  change 2*E = _ at total
  obtain ⟨v,hv⟩ := number_odd hu
  let N := d+v
  have order : Fintype.card (CenterVertices (I u t) (J u)) = 2*N+1 := by
    change Fintype.card ((Bool × I u t) ⊕ J u) = _
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    change 2 * (3 * (2 * t + 1) * (H u + 1)) + H u = 2 * (d + v) + 1
    omega
  have margin : 2*(d*N)+d ≤ 2*E+5*H u := by
    dsimp [N]
    nlinarith [congrArg (fun n => n*d) hv]
  have excess : d*N < E := by omega
  have unique := Centers.unique S T card
  have forced (f : S.graph.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)) (Φ : TotalColoring S.graph (d+2)) :
      d ≤ 2*editCount Φ (ι ∘ f)+9*H u := by
    have third (name : (Bool ⊕ Fin u) ↪ Fin (d+2)) :
        CapacityBound (⊤ : S.graph.Subgraph) (name ∘ S.kind) (name (.inr k₀)) N := by
      intro A _ _ dis
      have q := DenseFamily.matching_size A dis
      rw [order] at q
      omega
    have cap := Centers.edit_capacity S T card k₀ order third f ι Φ
    change E ≤ 2*H u+N+(d+2-3)*N+_ at cap
    have recover : N+(d+2-3)*N = d*N := by
      rw [show N+(d+2-3)*N = (1+(d+2-3))*N by ring]
      congr 1
      omega
    have comb : 2*H u+N+(d+2-3)*N=2*H u+d*N := by rw [Nat.add_assoc,recover]
    rw [comb] at cap
    omega
  exact ⟨d,large.2,CenterVertices (I u t) (J u),inferInstance,inferInstance,S.graph,
    Centers.connected S T,maxD,unique,Centers.overfull_class_two _ maxD order excess,
    obstruct_optimal unique.1 (fun f ι Φ => by have := forced f ι Φ; omega),
    fun f ι Φ => by have := forced f ι Φ; omega⟩

end Many

namespace Three

open Centers
open Centers.System

theorem bij_on_finite {A : Type*} [Finite A] (f : A → A) (U : Set A)
    (map : Set.MapsTo f U U) (inj : Set.InjOn f U) : Set.BijOn f U U := by
  let g (x : U) : U := ⟨f x.val,map x.property⟩
  have gi : Function.Injective g := fun x y e => Subtype.ext (inj x.property y.property (congrArg Subtype.val e))
  have gs := Finite.surjective_of_injective gi
  refine ⟨map,inj,?_⟩
  intro a ha
  obtain ⟨x,eq⟩ := gs ⟨a,ha⟩
  exact ⟨x,x.property,congrArg Subtype.val eq⟩

private theorem room {d : ℕ} (c : Fin 3) : intervalStart d c.val+d/2 ≤ d := by
  fin_cases c <;> simp [intervalStart] <;> omega

theorem partner_value {d : ℕ} (hd : 12 ≤ d) (c : Fin 3) (i : Fin d) (a : threeActive d c i) :
    (threePartner d c i).val =
      if c.val=1 then if i.val+1 < intervalStart d 1+d/2 then i.val+1 else intervalStart d 1 else i.val := by
  have h := room (d := d) c
  change intervalStart d c.val ≤ i.val ∧ i.val < intervalStart d c.val+d/2 at a
  by_cases hc : c.val=1
  · simp only [hc] at h a
    by_cases insideInterval : i.val+1 < intervalStart d 1 + d/2
    · have sm : i.val - intervalStart d 1 + 1 < d/2 := by omega
      have cut : cutPartner d c.val i.val = i.val + 1 := by
        simp only [cutPartner, hc, ite_true, Nat.mod_eq_of_lt sm]
        omega
      have ltD : cutPartner d c.val i.val < d := by omega
      rw [threePartner, dite_eq_left ltD]
      simp only [hc, ite_true, insideInterval]
      exact hc ▸ cut
    · have eq : i.val - intervalStart d 1 + 1 = d/2 := by omega
      have cut : cutPartner d c.val i.val = intervalStart d 1 := by
        simp only [cutPartner, hc, ite_true, eq, Nat.mod_self, add_zero]
      have ltD : cutPartner d c.val i.val < d := by omega
      rw [threePartner, dite_eq_left ltD]
      simp only [hc, ite_true, insideInterval, ite_false]
      exact hc ▸ cut
  · simp [threePartner,cutPartner,hc,i.isLt]

def system (d : ℕ) (hd : 12 ≤ d) : System (Fin d) (Fin 3) Unit where
  group _ := ()
  active := threeActive d
  partner := threePartner d
  permutes c := by
    apply bij_on_finite
    · intro i he
      have v := partner_value hd c i he
      change inInterval d c.val i.val at he
      change inInterval d c.val (threePartner d c i).val
      unfold inInterval at *
      by_cases e : c.val=1
      · rw [e] at he ⊢
        rw [ite_eq_left e] at v
        split at v <;> omega
      · simp only [ite_eq_right e] at v
        omega
    · intro i hi j hj eq
      have x := partner_value hd c i hi
      have y := partner_value hd c j hj
      have q := congrArg Fin.val eq
      change inInterval d c.val i.val at hi
      change inInterval d c.val j.val at hj
      unfold inInterval at hi hj
      apply Fin.ext
      by_cases e : c.val=1
      · rw [e] at hi hj
        simp only [ite_eq_left e] at x y
        split at x <;> split at y <;> omega
      · simp only [ite_eq_right e] at x y
        omega
  separate := by
    intro c b i hc hb eq
    have l := partner_value hd c i hc
    have r := partner_value hd b i hb
    have z := congrArg Fin.val eq
    change inInterval d c.val i.val at hc
    change inInterval d b.val i.val at hb
    fin_cases c <;> fin_cases b <;> (
      simp [inInterval, intervalStart] at hc hb l r z
      try split_ifs at l r) <;> first | rfl | omega

private theorem forward {d : ℕ} (hd : 12 ≤ d) (i j : Fin d) (e : i.val+2=j.val) :
    (system d hd).cross i j := by
  rintro ⟨c,a,eq⟩
  have h := partner_value hd c i a
  change inInterval d c.val i.val at a
  unfold inInterval at a
  have q : (threePartner d c i).val = j.val := congrArg Fin.val eq
  by_cases hc : c.val=1
  · rw [hc] at a
    simp only [ite_eq_left hc] at h
    split at h <;> omega
  · simp only [ite_eq_right hc] at h
    omega

private theorem pool_common {A : Type*} [Fintype A] [DecidableEq A] (p q : A → Prop)
    (a b : Finset A) (hp : ∀ x, x ∉ a → p x) (hq : ∀ x, x ∉ b → q x)
    (size : a.card+b.card<Fintype.card A) : ∃ x, p x ∧ q x := by
  classical
  have small := Finset.card_union_le a b
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := a ∪ b) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  exact ⟨x,hp _ (fun h => hx (Finset.mem_union_left _ h)),hq _ (fun h => hx (Finset.mem_union_right _ h))⟩

theorem common {d : ℕ} (hd : 12 ≤ d) (b : Bool) (i j : Fin d) :
    ∃ l, (system d hd).graph.Adj (original b i) (original (!b) l) ∧
      (system d hd).graph.Adj (original b j) (original (!b) l) := by
  classical
  let S := system d hd
  let mate (i : Fin d) (c : Fin 3) := if b = false then S.partner c i else
    if a : S.active c i then Classical.choose ((S.permutes c).surjOn a) else i
  let B (i : Fin d) := Finset.univ.image (mate i)
  have card (x : Fin d) : (B x).card ≤ 3 := by
    simpa [B] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := mate x))
  have good (x l : Fin d) (notin : l ∉ B x) : S.graph.Adj (original b x) (original (!b) l) := by
    cases hb : b with
    | false =>
      rintro ⟨c,_,eq⟩
      exact notin (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,by simpa [mate,hb] using eq⟩)
    | true =>
      rintro ⟨c,hc,eq⟩
      have a : S.active c x := eq ▸ (S.permutes c).mapsTo hc
      have h := Classical.choose_spec ((S.permutes c).surjOn a)
      have e := (S.permutes c).injOn h.1 hc (h.2.trans eq.symm)
      exact notin (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,by simpa [mate,hb,a] using e⟩)
  exact pool_common _ _ (B i) (B j) (good i) (good j) (by have := card i; have := card j; simp; omega)

private theorem active_card {d : ℕ} (c : Fin 3) :
    (Finset.univ.filter (threeActive d c)).card = d/2 := by
  classical
  let start := intervalStart d c.val
  let shift (v : Fin (d/2)) : Fin d := ⟨start+v.val,by have := room (d := d) c; have := v.isLt; dsimp [start]; omega⟩
  have inj : Function.Injective shift := fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have eq : Finset.univ.filter (threeActive d c) = Finset.univ.image shift := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    change (start ≤ i.val ∧ i.val<start+d/2) ↔ ∃ v, shift v=i
    constructor
    · intro a
      exact ⟨⟨i.val-start,by omega⟩,Fin.ext (by dsimp [shift]; omega)⟩
    · rintro ⟨v,rfl⟩
      have := v.isLt
      dsimp [shift]
      omega
  simp [eq,Finset.card_image_of_injective _ inj]

theorem meeting {d : ℕ} (even : Even d) (hd : 12 ≤ d) (c : Fin 3) :
    ∃ i j, (system d hd).cross i j ∧ threeActive d c i ∧ threeActive d c j ∧
      threeActive d 1 i ∧ threeActive d 1 j := by
  let start := if c.val=2 then d/2 else intervalStart d 1
  have n : start+2<d := by dsimp [start,intervalStart]; split <;> omega
  let i : Fin d := ⟨start,by omega⟩
  let j : Fin d := ⟨start+2,n⟩
  obtain ⟨s,hs⟩ := even
  refine ⟨i,j,forward hd i j rfl,?_⟩
  fin_cases c <;> simp [threeActive,inInterval,intervalStart,i,j,start] <;> omega

noncomputable def geometry {d : ℕ} (even : Even d) (hd : 12 ≤ d) : Geometry (system d hd) := by
  let S := system d hd
  let hits := meeting even hd 1
  let i := Classical.choose hits
  let j := Classical.choose (Classical.choose_spec hits)
  have base := Classical.choose_spec (Classical.choose_spec hits)
  have adj : S.cross i j := base.1
  have ai : S.active 1 i := base.2.2.2.1
  have aj : S.active 1 j := base.2.2.2.2
  have overlap (c : Fin 3) : S.overlap c 1 := by
    obtain ⟨l,r,e,cl,cr,ol,orr⟩ := meeting even hd c
    exact ⟨rfl,l,r,e,cl,cr,ol,orr,fun _ => ⟨1,rfl,ol,orr⟩⟩
  have symm {c e : Fin 3} (a : S.overlap c e) : S.overlap e c := by
    obtain ⟨same,i,j,cross,ci,cj,ei,ej,all⟩ := a
    exact ⟨same.symm,i,j,cross,ei,ej,ci,cj,all⟩
  refine {
    leftBase := i,rightBase := j,baseEdge := adj,baseCenter := fun _ => 1,
    baseGroup := fun _ => Subsingleton.elim _ _,baseLeft := fun _ => ai,baseRight := fun _ => aj
    cover := ?_, centerActive := ?_,leftCommon := common hd false,rightCommon := ?_
    compareCenters := fun c e _ => (Relation.ReflTransGen.single (overlap c)).trans
      (Relation.ReflTransGen.single (symm (overlap e))) }
  · intro x k
    obtain ⟨s,hs⟩ := even
    by_cases low : x.val<d/2
    · exact ⟨0,Subsingleton.elim _ _,by dsimp [S,system,threeActive,inInterval,intervalStart]; omega⟩
    · refine ⟨2,Subsingleton.elim _ _,?_⟩
      have v := x.isLt
      dsimp [S,system,threeActive,inInterval,intervalStart]
      omega
  · intro c
    obtain ⟨x,y,_,hx,_⟩ := meeting even hd c
    exact ⟨x,hx⟩
  · intro i j
    obtain ⟨l,a,b⟩ := common hd true i j
    exact ⟨l,a.symm,b.symm⟩

private theorem unique_transport {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}
    (e : G ≃g F) {k : ℕ} (u : IsUniquelyKColorable G k) : IsUniquelyKColorable F k := by
  obtain ⟨⟨⟨a⟩,low⟩,un⟩ := u
  refine ⟨⟨⟨a.comp e.symm.toHom⟩,fun r hr ⟨c⟩ => low r hr ⟨c.comp e.toHom⟩⟩,?_⟩
  intro a b
  obtain ⟨p,h⟩ := un (a.comp e.toHom) (b.comp e.toHom)
  exact ⟨p,fun w => by simpa using h (e.symm w)⟩

theorem family (d : ℕ) (even : Even d) (hd : 12 ≤ d) :
    let G := threeCenterGraph d
    G.Connected ∧ IsRegular G d ∧ IsUniquelyKColorable G 3 ∧ IsClassTwo G ∧
      MinRestrictedTotalPaletteEq G 3 (d+3) := by
  classical
  let S := system d hd
  let T := geometry even hd
  let G := threeCenterGraph d
  let e : G ≃g S.graph := SimpleGraph.Iso.comap (threeCoordinates d).symm S.graph
  have half : 2*(d/2)=d := by obtain ⟨s,h⟩ := even; omega
  have regular : IsRegular S.graph d := by
    rintro (⟨b,i⟩ | c)
    · simpa using Centers.original_degree S b i
    · rw [Centers.center_degree]
      have h1 (inst : DecidablePred (S.active c)) :
          (@Finset.filter _ (S.active c) inst Finset.univ).card =
          (Finset.univ.filter (threeActive d c)).card := by
        congr 1; ext x; simp [S, system]
      have h2 (inst : DecidablePred (fun j : Fin 3 => S.group j ≠ S.group c)) :
          (@Finset.filter _ (fun j : Fin 3 => S.group j ≠ S.group c) inst Finset.univ).card = 0 := by
        rw [Finset.card_eq_zero]; ext j; simp [S, system]
      rw [h1, h2, active_card, add_zero, half]
  have regG : IsRegular G d := fun v => (e.degree_eq v).symm.trans (regular (e v))
  have : Nonempty (Fin (2*d+3)) := ⟨⟨0,by omega⟩⟩
  have mx : maxDegree G=d := SimpleGraph.IsRegularOfDegree.maxDegree_eq G regG
  let N := d+1
  have order : Fintype.card (CenterVertices (Fin d) (Fin 3))=2*N+1 := by
    simp [CenterVertices,N,Fintype.card_prod,Fintype.card_sum]; omega
  have edges := Centers.degree_sum S d (by simp)
  simp_rw [regular] at edges
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at edges
  have excess : d*N < Fintype.card S.graph.edgeSet := by dsimp [N]; nlinarith
  have cardG := Fintype.card_congr e.mapEdgeSet
  have cls := Centers.overfull_class_two G mx (N := N)
    (by simp [N]; omega) (by omega)
  have cardK : Fintype.card Unit+2=3 := by decide
  have unique := Centers.unique S T cardK
  have uG := unique_transport e.symm unique
  have low : ¬HasRestrictedTotalColoring S.graph (d+2) 3 := by
    apply obstruct_optimal unique.1
    intro f ι Φ
    have third (name : (Bool ⊕ Unit) ↪ Fin (d+2)) :
        CapacityBound (⊤ : S.graph.Subgraph) (name ∘ S.kind) (name (.inr ())) d := by
      simpa using Centers.center_capacity S name () (fun _ => rfl)
    have cap := Centers.edit_capacity S T cardK () order third f ι Φ
    simp only [Fintype.card_fin] at cap
    have minus : d+2-3+1=d := by omega
    dsimp [N] at cap
    nlinarith [congrArg (fun x => x*(d+1)) minus]
  have lowG : ¬HasRestrictedTotalColoring G (d+2) 3 := by
    rintro ⟨Φ,few⟩
    let Ψ := EditDistance.restrictTotal e.symm.toHom e.symm.injective Φ
    apply low
    refine ⟨Ψ,(Finset.card_le_card ?_).trans few⟩
    intro c hc
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem Φ.vColor (Finset.mem_univ (e.symm v))
  obtain ⟨f⟩ := uG.1.1
  exact ⟨e.connected_iff.mpr (Centers.connected S T),regG,uG,cls,restricted_three_minimum G d mx f lowG⟩

end Three

theorem theorem3c : Theorem3c_UniqueStmt := ⟨Many.family,Three.family⟩

end SchauzAbsence.UniqueColorable
