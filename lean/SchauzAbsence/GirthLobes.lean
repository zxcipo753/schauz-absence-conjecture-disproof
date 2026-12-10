module

public import SchauzAbsence.DenseFamily
public import SchauzAbsence.HighGirthBipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.GirthLobes

open SchauzAbsence.SpecGate
open scoped BigOperators Classical

variable {X : Type*}

/-- Disjoint copies indexed by the edges that are to be broken. -/
def pieces (H : SimpleGraph X) (m : ℕ) : SimpleGraph (Fin m × X) where
  Adj u v := u.1 = v.1 ∧ H.Adj u.2 v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := H.loopless.irrefl _ h.2

def copyVertex {m : ℕ} (j : Fin m) (v : X) : Fin m × X := (j,v)

def cuts (m : ℕ) (a b : X) [DecidableEq X] : Finset (Sym2 (Fin m × X)) :=
  Finset.univ.image (fun j => s((j,a),(j,b)))

def lobe (H : SimpleGraph X) (m : ℕ) (a b : X) [DecidableEq X] :
    SimpleGraph (Option (Fin m × X)) := apexGraph (pieces H m) (cuts m a b)

theorem cut_count [DecidableEq X] (m : ℕ) (a b : X) : (cuts m a b).card = m := by
  have inj : Function.Injective (fun j : Fin m => s((j,a),(j,b))) := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h | h <;> exact congrArg Prod.fst h.1
  simp [cuts, Finset.card_image_of_injective _ inj]

theorem piece_regular [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] {d : ℕ}
    (reg : IsRegular H d) (m : ℕ) : IsRegular (pieces H m) d := by
  classical
  rintro ⟨j,x⟩
  have eq : (pieces H m).neighborFinset (j,x) = (H.neighborFinset x).image (copyVertex j) := by
    ext ⟨i,y⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp [pieces, copyVertex, eq_comm, and_comm]
  have inj : Function.Injective (copyVertex (X := X) j) := fun _ _ h => congrArg Prod.snd h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_image_of_injective _ inj]
  exact reg x

def piece_coloring {H : SimpleGraph X} {k : ℕ} (C : H.Coloring (Fin k)) (m : ℕ) :
    (pieces H m).Coloring (Fin k) := SimpleGraph.Coloring.mk (fun v => C v.2) (fun h => C.valid h.2)

def copyEdge {m : ℕ} (j : Fin m) := Sym2.map (copyVertex (X := X) j)

theorem copy_mem {m : ℕ} {j : Fin m} {e : Sym2 X} {v : Fin m × X} :
    v ∈ copyEdge j e ↔ v.1 = j ∧ v.2 ∈ e := by
  rw [copyEdge, Sym2.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨rfl,hx⟩
  · rintro ⟨hj,hx⟩
    exact ⟨v.2,hx,Prod.ext hj.symm rfl⟩

noncomputable def piece_factors [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d : ℕ}
    (P : OneFactorization H d) (m : ℕ) : OneFactorization (pieces H m) d := by
  classical
  let F (i : Fin d) := Finset.univ.biUnion (fun j : Fin m => (P.factor i).image (copyEdge j))
  have mem (i : Fin d) (e : Sym2 (Fin m × X)) :
      e ∈ F i ↔ ∃ j : Fin m, ∃ f ∈ P.factor i, copyEdge j f = e := by simp [F]
  have old (i : Fin d) (e : Sym2 X) (he : e ∈ P.factor i) (j : Fin m) :
      copyEdge j e ∈ (pieces H m).edgeSet := by
    have h := mem_games.mp ((P.matching i).1 he)
    induction e using Sym2.ind with
    | _ x y => exact (pieces H m).mem_edgeSet.mpr ⟨rfl,H.mem_edgeSet.mp h⟩
  refine { factor := F, matching := ?_, covers := ?_, partition := ?_ }
  · intro i
    refine ⟨?_,by simp,?_⟩
    · intro e he
      obtain ⟨j,f,hf,rfl⟩ := (mem i e).mp he
      exact mem_games.mpr (old i f hf j)
    · intro e he f hf ne touch
      obtain ⟨j,x,hx,rfl⟩ := (mem i e).mp he
      obtain ⟨k,y,hy,rfl⟩ := (mem i f).mp hf
      obtain ⟨v,hv,hv'⟩ := touch
      obtain ⟨hj,hvx⟩ := copy_mem.mp hv
      obtain ⟨hk,hvy⟩ := copy_mem.mp hv'
      have eq : j = k := hj.symm.trans hk
      cases eq
      exact (P.matching i).2.2 x hx y hy (fun h => ne (congrArg (copyEdge j) h)) ⟨v.2,hvx,hvy⟩
  · rintro i ⟨j,v⟩
    obtain ⟨e,he,hv⟩ := P.covers i v
    exact ⟨copyEdge j e, (mem _ _).mpr ⟨j,e,he,rfl⟩, copy_mem.mpr ⟨rfl,hv⟩⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨j,x⟩ := u
      obtain ⟨k,y⟩ := v
      obtain ⟨rfl,hxy⟩ := (pieces H m).mem_edgeSet.mp (mem_games.mp he)
      obtain ⟨i,hi,unique⟩ := P.partition s(x,y) (mem_games.mpr (H.mem_edgeSet.mpr hxy))
      refine ⟨i,(mem _ _).mpr ⟨j,s(x,y),hi,rfl⟩,?_⟩
      intro l hl
      obtain ⟨q,f,hf,eq⟩ := (mem _ _).mp hl
      apply unique
      have vals := congrArg (Sym2.map Prod.snd) eq
      have back : (Sym2.map Prod.snd) (copyEdge q f) = f := by
        induction f using Sym2.ind with | _ a b => rfl
      have hfs : f = s(x, y) := back.symm.trans vals
      exact hfs ▸ hf

private theorem cut_subset [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d : ℕ}
    (P : OneFactorization H d) (i : Fin d) {a b : X} (he : s(a,b) ∈ P.factor i) (m : ℕ) :
    cuts m a b ⊆ (piece_factors P m).factor i := by
  intro e h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨s(a,b),he,rfl⟩⟩

theorem lobe_orientation [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d m : ℕ}
    (reg : IsRegular H d) (bip : H.IsBipartite) (P : OneFactorization H d)
    (i : Fin d) {a b : X} (he : s(a,b) ∈ P.factor i) (hm : 1 ≤ 2*m) (room : 2*m ≤ d) :
    ∃ D : LineDigraph (lobe H m a b), IsKernelPerfect D ∧ OutDegLe D d ∧
      ∀ e : (lobe H m a b).edgeSet, none ∈ e.val → (outNeighbors D e).card ≤ 2*m-1 := by
  obtain ⟨C⟩ := bip
  exact KernelOnline.lemma3_2 (pieces H m) d m i (piece_factors P m) (cuts m a b)
    (piece_regular H reg m) ⟨piece_coloring C m⟩ (cut_subset P i he m) (cut_count m a b) hm room

/-- Every old edge either survives or can be traversed by its two spokes. -/
theorem reachable_after_split [DecidableEq X] {G : SimpleGraph X} (R : Finset (Sym2 X))
    {x y : X} (h : G.Reachable x y) : (apexGraph G R).Reachable (some x) (some y) := by
  classical
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v y h w ih =>
    by_cases cut : s(u,v) ∈ R
    · have a : (apexGraph G R).Adj (some u) none := ⟨_,cut,Sym2.mem_mk_left _ _⟩
      have b : (apexGraph G R).Adj none (some v) := ⟨_,cut,Sym2.mem_mk_right _ _⟩
      exact a.reachable.trans (b.reachable.trans ih)
    · have a : (apexGraph G R).Adj (some u) (some v) := ⟨h,cut⟩
      exact a.reachable.trans ih

theorem lobe_connected [DecidableEq X] {H : SimpleGraph X} (connected : H.Connected)
    (m : ℕ) (a b : X) : (lobe H m a b).Connected := by
  refine DenseFamily.connected_of_reach (G := lobe H m a b) none ?_
  intro v
  cases v with
  | none => exact SimpleGraph.Reachable.refl _
  | some v =>
    obtain ⟨j,x⟩ := v
    let f : H →g pieces H m := ⟨copyVertex j, fun h => ⟨rfl,h⟩⟩
    have ha : (lobe H m a b).Adj none (some (j,a)) :=
      ⟨s((j,a),(j,b)), Finset.mem_image_of_mem _ (Finset.mem_univ j), Sym2.mem_mk_left _ _⟩
    exact ha.reachable.trans (reachable_after_split (cuts m a b) ((connected a x).map f))

theorem degree_old [Fintype X] [DecidableEq X] {H : SimpleGraph X} (R : Finset (Sym2 X))
    (matching : IsMatchingIn H ∅ R) (x : X) : (apexGraph H R).degree (some x) = H.degree x := by
  classical
  let f (y : X) := if s(x,y) ∈ R then none else some y
  have eq : (apexGraph H R).neighborFinset (some x) = (H.neighborFinset x).image f := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | none =>
      constructor
      · rintro ⟨e,he,hx⟩
        obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
        have hxy := H.mem_edgeSet.mp (mem_games.mp (matching.1 he))
        exact Finset.mem_image.mpr ⟨y,(H.mem_neighborFinset _ _).mpr hxy,by simp [f,he]⟩
      · rintro hv
        obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hv
        by_cases h : s(x,y) ∈ R
        · exact ⟨_,h,Sym2.mem_mk_left _ _⟩
        · simp [f,h] at hy
    | some y =>
      change (H.Adj x y ∧ s(x,y) ∉ R) ↔ _
      constructor
      · rintro ⟨ha,hk⟩
        exact Finset.mem_image.mpr ⟨y,(H.mem_neighborFinset _ _).mpr ha,by simp [f,hk]⟩
      · intro hv
        obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hv
        by_cases h : s(x,u) ∈ R
        · simp [f,h] at eq
        · have same : u = y := by simpa [f,h] using eq
          subst u
          exact ⟨(H.mem_neighborFinset _ _).mp hu,h⟩
  have inj : Function.Injective f := by
    intro a b eq
    by_cases ha : s(x,a) ∈ R <;> by_cases hb : s(x,b) ∈ R
    · have same : s(x,a) = s(x,b) := by
        by_contra hn
        exact matching.2.2 _ ha _ hb hn ⟨x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
      rcases Sym2.eq_iff.mp same with h | h <;> grind
    · simp [f,ha,hb] at eq
    · simp [f,ha,hb] at eq
    · simpa [f,ha,hb] using eq
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_image_of_injective _ inj,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_apex [Fintype X] [DecidableEq X] {H : SimpleGraph X} (R : Finset (Sym2 X))
    (matching : IsMatchingIn H ∅ R) : (apexGraph H R).degree none = 2*R.card := by
  classical
  let U := R.biUnion Sym2.toFinset
  have eq : (apexGraph H R).neighborFinset none = U.image some := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | none => simp
    | some v => simp [U,apexGraph,IsPort]
  have dis : (R : Set (Sym2 X)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf ne
    exact Finset.disjoint_left.mpr (fun v hv hv' => matching.2.2 _ he _ hf ne
      ⟨v,Sym2.mem_toFinset.mp hv,Sym2.mem_toFinset.mp hv'⟩)
  have two (e : Sym2 X) (he : e ∈ R) : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet (mem_games.mp (matching.1 he)))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_image_of_injective _ (Option.some_injective X)]
  calc U.card = ∑ e ∈ R, e.toFinset.card := Finset.card_biUnion dis
       _ = ∑ _e ∈ R, 2 := Finset.sum_congr rfl two
       _ = _ := by simp [Nat.mul_comm]

/-- The center path has one edge between consecutive indices. The remaining
ports of each center receive separate lobes. -/
def pathDegree (h i : ℕ) : ℕ := (if 0 < i then 1 else 0) + (if i+1 < h then 1 else 0)

abbrev Leaves (d h : ℕ) := Σ i : Fin h, Fin (d - pathDegree h i.val)

def centerTree (d h : ℕ) : SimpleGraph (Fin h ⊕ Leaves d h) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl i, .inl j => i.val+1 = j.val
    | .inl i, .inr leaf => i = leaf.1
    | _, _ => False

def treeOfLobes {V : Type*} (L : SimpleGraph V) (z : V) (d h : ℕ) :
    SimpleGraph (Fin h ⊕ (Leaves d h × V)) where
  Adj
    | .inl i, .inl j => (SimpleGraph.pathGraph h).Adj i j
    | .inl i, .inr (B,x) | .inr (B,x), .inl i => i = B.1 ∧ x = z
    | .inr (B,x), .inr (C,y) => B = C ∧ L.Adj x y
  symm.symm u v e := by
    rcases u with i | ⟨B,x⟩ <;> rcases v with j | ⟨C,y⟩
    · exact e.symm
    · exact e
    · exact e
    · exact ⟨e.1.symm,e.2.symm⟩
  loopless.irrefl u := by
    rcases u with i | ⟨B,x⟩
    · exact (SimpleGraph.pathGraph h).loopless.irrefl i
    · exact fun e => L.loopless.irrefl x e.2

theorem number_lobes {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h) :
    Fintype.card (Leaves d h) = (d-2)*h+2 := by
  classical
  let a : Fin h := ⟨0,by omega⟩
  let b : Fin h := ⟨h-1,by omega⟩
  have f (i : Fin h) : d-pathDegree h i.val =
      (d-2) + (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    have first : i = a ↔ i.val = 0 := Fin.ext_iff
    have last : i = b ↔ i.val = h-1 := Fin.ext_iff
    have hi := i.isLt
    simp only [pathDegree, first, last]
    split_ifs <;> omega
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, f, Finset.sum_add_distrib]
  simp [Nat.mul_comm]

section Girth

variable [DecidableEq X] {H : SimpleGraph X} {m : ℕ} {a b : X}

def row (j : Fin m) (x : X) : Option (Fin m × X) := some (j,x)

theorem cut_iff (j : Fin m) (x y : X) :
    s((j,x),(j,y)) ∈ cuts m a b ↔ s(x,y) = s(a,b) := by
  constructor
  · intro h
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp h
    exact (congrArg (Sym2.map Prod.snd) eq).symm
  · intro h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg (copyEdge j) h.symm⟩

theorem row_port (j : Fin m) (x : X) :
    (lobe H m a b).Adj none (row j x) ↔ x = a ∨ x = b := by
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    exact (Sym2.mem_iff.mp hx).imp (congrArg Prod.snd) (congrArg Prod.snd)
  · intro h
    refine ⟨_,Finset.mem_image_of_mem (fun k : Fin m => s((k,a),(k,b))) (Finset.mem_univ j),?_⟩
    rcases h with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _

abbrev residual (H : SimpleGraph X) (a b : X) := H.deleteEdges {s(a,b)}

private theorem port_walk {u v : Option (Fin m × X)} (w : (lobe H m a b).Walk u v)
    (avoid : none ∉ w.support) (j : Fin m) (x : X) (start : u = row j x) :
    ∃ (y : X) (p : (residual H a b).Walk x y), v = row j y ∧ p.length = w.length ∧
      w.support = p.support.map (row j) ∧ w.edges = p.edges.map (Sym2.map (row j)) := by
  induction w generalizing x j with
  | nil => exact ⟨x,.nil,start,rfl,by simp [start],rfl⟩
  | @cons u v z h w ih =>
    subst u
    have habs : none ∉ w.support := fun ht => avoid (by simp [ht])
    cases v with
    | none => exact False.elim (habs w.start_mem_support)
    | some xy =>
      obtain ⟨i,y⟩ := xy
      have step : (j = i ∧ H.Adj x y) ∧ s((j,x),(i,y)) ∉ cuts m a b := h
      obtain ⟨⟨rfl,adj⟩,keep⟩ := step
      have ed : (residual H a b).Adj x y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨adj, fun eq => keep ((cut_iff _ _ _).mpr eq)⟩
      obtain ⟨endpt,p,finish,len,supp,edges⟩ := ih habs j y rfl
      exact ⟨endpt,p.cons ed,finish,by simp [len],
        by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, supp],
        by rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons, edges]; rfl⟩

private theorem girth_at_apex (edge : H.Adj a b) {g : ℕ} (girth : GirthGe H g)
    (c : (lobe H m a b).Walk none none) (cycle : c.IsCycle) : g ≤ c.length := by
  classical
  cases c with
  | nil => exact False.elim (cycle.ne_nil rfl)
  | @cons _ u _ hu p =>
    have pn := SimpleGraph.Walk.not_nil_of_isCycle_cons cycle
    have ha := p.adj_penultimate pn
    obtain ⟨path,absent⟩ := (SimpleGraph.Walk.cons_isCycle_iff _ _).mp cycle
    have avoid : none ∉ p.dropLast.support := by
      have hh := path.support_nodup
      rw [← p.support_dropLast_concat pn] at hh
      intro hmem
      exact (List.nodup_append.mp hh).2.2 none hmem none (List.mem_singleton_self _) rfl
    have distinct : u ≠ p.penultimate := by
      intro eq
      apply absent
      have hlast : s(p.penultimate,none) ∈ p.edges := by
        have hc := SimpleGraph.Walk.concat_dropLast ha
        rw [← hc, SimpleGraph.Walk.edges_concat]
        simp
      simpa [eq, Sym2.eq_swap (a := none) (b := p.penultimate)] using hlast
    cases u with
    | none => exact False.elim ((lobe H m a b).loopless.irrefl none hu)
    | some v =>
      obtain ⟨j,x⟩ := v
      obtain ⟨y,q,finish,len,supp,_⟩ := port_walk p.dropLast avoid j x rfl
      have hx := (row_port (H := H) j x).mp hu
      have hy := (row_port (H := H) j y).mp (finish ▸ ha.symm)
      have ne : x ≠ y := fun eq => distinct (by simpa [row,eq] using finish.symm)
      have ends : s(x,y) = s(a,b) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · contradiction
        · rfl
        · exact Sym2.eq_swap
        · contradiction
      have adj : H.Adj y x := (H.mem_edgeSet.mp (ends.symm ▸ H.mem_edgeSet.mpr edge)).symm
      let base := q.mapLe (H.deleteEdges_le {s(a,b)})
      have qp : q.IsPath := by
        apply (SimpleGraph.Walk.isPath_def _).mpr
        have hh := path.dropLast.support_nodup
        rw [supp] at hh
        exact hh.of_map _
      have missing : s(y,x) ∉ base.edges := by
        intro member
        have hq : s(y,x) ∈ q.edges := by simpa [base] using member
        have hr := q.edges_subset_edgeSet hq
        rw [SimpleGraph.edgeSet_deleteEdges] at hr
        exact hr.2 (by simpa [Sym2.eq_swap (a := y) (b := x)] using ends)
      have cy : (base.cons adj).IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr ⟨qp.mapLe _,missing⟩
      have bound := girth _ _ cy
      have lp : p.dropLast.length + 1 = p.length := by
        have eq := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.concat_dropLast ha)
        rwa [SimpleGraph.Walk.length_concat] at eq
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe, base] at bound ⊢
      omega

theorem lobe_girth (edge : H.Adj a b) {g : ℕ} (girth : GirthGe H g) :
    GirthGe (lobe H m a b) g := by
  intro v w cycle
  by_cases hz : none ∈ w.support
  · simpa using girth_at_apex edge girth (w.rotate none hz) (cycle.rotate hz)
  · cases v with
    | none => exact False.elim (hz w.start_mem_support)
    | some xy =>
      obtain ⟨j,x⟩ := xy
      obtain ⟨y,q,eq,len,supp,edges⟩ := port_walk w hz j x rfl
      have xy : x = y := congrArg Prod.snd (Option.some.inj eq)
      subst y
      have trail := cycle.isTrail.edges_nodup
      rw [edges] at trail
      have tail := cycle.support_nodup
      rw [supp, ← List.map_tail] at tail
      have cy : q.IsCycle := (SimpleGraph.Walk.isCycle_def _).mpr
        ⟨⟨trail.of_map _⟩, fun eq => by
          have := cycle.three_le_length
          rw [eq] at len
          simp at len
          omega, tail.of_map _⟩
      have h := girth _ _ (cy.mapLe (H.deleteEdges_le {s(a,b)}))
      simpa [len] using h

end Girth

theorem matching_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T S : Finset (Sym2 V)} (small : T ⊆ S) (h : IsMatchingIn G ∅ S) : IsMatchingIn G ∅ T :=
  ⟨small.trans h.1, fun e he => h.2.1 e (small he),
    fun e he f hf => h.2.2 e (small he) f (small hf)⟩

theorem factor_order [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d : ℕ}
    (P : OneFactorization H d) (i : Fin d) : Fintype.card X = 2*(P.factor i).card := by
  classical
  have cover : (P.factor i).biUnion Sym2.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨e,he,hx⟩ := P.covers i x
    exact Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩
  have dis : ((P.factor i : Finset (Sym2 X)) : Set (Sym2 X)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf ne
    exact Finset.disjoint_left.mpr (fun x hx hy => (P.matching i).2.2 e he f hf ne
      ⟨x,Sym2.mem_toFinset.mp hx,Sym2.mem_toFinset.mp hy⟩)
  have two (e : Sym2 X) (he : e ∈ P.factor i) : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet (mem_games.mp ((P.matching i).1 he)))
  calc
    Fintype.card X = ((P.factor i).biUnion Sym2.toFinset).card := by rw [cover, Finset.card_univ]
    _ = ∑ e ∈ P.factor i, e.toFinset.card := Finset.card_biUnion dis
    _ = ∑ _e ∈ P.factor i, 2 := Finset.sum_congr rfl two
    _ = _ := by simp [Nat.mul_comm]

/-- Overfull graphs cannot have two vertex colors. One shore would have to
meet every edge using at most N vertices of degree at most d. -/
theorem overfull_not_bipartite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d N : ℕ) (order : Fintype.card V = 2*N+1) (deg : ∀ v, G.degree v ≤ d)
    (edges : d*N < G.edgeFinset.card) : ¬G.IsBipartite := by
  rintro ⟨C⟩
  let A := Finset.univ.filter (fun v => C v = 0)
  let B := Aᶜ
  have part : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    constructor
    · exact Finset.disjoint_coe.mpr disjoint_compl_right
    · intro u v h
      have distinct := C.valid h
      have two : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) := by decide
      simpa [A,B,and_comm] using two _ _ distinct
  have bound (T : Finset V) : (∑ v ∈ T, G.degree v) ≤ T.card*d := by
    calc
      _ ≤ ∑ _v ∈ T, d := Finset.sum_le_sum (fun v _ => deg v)
      _ = _ := by simp
  have l := bound A
  have r := bound B
  rw [SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges part] at l
  rw [SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' part] at r
  have size : B.card = (2*N+1) - A.card := by simp [B, Finset.card_compl, order]
  by_cases a : A.card ≤ N
  · exact edges.not_ge (l.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right d a))
  · have b : B.card ≤ N := by omega
    exact edges.not_ge (r.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right d b))

def vertexNames {H : SimpleGraph X} (C : H.Coloring (Fin 2)) (m : ℕ) :
    Option (Fin m × X) → Fin 3
  | none => 2
  | some v => (C v.2).castSucc

def lobe_coloring [DecidableEq X] {H : SimpleGraph X} (C : H.Coloring (Fin 2)) (m : ℕ) (a b : X) :
    (lobe H m a b).Coloring (Fin 3) := SimpleGraph.Coloring.mk (vertexNames C m) (by
  intro u v h
  cases u <;> cases v
  · exact False.elim h
  · intro eq
    have := congrArg Fin.val eq
    simp [vertexNames] at this
    omega
  · intro eq
    have := congrArg Fin.val eq
    simp [vertexNames] at this
    omega
  · exact fun eq => C.valid h.1.2 (Fin.castSucc_injective 2 eq))

theorem lobe_shores [DecidableEq X] {H : SimpleGraph X} (C : H.Coloring (Fin 2))
    {m : ℕ} {a b : X} (e : (lobe H m a b).edgeSet) (hn : none ∉ e.val) :
    (∃ x ∈ e.val, (vertexNames C m x).val = 0) ∧ (∃ y ∈ e.val, (vertexNames C m y).val = 1) := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    cases u with
    | none => exact False.elim (hn (Sym2.mem_mk_left _ _))
    | some u =>
      cases v with
      | none => exact False.elim (hn (Sym2.mem_mk_right _ _))
      | some v =>
        have hh : (lobe H m a b).Adj (some u) (some v) := he
        have neq := C.valid hh.1.2
        have two : ∀ i j : Fin 2, i ≠ j → (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by decide
        rcases two _ _ neq with ⟨l,r⟩ | ⟨l,r⟩
        · exact ⟨⟨some u,Sym2.mem_mk_left _ _,l⟩,⟨some v,Sym2.mem_mk_right _ _,r⟩⟩
        · exact ⟨⟨some v,Sym2.mem_mk_right _ _,r⟩,⟨some u,Sym2.mem_mk_left _ _,l⟩⟩

theorem blocks_of_coloring {V : Type*} {G : SimpleGraph V} (C : G.Coloring (Fin 3)) (t : ℕ) :
    IsProperAbsence G (DenseFamily.blockAssignment (fun v => (C v).val) t true) t := by
  refine ⟨fun v => by simp [DenseFamily.blockAssignment], ?_⟩
  intro u v uv
  apply Finset.disjoint_left.mpr
  intro k hu hv
  have neq : (C u).val ≠ (C v).val := fun eq => C.valid uv (Fin.ext eq)
  simp [DenseFamily.blockAssignment,DenseFamily.absentBlock] at hu hv
  rcases lt_or_gt_of_ne neq with h | h
  · have mul := Nat.mul_le_mul_right t (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at mul
    omega
  · have mul := Nat.mul_le_mul_right t (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at mul
    omega

/-- The count and coloring obstructions also apply to an odd-degree lobe
before its apex receives the bridge that restores its missing degree. -/
structure LobeProperties {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (z : V) (d m N : ℕ) : Prop where
  order : Fintype.card V = 2*N+1
  edges : Fintype.card G.edgeSet = d*N + m
  apex_degree : G.degree z = 2*m
  old_degree : ∀ v, v ≠ z → G.degree v = d
  connected : G.Connected
  chromatic : ChromaticNumberEq G 3
  classTwo : IsClassTwo G

theorem lobe_properties [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d m : ℕ}
    (regular : IsRegular H d) (connected : H.Connected) (bip : H.IsBipartite) (P : OneFactorization H d)
    (i : Fin d) {a b : X} (he : s(a,b) ∈ P.factor i) (hm : 0 < m) (room : 2*m ≤ d) :
    LobeProperties (lobe H m a b) none d m (m*(P.factor i).card) := by
  classical
  let L := lobe H m a b
  let N := m*(P.factor i).card
  have matchR := matching_subset (cut_subset P i he m) ((piece_factors P m).matching i)
  have dz : L.degree none = 2*m := (degree_apex _ matchR).trans (congrArg (2*·) (cut_count m a b))
  have old (v : Fin m × X) : L.degree (some v) = d :=
    (degree_old _ matchR v).trans (piece_regular H regular m v)
  have bound (v : Option (Fin m × X)) : L.degree v ≤ d := by cases v <;> simp_all
  have maxD : maxDegree L = d := by
    refine (L.maxDegree_le_of_forall_degree_le d bound).antisymm ?_
    rw [← old (⟨0,hm⟩,a)]
    exact L.degree_le_maxDegree _
  have core : Fintype.card (Fin m × X) = 2*N := by
    simp [N,factor_order P i,Nat.mul_left_comm]
  have order : Fintype.card (Option (Fin m × X)) = 2*N+1 := by simp [core]
  have count : Fintype.card L.edgeSet = d*N+m := by
    have h := L.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_option, dz, SimpleGraph.edgeFinset_card] at h
    simp_rw [old] at h
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, core] at h
    nlinarith
  have surplus : d*N < L.edgeFinset.card := by rw [SimpleGraph.edgeFinset_card,count]; omega
  obtain ⟨C⟩ := bip
  have notTwo := overfull_not_bipartite L d N order bound surplus
  have chrom : ChromaticNumberEq L 3 :=
    ⟨⟨lobe_coloring C m a b⟩,fun r hr h => notTwo (SimpleGraph.Colorable.mono (by omega : r ≤ 2) h)⟩
  obtain ⟨D,hp,ho,_⟩ := lobe_orientation regular ⟨C⟩ P i he (by omega) room
  have deadline := KernelOnline.rounds_completable L D d 0 hp ho
  obtain ⟨φ,proper,_⟩ := KernelOnline.avoiding_of_online deadline (fun _ => ∅) (fun _ => by simp)
  have col : HasEdgeColoring L (d+1) := ⟨φ,proper⟩
  let q := chromaticIndex L
  have upper : q ≤ d+1 := Nat.sInf_le (s := {q | HasEdgeColoring L q}) col
  obtain ⟨ψ,hψ⟩ : HasEdgeColoring L q := Nat.sInf_mem (s := {r | HasEdgeColoring L r}) ⟨d+1,col⟩
  let S : Finset L.edgeSet := Finset.univ
  have total : S.card ≤ q*N := DenseFamily.edge_count_le_palette_mul S ψ hψ order.le
  have low : d < q := by
    by_contra! h
    have := Nat.mul_le_mul_right N h
    change (Finset.univ : Finset L.edgeSet).card ≤ _ at total
    rw [Finset.card_univ,count] at total
    omega
  refine ⟨order,count,dz,?_,lobe_connected connected m a b,chrom,?_⟩
  · intro v hv
    cases v with
    | none => contradiction
    | some v => exact old v
  · change q = maxDegree L + 1
    omega

theorem lobe_indices [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d m t : ℕ}
    (reg : IsRegular H d) (connected : H.Connected) (C : H.Coloring (Fin 2)) (P : OneFactorization H d)
    (i : Fin d) {a b : X} (he : s(a,b) ∈ P.factor i) (gap : t < m) (room : 2*m ≤ d) :
    let L := lobe H m a b
    chiAvoid t L = d+2*t+1 ∧ chiOnline t L = d+2*t+1 ∧
      (2*t < m → ProperAttainment L t (d+2*t+1)) := by
  classical
  let L := lobe H m a b
  let N := m*(P.factor i).card
  let f := lobe_coloring C m a b
  let c (p : Bool) := DenseFamily.blockAssignment (fun v => (f v).val) t p
  have facts := lobe_properties reg connected ⟨C⟩ P i he (by omega) room
  obtain ⟨D,hp,ho,_⟩ := lobe_orientation reg ⟨C⟩ P i he (by omega) room
  have win := KernelOnline.rounds_completable L D d t hp ho
  have cap (T : Finset L.edgeSet) (_ : T ⊆ Finset.univ)
      (h : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) : T.card ≤ N := by
    have k := DenseFamily.matching_size T h
    rw [facts.order] at k
    omega
  have impossible (p : Bool) (hg : t+t*(if p then 1 else 0) < m) :
      ¬HasAvoidingEdgeColoring L (c p) (d+2*t) := by
    intro schedule
    have h := DenseFamily.capacity_blocks (Finset.univ : Finset L.edgeSet) (fun v => (f v).val)
      none rfl (fun e _ h => lobe_shores C e h) N d t p cap schedule
    rw [Finset.card_univ, facts.edges] at h
    dsimp only [N] at h
    omega
  have upper (c' : AbsenceAssignment (Option (Fin m × X))) (hc : HasBound c' t) :
      HasAvoidingEdgeColoring L c' (d+2*t+1) := KernelOnline.avoiding_of_online win c' hc
  have opt : ∀ c', HasBound c' t → HasAvoidingEdgeColoring L c' (chiAvoid t L) :=
    Nat.sInf_mem (s := {q | ∀ c', HasBound c' t → HasAvoidingEdgeColoring L c' q}) ⟨_,upper⟩
  have less : d+2*t < chiAvoid t L := by
    by_contra! small
    exact impossible false (by simpa using gap)
      (KernelOnline.avoiding_mono small (opt (c false) (fun v => by simp [c,DenseFamily.blockAssignment])))
  have cmp := KernelOnline.offline_le_online t L
  have online : chiOnline t L ≤ d+2*t+1 := Nat.sInf_le (s := {q | OnlineCompletable L (fun _ => t) q}) win
  refine ⟨by change chiAvoid t L = _; omega, by change chiOnline t L = _; omega, ?_⟩
  intro larger
  have proper := blocks_of_coloring f t
  exact ⟨c true,proper,fun _ => by simp [c,DenseFamily.blockAssignment],upper _ proper.1,
    fun q hq h => impossible true (by change t + t*1 < m; omega) (KernelOnline.avoiding_mono (by omega) h)⟩

theorem even_girth {d t g : ℕ} (even : Even d) (ht : 1 ≤ t) (large : 2*t+2 ≤ d) (hg : 3 ≤ g) :
    ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
      letI := fin
      letI := dec
      ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧
        GirthGe G g ∧ chiAvoid t G = d+2*t+1 ∧ chiOnline t G = d+2*t+1 ∧
        (4*t+2 ≤ d → ProperAttainment G t (d+2*t+1)) := by
  classical
  obtain ⟨n,H,conn,reg,⟨C⟩,girth,⟨P⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
  let i : Fin d := ⟨0,by omega⟩
  let a := Classical.choice conn.nonempty
  obtain ⟨e,he,ha⟩ := P.covers i a
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ha
  let m := d/2
  have half : 2*m = d := by obtain ⟨k,eq⟩ := even; dsimp [m]; omega
  let L := lobe H m a b
  have prop := lobe_properties reg conn ⟨C⟩ P i he (m := m) (by omega) half.le
  obtain ⟨avoid,online,attain⟩ := lobe_indices reg conn C P i he (t := t) (m := m) (by omega) half.le
  have adj := H.mem_edgeSet.mp (mem_games.mp ((P.matching i).1 he))
  refine ⟨Option (Fin m × Fin n),inferInstance,inferInstance,L,prop.connected,?_,prop.chromatic,
    prop.classTwo,lobe_girth adj girth,avoid,online,fun h => attain (by omega)⟩
  intro v
  cases v with
  | none => exact prop.apex_degree.trans half
  | some v => exact prop.old_degree _ (by simp)

section Bridge

variable {V : Type*} (L : SimpleGraph V) (z : V)

/-- The two-vertex tree of lobes suffices when only the absence indices are
prescribed. Its single bridge raises both deficient apex degrees by one. -/
def joined : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ L.Adj x.2 y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = z ∧ y.2 = z)
  symm.symm _ _ h := h.elim (fun ⟨e,a⟩ => .inl ⟨e.symm,a.symm⟩)
    (fun ⟨e,a,b⟩ => .inr ⟨e.symm,b,a⟩)
  loopless.irrefl _ h := h.elim (fun a => a.2.ne rfl) (fun a => a.1 rfl)

def copyHom (s : Bool) : L →g joined L z :=
  ⟨fun x => (s,x), fun h => .inl ⟨rfl,h⟩⟩

def liftGame (s : Bool) (e : L.edgeSet) := (copyHom L z s).mapEdgeSet e

def bridge : (joined L z).edgeSet :=
  ⟨s((false,z),(true,z)), (joined L z).mem_edgeSet.mpr (.inr ⟨Bool.false_ne_true,rfl,rfl⟩)⟩

private theorem lift_inc (s : Bool) (e : L.edgeSet) (v : Bool × V) :
    v ∈ (liftGame L z s e).val ↔ v.1 = s ∧ v.2 ∈ e.val := by
  change v ∈ Sym2.map (fun x => (s,x)) e.val ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨rfl,hx⟩
  · rintro ⟨eq,hx⟩; exact ⟨v.2,hx,Prod.ext eq.symm rfl⟩

private theorem bridge_inc (v : Bool × V) : v ∈ (bridge L z).val ↔ v.2 = z := by
  obtain ⟨s,v⟩ := v
  cases s <;> simp [bridge,Sym2.mem_iff]

private theorem lift_meet (s t : Bool) (e f : L.edgeSet) :
    Meet (liftGame L z s e).val (liftGame L z t f).val ↔ s = t ∧ Meet e.val f.val := by
  constructor
  · rintro ⟨v,he,hf⟩
    obtain ⟨hs,h₁⟩ := (lift_inc L z s e v).mp he
    obtain ⟨ht,h₂⟩ := (lift_inc L z t f v).mp hf
    exact ⟨hs.symm.trans ht,v.2,h₁,h₂⟩
  · rintro ⟨rfl,v,he,hf⟩
    exact ⟨(s,v),(lift_inc _ _ _ _ _).mpr ⟨rfl,he⟩,(lift_inc _ _ _ _ _).mpr ⟨rfl,hf⟩⟩

private theorem lift_bridge (s : Bool) (e : L.edgeSet) :
    Meet (liftGame L z s e).val (bridge L z).val ↔ z ∈ e.val := by
  constructor
  · rintro ⟨v,he,hb⟩
    exact (bridge_inc L z v).mp hb ▸ ((lift_inc L z s e v).mp he).2
  · intro h
    exact ⟨(s,z),(lift_inc _ _ _ _ _).mpr ⟨rfl,h⟩,(bridge_inc _ _ _).mpr rfl⟩

theorem games_cases (e : (joined L z).edgeSet) :
    e = bridge L z ∨ ∃ (s : Bool) (f : L.edgeSet), e = liftGame L z s f := by
  rcases e with ⟨e,h⟩
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨s,x⟩ := u
    obtain ⟨t,y⟩ := v
    rcases (joined L z).mem_edgeSet.mp h with ⟨rfl,h⟩ | ⟨ne,rfl,rfl⟩
    · exact .inr ⟨s,⟨s(x,y),L.mem_edgeSet.mpr h⟩,rfl⟩
    · left
      apply Subtype.ext
      cases s <;> cases t
      · contradiction
      · rfl
      · exact Sym2.eq_swap
      · contradiction

theorem lift_injective {s t : Bool} {e f : L.edgeSet}
    (h : liftGame L z s e = liftGame L z t f) : s = t ∧ e = f := by
  have he := Sym2.out_fst_mem e.val
  let v := (s,e.val.out.1)
  have hv : v ∈ (liftGame L z s e).val := (lift_inc _ _ _ _ _).mpr ⟨rfl,he⟩
  rw [h] at hv
  refine ⟨((lift_inc _ _ _ _ _).mp hv).1, Subtype.ext ?_⟩
  have project (i : Bool) (a : L.edgeSet) : (liftGame L z i a).val.map Prod.snd = a.val := by
    rcases a with ⟨a,ha⟩
    induction a using Sym2.ind with | _ x y => rfl
  exact (project s e).symm.trans ((congrArg (fun a => a.val.map Prod.snd) h).trans (project t f))

theorem lift_ne_bridge (s : Bool) (e : L.edgeSet) : liftGame L z s e ≠ bridge L z := by
  intro h
  have a := (bridge_inc L z (false,z)).mpr rfl
  have b := (bridge_inc L z (true,z)).mpr rfl
  rw [← h] at a b
  have := ((lift_inc _ _ _ _ _).mp a).1
  have := ((lift_inc _ _ _ _ _).mp b).1
  grind

theorem joined_connected (h : L.Connected) : (joined L z).Connected := by
  refine DenseFamily.connected_of_reach (G := joined L z) (false,z) ?_
  rintro ⟨s,v⟩
  cases s with
  | false => exact (h z v).map (copyHom L z false)
  | true =>
    have bridgeEdge : (joined L z).Adj (false,z) (true,z) := .inr ⟨Bool.false_ne_true,rfl,rfl⟩
    exact bridgeEdge.reachable.trans ((h z v).map (copyHom L z true))

theorem joined_regular [Fintype V] [DecidableEq V] (d : ℕ) (hz : L.degree z + 1 = d)
    (rest : ∀ x ≠ z, L.degree x = d) : IsRegular (joined L z) d := by
  classical
  rintro ⟨s,x⟩
  let A := (L.neighborFinset x).image (fun y => (s,y))
  have sz : A.card = L.degree x :=
    (Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)).trans
      (L.card_neighborFinset_eq_degree x)
  have nx : (!s,z) ∉ A := by cases s <;> simp [A]
  have eq : (joined L z).neighborFinset (s,x) = if x = z then insert (!s,z) A else A := by
    ext ⟨t,y⟩
    rw [SimpleGraph.mem_neighborFinset]
    cases s <;> cases t <;> by_cases hx : x = z <;> simp [joined,A,hx,Ne.symm,eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq]
  by_cases h : x = z
  · subst h; simpa [sz,Finset.card_insert_of_notMem nx] using hz
  · simpa [h,sz] using rest x h

private theorem same_side {u v : Bool × V} (h : (joined L z).Adj u v)
    (keep : s(u,v) ≠ (bridge L z).val) : u.1 = v.1 ∧ L.Adj u.2 v.2 := by
  rcases h with h | ⟨hn,hx,hy⟩
  · exact h
  · obtain ⟨i,x⟩ := u
    obtain ⟨j,y⟩ := v
    dsimp at hx hy hn
    subst x
    subst y
    cases i <;> cases j
    · contradiction
    · exact False.elim (keep rfl)
    · exact False.elim (keep Sym2.eq_swap)
    · contradiction

theorem joined_girth (g : ℕ) (girth : GirthGe L g) : GirthGe (joined L z) g := by
  let G := joined L z
  let e := bridge L z
  let R := G.deleteEdges {e.val}
  have sides {u v : Bool × V} (h : R.Adj u v) : u.1 = v.1 ∧ L.Adj u.2 v.2 :=
    same_side L z (SimpleGraph.deleteEdges_adj.mp h).1 (SimpleGraph.deleteEdges_adj.mp h).2
  have stay {u v} (w : R.Walk u v) : u.1 = v.1 := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (sides h).1.trans ih
  have br : G.IsBridge e.val := by
    intro ⟨w⟩
    exact Bool.false_ne_true (stay w)
  intro v w cycle
  have absent := br.notMem_edges_of_isCycle cycle
  let w' := w.transfer R (fun f hf => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨w.edges_subset_edgeSet hf, fun eq => absent (eq ▸ hf)⟩)
  have c' : w'.IsCycle := cycle.transfer _
  let π : R →g L := ⟨Prod.snd,fun h => (sides h).2⟩
  have reconstruct {x y} (t : R.Walk x y) (s : Bool) (hs : x.1 = s) :
      (t.map π).support.map (fun v => (s,v)) = t.support ∧
      (t.map π).edges.map (Sym2.map (fun v => (s,v))) = t.edges := by
    induction t with
    | nil => simp [π,← hs]
    | @cons x x' y h t ih =>
      obtain ⟨l,k⟩ := ih ((sides h).1.symm.trans hs)
      have a : (s,x.2) = x := Prod.ext hs.symm rfl
      have b : (s,x'.2) = x' := Prod.ext (hs.symm.trans (sides h).1) rfl
      constructor
      · simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.map_cons, l]
        exact congrArg (· :: _) a
      · simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.map_cons, k]
        change s((s, x.2), (s, x'.2)) :: t.edges = s(x, x') :: t.edges
        rw [a, b]
  have recovered := reconstruct w' v.1 rfl
  have tr := c'.isTrail.edges_nodup
  rw [← recovered.2] at tr
  have tl := c'.support_nodup
  rw [← recovered.1, ← List.map_tail] at tl
  have len : (w'.map π).length = w.length := by simp [w']
  have cyc : (w'.map π).IsCycle := (SimpleGraph.Walk.isCycle_def _).mpr
    ⟨⟨tr.of_map _⟩,fun eq => by have := cycle.three_le_length; rw [eq] at len; simp at len; omega,
      tl.of_map _⟩
  simpa [len] using girth _ _ cyc

noncomputable def joinedColor (f : L.Coloring (Fin 3)) : (joined L z).Coloring (Fin 3) := by
  let alt : Fin 3 := if f z = 0 then 1 else 0
  have diff : f z ≠ alt := by by_cases h : f z = 0 <;> simp [alt,h]
  let perm := Equiv.swap (f z) alt
  apply SimpleGraph.Coloring.mk (fun v => if v.1 then perm (f v.2) else f v.2)
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  rcases h with ⟨rfl,adj⟩ | ⟨ne,rfl,rfl⟩
  · cases s <;> simp [f.valid adj]
  · cases s <;> cases t <;> simp_all [perm,Equiv.swap_apply_left,Ne.symm]

theorem restrict_avoiding {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : G →g H) (inj : Function.Injective f) {c : AbsenceAssignment Y} {q : ℕ}
    (h : HasAvoidingEdgeColoring H c q) : HasAvoidingEdgeColoring G (c ∘ f) q := by
  obtain ⟨φ,hφ,avoid⟩ := h
  refine ⟨φ ∘ f.mapEdgeSet, ?_, ?_⟩
  · intro e k ne shared
    apply hφ _ _ (fun eq => ne (SimpleGraph.Hom.mapEdgeSet.injective f inj eq))
    obtain ⟨v,he,hk⟩ := shared
    exact ⟨f v, Sym2.mem_map.mpr ⟨v,he,rfl⟩, Sym2.mem_map.mpr ⟨v,hk,rfl⟩⟩
  · intro e v hv
    exact avoid _ (f v) (Sym2.mem_map.mpr ⟨v,hv,rfl⟩)

end Bridge

noncomputable def edgeCode {V : Type*} (L : SimpleGraph V) (z : V) :
    Option (Bool × L.edgeSet) ≃ (joined L z).edgeSet := by
  let encode : Option (Bool × L.edgeSet) → (joined L z).edgeSet :=
    fun x => match x with
    | none => bridge L z
    | some (s,e) => liftGame L z s e
  apply Equiv.ofBijective encode
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some p => exact False.elim (lift_ne_bridge L z p.1 p.2 h.symm)
    | some p =>
      cases y with
      | none => exact False.elim (lift_ne_bridge L z p.1 p.2 h)
      | some q =>
        obtain ⟨s,f⟩ := p
        obtain ⟨t,k⟩ := q
        obtain ⟨rfl,rfl⟩ := lift_injective L z h
        rfl
  · intro e
    rcases games_cases L z e with rfl | ⟨s,f,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some (s,f),rfl⟩

theorem joined_deadline {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V) (z : V)
    (D : LineDigraph L) (d t : ℕ) (perfect : IsKernelPerfect D) (deg : OutDegLe D d)
    (spare : ∀ e : L.edgeSet, z ∈ e.val → (outNeighbors D e).card+1 ≤ d) :
    OnlineCompletable (joined L z) (fun _ => t) (d+2*t+1) := by
  classical
  let G := joined L z
  let br := bridge L z
  let lift := liftGame L z
  let E := edgeCode L z
  let free (s : Bool) (e : L.edgeSet) := (outNeighbors D e).image (lift s)
  let charge : Option (Bool × L.edgeSet) → Finset G.edgeSet
    | none => ∅
    | some (s,e) => if z ∈ e.val then insert br (free s e) else free s e
  let N (x : G.edgeSet) := charge (E.symm x)
  have calcN (s : Bool) (e : L.edgeSet) :
      N (lift s e) = if z ∈ e.val then insert br (free s e) else free s e := by
    change charge (E.symm (E (some (s,e)))) = _
    rw [E.symm_apply_apply]
  refine KernelOnline.charging_deadline G N d t ?_ ?_
  · intro S
    let offers (s : Bool) := Finset.univ.filter (fun f : L.edgeSet => lift s f ∈ S ∧ (br ∈ S → z ∉ f.val))
    choose K kernel using (fun s => perfect (offers s))
    let localSet := (Finset.univ : Finset Bool).biUnion (fun s => (K s).image (lift s))
    let M := if br ∈ S then insert br localSet else localSet
    have memM (x : G.edgeSet) : x ∈ M ↔ (x = br ∧ br ∈ S) ∨ ∃ s f, f ∈ K s ∧ lift s f = x := by
      by_cases h : br ∈ S
      · simp only [M, localSet, h, ite_true, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, and_true]
      · simp only [M, localSet, h, ite_false, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, and_false, false_or]
    have eligible (s : Bool) (f : L.edgeSet) (h : f ∈ K s) :
        lift s f ∈ S ∧ (br ∈ S → z ∉ f.val) := (Finset.mem_filter.mp ((kernel s).1 h)).2
    have chosen (s : Bool) {f : L.edgeSet} (h : f ∈ K s) : lift s f ∈ M :=
      (memM _).mpr (.inr ⟨s,f,h,rfl⟩)
    refine ⟨M, ?_, ?_, ?_⟩
    · intro x hx
      rcases (memM x).mp hx with ⟨rfl,h⟩ | ⟨s,f,h,rfl⟩
      · exact h
      · exact (eligible s f h).1
    · intro x hx y hy ne touch
      rcases (memM x).mp hx with ⟨rfl,hb⟩ | ⟨s,f,hf,rfl⟩ <;>
        rcases (memM y).mp hy with ⟨rfl,hb'⟩ | ⟨t,k,hk,rfl⟩
      · exact ne rfl
      · obtain ⟨v,h₁,h₂⟩ := touch
        exact (eligible t k hk).2 hb ((lift_bridge L z t k).mp ⟨v,h₂,h₁⟩)
      · exact (eligible s f hf).2 hb' ((lift_bridge L z s f).mp touch)
      · obtain ⟨rfl,meet⟩ := (lift_meet L z s t f k).mp touch
        have diff : f ≠ k := fun eq => ne (congrArg (lift s) eq)
        rcases D.oriented (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨diff,meet⟩) with h | h
        · exact (kernel s).2.1 f hf k hk h
        · exact (kernel s).2.1 k hk f hf h
    · intro x hx hn
      rcases games_cases L z x with rfl | ⟨s,f,rfl⟩
      · exact False.elim (hn ((memM _).mpr (.inl ⟨rfl,hx⟩)))
      · by_cases blocked : br ∈ S ∧ z ∈ f.val
        · exact ⟨br,(memM _).mpr (.inl ⟨rfl,blocked.1⟩),by rw [calcN]; simp [blocked.2]⟩
        · have offered : f ∈ offers s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, fun hb hz => blocked ⟨hb,hz⟩⟩
          obtain ⟨k,hk,arr⟩ := (kernel s).2.2 f offered (fun h => hn (chosen s h))
          have mem : lift s k ∈ free s f := Finset.mem_image_of_mem _ ((KernelOnline.mem_outNeighbors D f k).mpr arr)
          exact ⟨lift s k,chosen s hk,by rw [calcN]; split <;> simp_all⟩
  · intro x
    rcases games_cases L z x with rfl | ⟨s,f,rfl⟩
    · change (charge (E.symm (E none))).card ≤ _
      simp [charge]
    · rw [calcN]
      have bound : (free s f).card ≤ (outNeighbors D f).card := Finset.card_image_le
      by_cases hz : z ∈ f.val
      · rw [ite_eq_left hz]
        exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ bound).trans (spare f hz))
      · rw [ite_eq_right hz]
        exact bound.trans (deg f)

theorem odd_girth {d t g : ℕ} (odd : Odd d) (ht : 1 ≤ t) (large : 2*t+2 ≤ d) (hg : 3 ≤ g) :
    ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
      letI := fin
      letI := dec
      ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧
        GirthGe G g ∧ chiAvoid t G = d+2*t+1 ∧ chiOnline t G = d+2*t+1 ∧
        (4*t+2 ≤ d → ProperAttainment G t (d+2*t+1)) := by
  classical
  obtain ⟨n,H,conn,reg,⟨C⟩,girth,⟨P⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
  let i : Fin d := ⟨0,by omega⟩
  let a := Classical.choice conn.nonempty
  obtain ⟨e,he,ha⟩ := P.covers i a
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ha
  let m := d/2
  have half : 2*m+1=d := by obtain ⟨k,h⟩ := odd; dsimp [m]; omega
  let V := Option (Fin m × Fin n)
  let L := lobe H m a b
  let G := joined L none
  let N := m*(P.factor i).card
  have prop := lobe_properties reg conn ⟨C⟩ P i he (m := m) (by omega) (by omega)
  have regularG : IsRegular G d := joined_regular L none d (by rw [prop.apex_degree]; omega) prop.old_degree
  have maximum : maxDegree G = d := SimpleGraph.IsRegularOfDegree.maxDegree_eq G regularG
  let f := lobe_coloring C m a b
  let F := joinedColor L none f
  let emb := copyHom L none false
  have emb_inj : Function.Injective emb := fun _ _ h => congrArg Prod.snd h
  have chrom : ChromaticNumberEq G 3 := ⟨⟨F⟩,fun r hr ⟨c⟩ => prop.chromatic.2 r hr ⟨c.comp emb⟩⟩
  obtain ⟨D,hp,ho,hs⟩ := lobe_orientation reg ⟨C⟩ P i he (m := m) (by omega) (by omega)
  have deadline (k : ℕ) := joined_deadline L none D d k hp ho (fun e h => by have := hs e h; omega)
  have win := deadline t
  have initial := KernelOnline.avoiding_of_online (deadline 0) (fun _ => ∅) (fun _ => by simp)
  obtain ⟨φ,proper,_⟩ := initial
  have coloring : HasEdgeColoring G (d+1) := ⟨φ,proper⟩
  have upperI : chromaticIndex G ≤ d+1 := Nat.sInf_le (s := {r | HasEdgeColoring G r}) coloring
  obtain ⟨ψ,hψ⟩ : HasEdgeColoring G (chromaticIndex G) :=
    Nat.sInf_mem (s := {r | HasEdgeColoring G r}) ⟨_,coloring⟩
  have restricted : HasEdgeColoring L (chromaticIndex G) := by
    refine ⟨ψ ∘ emb.mapEdgeSet,?_⟩
    intro e f ne touch
    exact hψ _ _ (fun h => ne (SimpleGraph.Hom.mapEdgeSet.injective emb emb_inj h))
      ((lift_meet L none false false e f).mpr ⟨rfl,touch⟩)
  have lowerI : chromaticIndex L ≤ chromaticIndex G := Nat.sInf_le (s := {r | HasEdgeColoring L r}) restricted
  have pos : 0 < m := by omega
  have oldVert : maxDegree L ≥ d := by
    let x : V := some (⟨0,pos⟩,a)
    exact (prop.old_degree x (by simp [x])).symm ▸ L.degree_le_maxDegree x
  have cls : IsClassTwo G := by
    have eqL : chromaticIndex L = maxDegree L+1 := prop.classTwo
    change chromaticIndex G = maxDegree G+1
    omega
  have no (p : Bool) (gap : t + t*(if p then 1 else 0) < m) :
      ¬HasAvoidingEdgeColoring G (DenseFamily.blockAssignment (fun v => (F v).val) t p) (d+2*t) := by
    intro h
    have sub := restrict_avoiding emb emb_inj h
    have cap (T : Finset L.edgeSet) (_ : T ⊆ Finset.univ)
        (h : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) : T.card ≤ N := by
      have k := DenseFamily.matching_size T h
      rw [prop.order] at k
      omega
    have cnt := DenseFamily.capacity_blocks (Finset.univ : Finset L.edgeSet) (fun v => (f v).val)
      none rfl (fun e _ h => lobe_shores C e h) N d t p cap sub
    rw [Finset.card_univ,prop.edges] at cnt
    dsimp only [N] at cnt
    omega
  have allc (c : AbsenceAssignment (Bool × V)) (hc : HasBound c t) :
      HasAvoidingEdgeColoring G c (d+2*t+1) := KernelOnline.avoiding_of_online win c hc
  have opt : ∀ c, HasBound c t → HasAvoidingEdgeColoring G c (chiAvoid t G) :=
    Nat.sInf_mem (s := {q | ∀ c, HasBound c t → HasAvoidingEdgeColoring G c q}) ⟨_,allc⟩
  have low : d+2*t < chiAvoid t G := by
    by_contra! h
    exact no false (by change t + t*0 < m; omega)
      (KernelOnline.avoiding_mono h (opt _ (fun v => by simp [DenseFamily.blockAssignment])))
  have on : chiOnline t G ≤ d+2*t+1 := Nat.sInf_le (s := {q | OnlineCompletable G (fun _ => t) q}) win
  have cmp := KernelOnline.offline_le_online t G
  have adj := H.mem_edgeSet.mp (mem_games.mp ((P.matching i).1 he))
  refine ⟨Bool × V,inferInstance,inferInstance,G,joined_connected L none prop.connected,regularG,chrom,cls,
    joined_girth L none g (lobe_girth adj girth),by omega,by omega,?_⟩
  intro big
  let c := DenseFamily.blockAssignment (fun v => (F v).val) t true
  have good := blocks_of_coloring F t
  exact ⟨c,good,fun _ => by simp [c,DenseFamily.blockAssignment],allc c good.1,
    fun r hr h => no true (by change t + t*1 < m; omega) (KernelOnline.avoiding_mono (by omega) h)⟩

theorem theorem2 : Theorem2_GirthStmt := by
  classical
  intro t d g ht hd hg
  rcases Nat.even_or_odd d with h | h
  · exact even_girth h ht hd hg
  · exact odd_girth h ht hd hg

end SchauzAbsence.GirthLobes
