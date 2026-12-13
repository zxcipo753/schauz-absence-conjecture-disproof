module

public import SchauzAbsence.Assembly
public import SchauzAbsence.BipartiteEdges

@[expose] public section

namespace SchauzAbsence.Join

open SpecGate KernelOnline GirthLobes
open scoped Classical BigOperators

universe u

variable {W V Z : Type u} [Fintype W]
    {S : SimpleGraph W} {G : SimpleGraph V} {d : ℕ} {root : Z → W}
    {X : Z → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : ∀ i, SimpleGraph (X i)} {R : ∀ i, Finset (Sym2 (X i))}
    (J : Joined S G d root X H R)

abbrev part (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i))) (i : Z) :=
  apexGraph (H i) (R i)

theorem intersection (i : Z) (x : Option (X i)) (y : W)
    (eq : J.embed i x = J.core y) : x = none ∧ root i = y := by
  cases x with
  | none => exact ⟨rfl,J.core_inj ((J.glue i).symm.trans eq)⟩
  | some a => exact False.elim (J.fresh i a y eq)

include J in
theorem degree_bound (x : W) : S.degree x ≤ d := by
  by_cases center : ∀ i, x ≠ root i
  · exact (J.centers x center).le
  push Not at center
  obtain ⟨i,rfl⟩ := center
  have := J.degrees i
  omega

include J in
theorem local_degree (i : Z) :
    (part H R i).degree none = 2*(R i).card ∧
      ∀ x, (part H R i).degree (some x) = d := by
  have matching := matching_subset (J.cuts i) ((J.factors i).matching (J.label i))
  exact ⟨degree_apex _ matching,fun x => (degree_old _ matching x).trans (J.regular i x)⟩

include J in
theorem local_count (i : Z) :
    ∃ N, Fintype.card (Option (X i)) = 2*N+1 ∧
      d*N < Fintype.card (part H R i).edgeSet := by
  classical
  let N := ((J.factors i).factor (J.label i)).card
  have order : Fintype.card (X i) = 2*N := factor_order (J.factors i) (J.label i)
  obtain ⟨apex,old⟩ := local_degree J i
  have count := (part H R i).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,apex,SimpleGraph.edgeFinset_card] at count
  simp_rw [old] at count
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,order] at count
  refine ⟨N,by simp [order],?_⟩
  have := J.positive i
  nlinarith

theorem old_degree [Fintype V] [DecidableEq V] (i : Z) (x : X i) : G.degree (J.embed i (some x)) = d := by
  let L := part H R i
  have eq : G.neighborFinset (J.embed i (some x)) =
      (L.neighborFinset (some x)).image (J.embed i) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_image]
    constructor
    · intro h
      rcases J.edges _ _ h with ⟨y,_,_,hy,_⟩ | ⟨j,u,w,a,hu,hw⟩
      · exact False.elim (J.fresh i x y hy.symm)
      · have ij := J.separate j i u (some x) hu
        subst j
        have he := J.embed_inj i hu
        subst u
        exact ⟨w,(L.mem_neighborFinset _ _).mpr a,hw⟩
    · rintro ⟨w,h,rfl⟩
      exact (J.embed i).map_rel ((L.mem_neighborFinset _ _).mp h)
  rw [← G.card_neighborFinset_eq_degree,eq,Finset.card_image_of_injective _ (J.embed_inj i),
    SimpleGraph.card_neighborFinset_eq_degree]
  exact (local_degree J i).2 x

theorem central_degree [Fintype V] [DecidableEq V] (x : W) : G.degree (J.core x) = d := by
  let A := (S.neighborFinset x).image J.core
  have size : A.card = S.degree x :=
    (Finset.card_image_of_injective _ J.core_inj).trans (S.card_neighborFinset_eq_degree x)
  have sub : A ⊆ G.neighborFinset (J.core x) := by
    intro v h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact (G.mem_neighborFinset _ _).mpr (J.core.map_rel ((S.mem_neighborFinset _ _).mp hy))
  have other (v : V) (h : v ∈ G.neighborFinset (J.core x)) :
      v ∈ A ∨ ∃ i y, root i = x ∧ (part H R i).Adj none y ∧ J.embed i y = v := by
    rcases J.edges _ _ ((G.mem_neighborFinset _ _).mp h) with ⟨u,y,a,hu,hy⟩ | ⟨i,u,y,a,hu,hy⟩
    · have e := J.core_inj hu
      subst u
      exact .inl (Finset.mem_image.mpr ⟨y,(S.mem_neighborFinset _ _).mpr a,hy⟩)
    · obtain ⟨rfl,hx⟩ := intersection J i u x hu
      exact .inr ⟨i,y,hx,a,hy⟩
  rw [← G.card_neighborFinset_eq_degree]
  by_cases center : ∀ i, x ≠ root i
  · have eq : G.neighborFinset (J.core x) = A := by
      refine Finset.Subset.antisymm ?_ sub
      intro v hv
      rcases other v hv with h | ⟨i,_,e,_⟩
      · exact h
      · exact False.elim (center i e.symm)
    exact (congrArg Finset.card eq).trans (size.trans (J.centers x center))
  push Not at center
  obtain ⟨i,rfl⟩ := center
  let B := ((part H R i).neighborFinset none).image (J.embed i)
  have eq : G.neighborFinset (J.core (root i)) = A ∪ B := by
    ext v
    rw [Finset.mem_union]
    constructor
    · intro h
      rcases other v h with h' | ⟨j,y,e,a,hy⟩
      · exact .inl h'
      · have same := J.distinct e
        subst j
        exact .inr (Finset.mem_image.mpr ⟨y,(SimpleGraph.mem_neighborFinset _ _ _).mpr a,hy⟩)
    · rintro (h | h)
      · exact sub h
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        rw [SimpleGraph.mem_neighborFinset,← J.glue i]
        exact (J.embed i).map_rel ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,hey⟩ := Finset.mem_image.mp hb
    obtain ⟨rfl,_⟩ := intersection J i y x hey
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).ne rfl
  rw [eq,Finset.card_union_of_disjoint dis,size]
  unfold B
  rw [Finset.card_image_of_injective _ (J.embed_inj i),SimpleGraph.card_neighborFinset_eq_degree,
    (local_degree J i).1,J.degrees i]

include J in
theorem regular [Fintype V] [DecidableEq V] : IsRegular G d := by
  intro v
  rcases J.vertices v with ⟨x,rfl⟩ | ⟨i,x,rfl⟩
  · exact central_degree J x
  · exact old_degree J i x

include J in
theorem connected : G.Connected := by
  let w := Classical.choice J.conn.nonempty
  apply DenseFamily.connected_of_reach (J.core w)
  intro v
  rcases J.vertices v with ⟨x,rfl⟩ | ⟨i,x,rfl⟩
  · exact (J.conn w x).map J.core
  · obtain ⟨y,port,reach⟩ := J.reaches i x
    have spoke : (part H R i).Adj none (some y) := port
    have start := (J.conn w (root i)).map J.core
    rw [← J.glue i] at start
    exact start.trans ((spoke.reachable.trans (reachable_after_split (R i) reach)).map (J.embed i))

/-- The indicated partition, with both parts of S allowed to contain roots. -/
theorem canonical (C : S.Coloring (Fin 2)) (B : ∀ i, (H i).Coloring (Fin 2)) :
    ∃ F : G.Coloring (Fin 3),
      (∀ w, F (J.core w) = if ∃ i, root i = w then 2 else (C w).castSucc) ∧
      ∀ i x, F (J.embed i (some x)) = (B i x).castSucc := by
  let col (w : W) : Fin 3 := if ∃ i, root i = w then 2 else (C w).castSucc
  let f (v : V) : Fin 3 :=
    if h : ∃ w, J.core w = v then col (Classical.choose h) else
      if h' : ∃ i x, J.embed i (some x) = v then
        (B (Classical.choose h') (Classical.choose (Classical.choose_spec h'))).castSucc
      else 0
  have core (w : W) : f (J.core w) = col w := by
    have h : ∃ u, J.core u = J.core w := ⟨w,rfl⟩
    unfold f
    rw [dite_eq_left h,J.core_inj (Classical.choose_spec h)]
  have old (i : Z) (x : X i) : f (J.embed i (some x)) = (B i x).castSucc := by
    have h : ¬∃ y, J.core y = J.embed i (some x) :=
      fun ⟨y,hy⟩ => J.fresh i x y hy.symm
    have h' : ∃ j y, J.embed j (some y) = J.embed i (some x) := ⟨i,x,rfl⟩
    have same (j : Z) (y : X j) (e : J.embed j (some y) = J.embed i (some x)) :
        (B j y).castSucc = (B i x).castSucc := by
      have ij := J.separate _ _ _ _ e
      subst j
      rw [Option.some.inj (J.embed_inj i e)]
    unfold f
    rw [dite_eq_right h,dite_eq_left h']
    exact same _ _ (Classical.choose_spec (Classical.choose_spec h'))
  have apex (i : Z) : f (J.embed i none) = 2 := by
    rw [J.glue,core]
    unfold col
    rw [ite_eq_left (show ∃ j, root j = root i from ⟨i,rfl⟩)]
  have ne (a : Fin 2) : a.castSucc ≠ (2 : Fin 3) := by revert a; decide
  refine ⟨SimpleGraph.Coloring.mk f ?_,core,old⟩
  intro u v adj
  rcases J.edges _ _ adj with ⟨x,y,a,rfl,rfl⟩ | ⟨i,x,y,a,rfl,rfl⟩
  · rw [core,core]
    unfold col
    split_ifs with h k
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨j,rfl⟩ := k
      exact False.elim (J.independent i j a)
    · exact Ne.symm (ne _)
    · exact ne _
    · exact fun e => C.valid a (Fin.castSucc_injective _ e)
  · cases x <;> cases y
    · exact False.elim a
    · rw [apex,old]
      exact Ne.symm (ne _)
    · rw [old,apex]
      exact ne _
    · rw [old,old]
      exact fun e => (B i).valid a.1 (Fin.castSucc_injective _ e)

include J in
theorem chromatic : ChromaticNumberEq G 3 := by
  obtain ⟨C⟩ := J.bip
  obtain ⟨F,_⟩ := canonical J C (fun i => Classical.choice (J.shores i))
  refine ⟨⟨F⟩,?_⟩
  rintro r hr ⟨g⟩
  let i := Classical.choice J.nonempty
  obtain ⟨N,order,edges⟩ := local_count J i
  have bound (x : Option (X i)) : (part H R i).degree x ≤ d := by
    cases x with
    | none =>
      rw [(local_degree J i).1]
      have := J.degrees i
      omega
    | some x => exact ((local_degree J i).2 x).le
  have no := overfull_not_bipartite (part H R i) d N order bound
    (by rw [SimpleGraph.edgeFinset_card]; exact edges)
  exact no (SimpleGraph.Colorable.mono (by omega : r ≤ 2) ⟨g.comp (J.embed i)⟩)

theorem incidence_card {U : Type*} [Fintype U] [DecidableEq U] (A : SimpleGraph U) (v : U) :
    (Finset.univ.filter (fun e : A.edgeSet => v ∈ e.val)).card = A.degree v := by
  let T := Finset.univ.filter (fun e : A.edgeSet => v ∈ e.val)
  have eq : T.image Subtype.val = A.incidenceFinset v := by
    ext e
    rw [SimpleGraph.mem_incidenceFinset]
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact ⟨a.property,(Finset.mem_filter.mp ha).2⟩
    · rintro ⟨he,hv⟩
      exact Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  exact (Finset.card_image_of_injective T Subtype.val_injective).symm.trans
    ((congrArg Finset.card eq).trans (A.card_incidenceFinset_eq_degree v))

include J in
theorem deadline [Fintype V] [DecidableEq V] [Fintype Z] (t : ℕ) : OnlineCompletable G (fun _ => t) (d+2*t+1) := by
  classical
  obtain ⟨φ,proper⟩ := BipartiteEdges.coloring S J.bip (degree_bound J)
  obtain ⟨D,hp,ho⟩ := galvin S J.bip φ proper
  have localK (i : Z) : ∃ E : LineDigraph (part H R i), IsKernelPerfect E ∧ OutDegLe E d ∧
      ∀ e : (part H R i).edgeSet, none ∈ e.val → (outNeighbors E e).card ≤ 2*(R i).card-1 := by
    have a := J.positive i
    have b := J.degrees i
    exact lemma3_2 (H i) d (R i).card (J.label i) (J.factors i) (R i) (J.regular i)
      (J.shores i) (J.cuts i) rfl (by omega) (by omega)
  choose E perfect deg spoke using localK
  let inc (i : Z) := Finset.univ.filter (fun e : S.edgeSet => root i ∈ e.val)
  let extra (i : Z) (b : (part H R i).edgeSet) := if none ∈ b.val then inc i else ∅
  refine Assembly.priority (X := fun i => Option (X i)) (part H R) J.embed J.embed_inj
    J.separate J.core.mapEdgeSet E perfect ?_ d t (outNeighbors D)
    (fun a => (ho a).trans (Nat.sub_le _ _)) ?_ extra ?_ ?_
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases J.edges x y (G.mem_edgeSet.mp he) with ⟨a,b,h,rfl,rfl⟩ | ⟨i,a,b,h,rfl,rfl⟩
      · exact .inl ⟨⟨s(a,b),S.mem_edgeSet.mpr h⟩,rfl⟩
      · exact .inr ⟨i,⟨s(a,b),(part H R i).mem_edgeSet.mpr h⟩,rfl⟩
  · intro T
    obtain ⟨K,sub,dis,absorb⟩ := hp T
    refine ⟨K,sub,?_,?_⟩
    · rintro a ha b hb ne ⟨v,h,k⟩
      obtain ⟨x,hx,ex⟩ := Sym2.mem_map.mp h
      obtain ⟨y,hy,ey⟩ := Sym2.mem_map.mp k
      have eq := J.core_inj (ex.trans ey.symm)
      subst y
      rcases D.oriented (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨ne,x,hx,hy⟩) with h | h
      · exact dis a ha b hb h
      · exact dis b hb a ha h
    · intro a h n
      obtain ⟨b,k,r⟩ := absorb a h n
      exact ⟨b,k,(mem_outNeighbors D a b).mpr r⟩
  · rintro i b a ⟨v,h,k⟩
    obtain ⟨x,hx,ex⟩ := Sym2.mem_map.mp h
    obtain ⟨y,hy,ey⟩ := Sym2.mem_map.mp k
    obtain ⟨rfl,rfl⟩ := intersection J i x y (ex.trans ey.symm)
    unfold extra
    rw [ite_eq_left hx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  · intro i b
    by_cases h : none ∈ b.val
    · unfold extra
      rw [ite_eq_left h]
      have size : (inc i).card = S.degree (root i) := incidence_card S (root i)
      have := J.degrees i
      have := spoke i b h
      omega
    · simpa [extra,h] using deg i b

theorem prop4_1_join : Prop4_1_JoinStmt.{u} := by
  classical
  intro W V Z _ _ _ _ S G d root X _ _ H R J
  let i := Classical.choice J.nonempty
  obtain ⟨N,order,count⟩ := local_count J i
  have reg := regular J
  have conn := connected J
  have cls := Assembly.overfull_copy (J.embed i) (J.embed_inj i) order count reg conn.nonempty
  refine ⟨reg,conn,chromatic J,cls,?_⟩
  intro t
  have _ : Nonempty V := conn.nonempty
  have mx : maxDegree G = d := SimpleGraph.IsRegularOfDegree.maxDegree_eq G reg
  have index : chromaticIndex G = d+1 := by rw [← mx]; exact cls
  have low := Assembly.lower_online (G := G) t (by omega)
  have up : chiOnline t G ≤ d + 2*t+1 :=
    Nat.sInf_le (s := {r | OnlineCompletable G (fun _ => t) r}) (deadline J t)
  omega

end SchauzAbsence.Join
