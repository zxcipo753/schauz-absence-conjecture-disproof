module

public import SchauzAbsence.Repair
public import SchauzAbsence.Boundary

@[expose] public section

namespace SchauzAbsence.Threshold

open SpecGate GirthLobes EditDistance EditDistance.CenterPath
open scoped Classical BigOperators

universe u

theorem blocks {t d : ℕ} (td : t ≤ d) :
    RoundBlocks t (d+2*t) (fun i => DenseFamily.absentBlock t i.val) := by
  refine ⟨fun _ => DenseFamily.card_absentBlock _ _,?_,?_⟩
  · intro i r hr
    have h := (Finset.mem_Ico.mp hr).2
    have := Nat.mul_le_mul_right t (show i.val ≤ 2 by omega)
    exact Finset.mem_range.mpr (by omega)
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro r a b
    obtain ⟨ai,bi⟩ := Finset.mem_Ico.mp a
    obtain ⟨aj,bj⟩ := Finset.mem_Ico.mp b
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with h | h
    · have := Nat.mul_le_mul_right t (show i.val + 1 ≤ j.val by omega)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right t (show j.val + 1 ≤ i.val by omega)
      rw [Nat.succ_mul] at this
      omega

section Build

variable {X : Type} [Fintype X] [DecidableEq X] {H : SimpleGraph X}
    {a b : X} {d m g t : ℕ}

omit [Fintype X] in
theorem sep (m : ℕ) (a b : X) (e : Sym2 (Fin m × X)) (he : e ∈ cuts m a b)
    (f : Sym2 (Fin m × X)) (hf : f ∈ cuts m a b) (x : Fin m × X) (hx : x ∈ e)
    (y : Fin m × X) (hy : y ∈ f) (h : (pieces H m).Reachable x y) : e = f := by
  have same {x y : Fin m × X} (p : (pieces H m).Reachable x y) : x.1 = y.1 := by
    obtain ⟨w⟩ := p
    induction w with
    | nil => rfl
    | cons adj _ ih => exact adj.1.trans ih
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
  have u : x.1 = i := by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
  have v : y.1 = j := by rcases Sym2.mem_iff.mp hy with rfl | rfl <;> rfl
  rw [u.symm.trans ((same h).trans v)]

theorem example_of_core {W V Z : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Fintype Z] {S : SimpleGraph W} {G : SimpleGraph V} {root : Z → W}
    (C : H.Coloring (Fin 2))
    (ht : 1 ≤ t) (td : t ≤ d) (big : 2*t ≤ m)
    (J : Joined S G d root (fun _ => Fin m × X) (fun _ => pieces H m) (fun _ => cuts m a b))
    (girth : GirthGe G g) (cover : ∀ x y, S.Adj x y → (∃ i, root i = x) ∨ ∃ i, root i = y)
    (gap : 2*t < m ∨ ∃ y, ∀ i, y ≠ root i) : TransitionExample d t g := by
  classical
  let P (i : Fin 3) := DenseFamily.absentBlock t i.val
  let B := Classical.choice J.bip
  obtain ⟨u,co,old⟩ := Join.canonical J B (fun _ => piece_coloring C m)
  let c := P ∘ u
  have ca : Canonical J P c := by
    refine ⟨B,fun _ => piece_coloring C m,?_,?_,?_⟩
    · intro y hy
      have no : ¬∃ i, root i = y := fun ⟨i,h⟩ => hy i h.symm
      exact congrArg P ((co y).trans (ite_eq_right no))
    · intro i
      exact congrArg P ((co _).trans (ite_eq_left (show ∃ j, root j = root i from ⟨i,rfl⟩)))
    · intro i x
      exact congrArg P (old i x)
  let A := Finset.univ.image root
  let n := Function.extend root (fun _ => (cuts m a b).card) (fun _ => 0)
  have size (z : W) (hz : z ∈ A) : n z = m := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    unfold n
    rw [J.distinct.extend_apply,cut_count]
  have w : maxWeight S A n t = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le ?_
    intro T h
    have ok : BMatching A n t T := (Finset.mem_filter.mp h).2
    have empty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨e,he⟩ hT
      induction e using Sym2.ind with
      | _ x y =>
        have atRoot (i : Z) (mem : root i ∈ s(x,y)) : False := by
          have hz : root i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
          have ub := ok (root i)
          rw [portCapacity,ite_eq_left hz,size _ hz] at ub
          have pos : 0 < edgeDegree T (root i) :=
            Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hT,mem⟩⟩
          omega
        rcases cover x y (S.mem_edgeSet.mp he) with ⟨i,hx⟩ | ⟨i,hy⟩
        · exact atRoot i (Sym2.mem_iff.mpr (.inl hx))
        · exact atRoot i (Sym2.mem_iff.mpr (.inr hy))
    simp [empty,incidenceWeight,edgeDegree]
  have positive : 1 ≤ repairFormula S A n t := by
    rw [repairFormula,w,Nat.sub_zero]
    rcases gap with more | ⟨y,notRoot⟩
    · let i := Classical.choice J.nonempty
      have hz : root i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have le : n (root i)-2*t ≤ ∑ z ∈ A, (n z-2*t) :=
        Finset.single_le_sum (f := fun z => n z-2*t) (fun _ _ => Nat.zero_le _) hz
      rw [size _ hz] at le
      omega
    · have outside : y ∈ Aᶜ := by
        apply Finset.mem_compl.mpr
        intro h
        obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
        exact notRoot i eq.symm
      have := Nat.mul_pos ht (Finset.card_pos.mpr ⟨y,outside⟩)
      omega
  have hsep := fun (_ : Z) => sep (H := H) m a b
  obtain ⟨eq,_,lower⟩ := Repair.theorem4_repair S G d t root _ _ _ J P c ht td (blocks td) ca hsep
  obtain ⟨regular,connected,chromatic,cls,_⟩ := Join.prop4_1_join S G d root _ _ _ J
  refine ⟨W,V,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,S,G,root,
    (fun _ => Fin m × X),inferInstance,inferInstance,_,_,J,P,c,hsep,blocks td,⟨ca⟩,girth,
    connected,regular,chromatic,cls,positive.trans_eq eq.symm,?_⟩
  intro fit
  have h : repairFormula S A n t ≤ deletionCost c c := lower c fit
  simp [deletionCost] at h
  omega

theorem cut_mem (F : OneFactorization H d) (j : Fin d) (edge : s(a,b) ∈ F.factor j) (m : ℕ) :
    cuts m a b ⊆ (piece_factors F m).factor j := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨s(a,b),edge,rfl⟩⟩

omit [Fintype X] in
theorem reach (conn : H.Connected) (m : ℕ) (a b : X) (x : Fin m × X) :
    ∃ y, IsPort (cuts m a b) y ∧ (pieces H m).Reachable y x := by
  let f : H →g pieces H m := ⟨copyVertex x.1, fun h => ⟨rfl,h⟩⟩
  exact ⟨(x.1,a),⟨s((x.1,a),(x.1,b)),Finset.mem_image_of_mem _ (Finset.mem_univ x.1),
    Sym2.mem_mk_left _ _⟩,(conn a x.2).map f⟩

def rays (I : Type) : SimpleGraph (Option I) where
  Adj
    | none,some _ | some _,none => True
    | _,_ => False
  symm.symm x y h := by cases x <;> cases y <;> exact h
  loopless.irrefl x := by cases x <;> exact id

theorem star_case (reg : IsRegular H d) (conn : H.Connected) (C : H.Coloring (Fin 2))
    (F : OneFactorization H d) (j : Fin d) (edge : s(a,b) ∈ F.factor j)
    (hg : GirthGe H g) (ht : 1 ≤ t) (big : 2*t ≤ m) (odd : 2*m+1 = d) :
    TransitionExample d t g := by
  classical
  let L := lobe H m a b
  let I := Leaves d 1
  let S := rays I
  let G := Boundary.star L none d
  let f : Option I → Vert (Option (Fin m × X)) d 1
    | none => .inl 0
    | some i => .inr (i,none)
  let u : S →g G := ⟨f,by
    rintro (_ | i) (_ | j') h
    · exact False.elim h
    · exact ⟨Subsingleton.elim _ _,rfl⟩
    · exact ⟨Subsingleton.elim _ _,rfl⟩
    · exact False.elim h⟩
  have adj := H.mem_edgeSet.mp (mem_games.mp ((F.matching j).1 edge))
  have girth : GirthGe G g := CenterPath.girth L none (lobe_girth adj hg)
  have J : Joined S G d (some : I → Option I) (fun _ => Fin m × X)
      (fun _ => pieces H m) (fun _ => cuts m a b) := by
    refine {
      conn := ?_, bip := ?_, nonempty := ?_, distinct := Option.some_injective _
      independent := fun _ _ h => h
      centers := ?_, degrees := ?_, positive := fun _ => by rw [cut_count]; omega
      regular := fun _ => piece_regular H reg m
      shores := fun _ => ⟨piece_coloring C m⟩
      factors := fun _ => piece_factors F m
      label := fun _ => j, cuts := fun _ => cut_mem F j edge m
      reaches := fun _ => reach conn m a b
      core := u, embed := copy L none
      core_inj := ?_, embed_inj := copy_inj L none
      separate := fun _ _ _ _ eq => congrArg Prod.fst (Sum.inr.inj eq)
      glue := fun _ => rfl, fresh := ?_, vertices := ?_, edges := ?_ }
    · apply DenseFamily.connected_of_reach none
      rintro (_ | i)
      · exact SimpleGraph.Reachable.refl _
      · exact (show S.Adj none (some i) from True.intro).reachable
    · refine ⟨SimpleGraph.Coloring.mk (fun v => if v = none then 0 else 1) ?_⟩
      rintro (_ | i) (_ | l) h
      · exact False.elim h
      · simp
      · simp
      · exact False.elim h
    · exact Fintype.card_pos_iff.mp (by rw [Boundary.leaf_count]; omega)
    · rintro (_ | i) no
      · rw [← S.card_neighborFinset_eq_degree]
        trans (Finset.univ.image (some : I → Option I)).card
        · congr 1; ext x; cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [S, rays]
        · rw [Finset.card_image_of_injective _ (Option.some_injective _),
            Finset.card_univ, Boundary.leaf_count]
      · exact False.elim (no i rfl)
    · intro i
      rw [← S.card_neighborFinset_eq_degree, cut_count]
      have h1 : ∀ {k}, k = 1 → k + 2 * m = d := fun hk => by omega
      apply h1
      trans ({none} : Finset (Option I)).card
      · congr 1; ext x; cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [S, rays]
      · exact Finset.card_singleton none
    · change Function.Injective f
      rintro (_ | i) (_ | l) eq <;> simp [f] at eq ⊢
      exact eq
    · intro i x y
      change Sum.inr (i,some x) ≠ f y
      cases y <;> simp [f]
    · rintro (x | ⟨i,_ | y⟩)
      · have : x = 0 := Subsingleton.elim _ _
        subst x
        exact .inl ⟨none,rfl⟩
      · exact .inl ⟨some i,rfl⟩
      · exact .inr ⟨i,y,rfl⟩
    · rintro (x | ⟨i,v⟩) (y | ⟨l,w⟩) h
      · exact False.elim ((show (SimpleGraph.pathGraph 1).Adj x y from h).ne (Subsingleton.elim _ _))
      · have eq : w = none := h.2
        subst w
        exact .inl ⟨none,some l,True.intro,congrArg Sum.inl (Subsingleton.elim _ _),rfl⟩
      · have eq : v = none := h.2
        subst v
        exact .inl ⟨some i,none,True.intro,rfl,congrArg Sum.inl (Subsingleton.elim _ _)⟩
      · have same : i = l := h.1
        subst l
        exact .inr ⟨i,v,w,h.2,rfl,rfl⟩
  refine example_of_core C ht (by omega) big J girth ?_ (.inr ⟨none,fun _ => by simp⟩)
  rintro (_ | i) (_ | l) h
  · exact False.elim h
  · exact .inr ⟨l,rfl⟩
  · exact .inl ⟨i,rfl⟩
  · exact False.elim h

theorem single_case (reg : IsRegular H d) (conn : H.Connected) (C : H.Coloring (Fin 2))
    (F : OneFactorization H d) (j : Fin d) (edge : s(a,b) ∈ F.factor j)
    (hg : GirthGe H g) (ht : 1 ≤ t) (big : 2*t < m) (even : 2*m = d) :
    TransitionExample d t g := by
  classical
  let L := lobe H m a b
  let S := (⊥ : SimpleGraph Unit)
  have adj := H.mem_edgeSet.mp (mem_games.mp ((F.matching j).1 edge))
  have J : Joined S L d (id : Unit → Unit) (fun _ => Fin m × X)
      (fun _ => pieces H m) (fun _ => cuts m a b) := by
    refine {
      conn := DenseFamily.connected_of_reach () (fun x => by cases x; exact SimpleGraph.Reachable.refl _)
      bip := ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => False.elim h)⟩
      nonempty := ⟨()⟩, distinct := Function.injective_id
      independent := fun _ _ h => h
      centers := fun y no => False.elim (no y rfl)
      degrees := ?_, positive := fun _ => by rw [cut_count]; omega
      regular := fun _ => piece_regular H reg m
      shores := fun _ => ⟨piece_coloring C m⟩
      factors := fun _ => piece_factors F m
      label := fun _ => j, cuts := fun _ => cut_mem F j edge m
      reaches := fun _ => reach conn m a b
      core := ⟨fun _ => none,fun h => False.elim h⟩
      embed := fun _ => ⟨id,fun h => h⟩
      core_inj := fun _ _ _ => Subsingleton.elim _ _
      embed_inj := fun _ => Function.injective_id
      separate := fun _ _ _ _ _ => Subsingleton.elim _ _
      glue := fun _ => rfl, fresh := fun _ _ _ => Option.some_ne_none _
      vertices := ?_
      edges := fun u v h => .inr ⟨(),u,v,h,rfl,rfl⟩ }
    · intro i
      rw [cut_count, even]
      have h0 : ∀ {k}, k = 0 → k + d = d := fun hk => by omega
      apply h0
      rw [← S.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext x; simp [S]
    · rintro (_ | x)
      · exact .inl ⟨(),rfl⟩
      · exact .inr ⟨(),x,rfl⟩
  exact example_of_core C ht (by omega) big.le J (lobe_girth adj hg)
    (fun _ _ h => False.elim h) (.inl big)

end Build

theorem cor5_1_transition : Cor5_1_TransitionStmt.{u} := by
  classical
  constructor
  · intro W V Z _ _ _ _ _ S G d t root X _ _ H R J P c₀ ht td B C sep' small
    let A := Finset.univ.image root
    let n := Function.extend root (fun i => (R i).card) (fun _ => 0)
    have cen (y : W) (h : y ∉ A) := J.centers y (fun i eq =>
      h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩))
    have deg (v : W) (hv : v ∈ A) : S.degree v + 2*n v = d := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      unfold n
      rw [J.distinct.extend_apply,J.degrees]
    have zero := (Transition.transition_matching S A n d t J.bip cen deg ht td small).2.2
    obtain ⟨eq,⟨c,valid,charge,onlyLeft⟩,_⟩ :=
      Repair.theorem4_repair S G d t root X H R J P c₀ ht td B C sep'
    have same : c = c₀ := by
      funext v
      by_contra ne
      have h := Finset.single_le_sum (s := Finset.univ) (f := fun x => (c₀ x \ c x).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      rw [(onlyLeft v ne).1] at h
      exact (Nat.not_succ_le_zero 0) (h.trans_eq (charge.trans zero))
    exact ⟨eq.trans zero,same ▸ valid⟩
  · intro d t g ht big hg
    obtain ⟨n,H,conn,reg,⟨C⟩,girth,⟨P⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
    let j : Fin d := ⟨0,by omega⟩
    obtain ⟨a,b,he,_,_⟩ := colored_factor_edge conn C P j
    rcases Nat.even_or_odd d with ⟨m,h⟩ | ⟨m,h⟩
    · exact single_case reg conn C P j he girth ht (m := m) (by omega) (by omega)
    · exact star_case reg conn C P j he girth ht (m := m) (by omega) (by omega)

end SchauzAbsence.Threshold
