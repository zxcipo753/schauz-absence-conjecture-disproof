module

public import SchauzAbsence.Assembly

@[expose] public section

namespace SchauzAbsence.Boundary

open SpecGate GirthLobes EditDistance EditDistance.CenterPath KernelOnline
open scoped Classical BigOperators

section Star

variable {V : Type*} (L : SimpleGraph V) (z : V) {d : ℕ}

abbrev star (d : ℕ) := treeOfLobes L z d 1

def link (B : Leaves d 1) : (star L z d).edgeSet :=
  ⟨s(Sum.inl B.1,Sum.inr (B,z)),(star L z d).mem_edgeSet.mpr ⟨rfl,rfl⟩⟩

theorem leaf_count (d : ℕ) : Fintype.card (Leaves d 1) = d := by
  unfold Leaves
  rw [Fintype.card_sigma,Fin.sum_univ_one,Fintype.card_fin]
  simp [pathDegree]

theorem link_inj : Function.Injective (link (d := d) L z) := by
  intro B C eq
  have h : s((Sum.inl B.1 : Vert V d 1),Sum.inr (B,z)) = s(Sum.inl C.1,Sum.inr (C,z)) :=
    congrArg Subtype.val eq
  rcases Sym2.eq_iff.mp h with ⟨_,e⟩ | ⟨e,_⟩
  · exact congrArg Prod.fst (Sum.inr.inj e)
  · cases e

theorem cut (B C : Leaves d 1) (x : V) (h : Sum.inr (B,x) ∈ (link L z C).val) :
    B = C ∧ x = z := by
  rcases Sym2.mem_iff.mp h with h | h
  · cases h
  · exact Prod.mk.inj (Sum.inr.inj h)

theorem star_deadline [Fintype V] [DecidableEq V] (D : LineDigraph L)
    (perf : IsKernelPerfect D) (deg : OutDegLe D d)
    (slack : ∀ e : L.edgeSet, z ∈ e.val → (outNeighbors D e).card + 1 ≤ d) (t : ℕ) :
    OnlineCompletable (star L z d) (fun _ => t) (d+2*t+1) := by
  classical
  let extra (B : Leaves d 1) (b : L.edgeSet) := if z ∈ b.val then {B} else (∅ : Finset (Leaves d 1))
  refine Assembly.priority (I := Leaves d 1) (X := fun _ => V) (fun _ => L)
    (copy L z) (copy_inj L z) ?_ (link L z) (fun _ => D) (fun _ => perf) ?_ d t
    (fun _ => Finset.univ) (fun _ => by simp) ?_ extra ?_ ?_
  · intro B C x y h
    exact congrArg Prod.fst (Sum.inr.inj h)
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      change (star L z d).Adj x y at he
      rcases x with i | ⟨B,x⟩ <;> rcases y with j | ⟨C,y⟩
      · exact False.elim (SimpleGraph.Adj.ne (G := SimpleGraph.pathGraph 1) he (Subsingleton.elim i j))
      · obtain ⟨rfl,rfl⟩ := he
        exact .inl ⟨C,rfl⟩
      · obtain ⟨rfl,rfl⟩ := he
        exact .inl ⟨B,Subtype.ext Sym2.eq_swap⟩
      · have same : B = C := he.1
        subst C
        exact .inr ⟨B,⟨s(x,y),L.mem_edgeSet.mpr he.2⟩,rfl⟩
  · intro T
    by_cases h : T.Nonempty
    · obtain ⟨B,hB⟩ := h
      refine ⟨{B},Finset.singleton_subset_iff.mpr hB,?_,fun _ _ _ => ⟨B,by simp,Finset.mem_univ _⟩⟩
      simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩
  · rintro B b A ⟨x,hx,ha⟩
    obtain ⟨v,hv,rfl⟩ := Sym2.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := cut L z B A v ha
    simp [extra,hv]
  · intro B b
    by_cases h : z ∈ b.val
    · simpa [extra,h] using slack b h
    · simpa [extra,h] using deg b

end Star

open DenseFamily in
/-- A link occupying even one available special round at the apex
makes the sum of the lobe capacities strictly smaller than its size. -/
theorem saturated {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    {z : V} {d m N t : ℕ} (facts : LobeProperties L z d m N)
    (f : L.Coloring (Fin 3)) (fz : f z = 2)
    (shores : ∀ e : L.edgeSet, z ∉ e.val →
      (∃ x ∈ e.val, (f x).val = 0) ∧ (∃ y ∈ e.val, (f y).val = 1))
    (p : Bool) (gap : t + t*(if p then 1 else 0) ≤ m)
    (φ : L.edgeSet → Fin (d+2*t)) (proper : IsProperEdgeColoring L _ φ)
    (avoid : ∀ e : L.edgeSet, ∀ v ∈ e.val, (φ e).val ∉ blockAssignment (fun x => (f x).val) t p v)
    (r : Fin (d+2*t)) (hr : r.val < 2*t) (available : p = false → t ≤ r.val) :
    ∃ e : L.edgeSet, z ∈ e.val ∧ φ e = r := by
  classical
  let s : ℕ := if p then 1 else 0
  let S : Finset L.edgeSet := Finset.univ
  let F (c : Fin (d+2*t)) := S.filter fun e => φ e = c
  have small (c : Fin (d+2*t)) (hc : c.val < 2*t) (e : L.edgeSet) (h : e ∈ F c) : z ∈ e.val := by
    by_contra hn
    have eq := (Finset.mem_filter.mp h).2
    obtain ⟨⟨x,hx,kx⟩,⟨y,hy,ky⟩⟩ := shores e hn
    by_cases first : c.val < t
    · apply avoid e x hx
      simpa [blockAssignment,absentBlock,eq,kx] using first
    · apply avoid e y hy
      simp [blockAssignment,absentBlock,eq,ky]
      omega
  have single (c : Fin (d+2*t)) (hc : c.val < 2*t) : (F c).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he k hk
    by_contra ne
    exact color_matching proper S c e he k hk ne ⟨z,small c hc e he,small c hc k hk⟩
  have bound (c : Fin (d+2*t)) : (F c).card ≤ weight t N s c.val := by
    by_cases hi : c.val < t
    · rw [weight,ite_eq_left hi]
      cases p with
      | true => exact single c (by omega)
      | false =>
        have empty : F c = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          have eq := (Finset.mem_filter.mp he).2
          apply avoid e z (small c (by omega) e he)
          simpa [blockAssignment,absentBlock,eq,fz] using hi
        simp [s,empty]
    · by_cases hj : c.val < 2*t
      · simpa [weight,hi,hj] using single c hj
      · have h := matching_size (F c) (color_matching proper S c)
        rw [facts.order] at h
        simpa [weight,hi,hj] using (show (F c).card ≤ N by omega)
  by_contra bad
  have empty : F r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e he =>
    bad ⟨e,small r hr e he,(Finset.mem_filter.mp he).2⟩)
  have strict : (F r).card < weight t N s r.val := by
    rw [empty,Finset.card_empty]
    cases p
    · have h := available rfl
      simp [weight,hr,Nat.not_lt.mpr h]
    · simp [weight,s,hr]
  have low : S.card < d*N + t + t*s := calc
    S.card = ∑ c, (F c).card := Finset.card_eq_sum_card_fiberwise
      (s := S) (f := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    _ < ∑ c : Fin (d+2*t), weight t N s c.val :=
      Finset.sum_lt_sum (fun c _ => bound c) ⟨r,Finset.mem_univ _,strict⟩
    _ = _ := sum_weight d t N s
  change (Finset.univ : Finset L.edgeSet).card < _ at low
  rw [Finset.card_univ,facts.edges] at low
  change t + t*s ≤ m at gap
  omega

def prescription {V : Type*} (f : V → Fin 3) (d t : ℕ) (p : Bool) :
    AbsenceAssignment (Vert V d 1)
  | .inl _ => DenseFamily.absentBlock t (if p then 0 else 2)
  | .inr (_,x) => DenseFamily.blockAssignment (fun v => (f v).val) t p x

theorem no_star {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    {z : V} {d m N t : ℕ} (facts : LobeProperties L z d m N)
    (f : L.Coloring (Fin 3)) (fz : f z = 2)
    (shores : ∀ e : L.edgeSet, z ∉ e.val →
      (∃ x ∈ e.val, (f x).val = 0) ∧ (∃ y ∈ e.val, (f y).val = 1))
    (ht : 1 ≤ t) (hd : 0 < d) (p : Bool) (gap : t + t*(if p then 1 else 0) ≤ m) :
    ¬HasAvoidingEdgeColoring (star L z d) (prescription f d t p) (d+2*t) := by
  rintro ⟨φ,proper,avoid⟩
  let r (B : Leaves d 1) := φ (link L z B)
  have outside (B : Leaves d 1) : 3*t ≤ (r B).val := by
    let a := copy L z B
    have left : (r B).val ∉ DenseFamily.absentBlock t (if p then 0 else 2) :=
      avoid (link L z B) _ (Sym2.mem_mk_left _ _)
    have right : (r B).val ∉ DenseFamily.blockAssignment (fun x => (f x).val) t p z :=
      avoid (link L z B) _ (Sym2.mem_mk_right _ _)
    simp only [DenseFamily.blockAssignment,DenseFamily.absentBlock,Finset.mem_Ico,fz] at left right
    by_contra! h
    have special : (r B).val < 2*t ∧ (p = false → t ≤ (r B).val) := by
      cases p <;> simp at left right ⊢ <;> omega
    have ok : IsProperEdgeColoring L _ (φ ∘ a.mapEdgeSet) := by
      rintro e k ne ⟨x,hx,hy⟩
      exact proper _ _ (fun eq => ne (SimpleGraph.Hom.mapEdgeSet.injective a (copy_inj L z B) eq))
        ⟨a x,Sym2.mem_map.mpr ⟨x,hx,rfl⟩,Sym2.mem_map.mpr ⟨x,hy,rfl⟩⟩
    obtain ⟨e,hz,eq⟩ := saturated facts f fz shores p gap _ ok
      (fun e x hx => avoid (a.mapEdgeSet e) (a x) (Sym2.mem_map.mpr ⟨x,hx,rfl⟩))
      (r B) special.1 special.2
    have diff : a.mapEdgeSet e ≠ link L z B := by
      intro he
      have hm : Sum.inl B.1 ∈ (a.mapEdgeSet e).val := by
        rw [he]
        exact Sym2.mem_mk_left _ _
      obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp hm
      cases hx
    exact proper _ _ diff ⟨a z,Sym2.mem_map.mpr ⟨z,hz,rfl⟩,Sym2.mem_mk_right _ _⟩ eq
  have inj : Function.Injective (fun B => (r B).val) := by
    intro B C h
    by_contra ne
    have hc : (Sum.inl B.1 : Vert V d 1) ∈ (link L z C).val := by
      rw [show B.1 = C.1 from Subsingleton.elim _ _]
      exact Sym2.mem_mk_left _ _
    exact proper _ _ (fun eq => ne (link_inj L z eq)) ⟨_,Sym2.mem_mk_left _ _,hc⟩ (Fin.ext h)
  have sub : Finset.univ.image (fun B => (r B).val) ⊆ Finset.Ico (3*t) (d+2*t) := by
    intro v hv
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Ico.mpr ⟨outside B,(r B).isLt⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,leaf_count,Nat.card_Ico] at count
  omega

theorem theorem2_full : Theorem2_FullStmt := by
  classical
  intro t d g ht hd hg
  rcases Nat.even_or_odd d with even | odd
  · have parity : 2*(d/2) = d := by obtain ⟨k,hk⟩ := even; omega
    obtain ⟨V,fin,dec,G,c,r,n,k,h,a,o,p⟩ := even_girth even ht (by omega) hg
    exact ⟨V,fin,dec,G,c,r,n,k,h,a,o,fun e => p (by omega)⟩
  obtain ⟨n,H,conn,reg,⟨C⟩,girth,⟨P⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨a,b,he,_,_⟩ := colored_factor_edge conn C P i
  let m := d/2
  have half : 2*m+1=d := by obtain ⟨k,h⟩ := odd; dsimp [m]; omega
  let V := Option (Fin m × Fin n)
  let L := lobe H m a b
  let G := star L none d
  let f := lobe_coloring C m a b
  let F : G.Coloring (Fin 3) := prescribed L none f rfl
  have facts := lobe_properties reg conn ⟨C⟩ P i he (m := m) (by omega) (by omega)
  have connectedG : G.Connected := CenterPath.connected L none facts.connected (by decide)
  have regG : IsRegular G d := CenterPath.regular L none (by omega)
    (by rw [facts.apex_degree]; exact half) facts.old_degree
  let B : Leaves d 1 := ⟨0,⟨0,by simp [pathDegree]; omega⟩⟩
  let emb : L →g G := copy L none B
  have chrom : ChromaticNumberEq G 3 :=
    ⟨⟨F⟩,fun r h ⟨u⟩ => facts.chromatic.2 r h ⟨u.comp emb⟩⟩
  have cls : IsClassTwo G := Assembly.overfull_copy emb (copy_inj L none B) facts.order
    (by rw [facts.edges]; omega) regG connectedG.nonempty
  obtain ⟨D,hp,ho,hs⟩ := lobe_orientation reg ⟨C⟩ P i he (m := m) (by omega) (by omega)
  have win : OnlineCompletable G (fun _ => t) (d+2*t+1) :=
    star_deadline L none D hp ho (fun e h => by have := hs e h; omega) t
  have no (p : Bool) (gap : t+t*(if p then 1 else 0) ≤ m) :
      ¬HasAvoidingEdgeColoring G (prescription f d t p) (d+2*t) :=
    no_star facts f rfl (lobe_shores C) ht (by omega) p gap
  have allc (c : AbsenceAssignment (Vert V d 1)) (hc : HasBound c t) :
      HasAvoidingEdgeColoring G c (d+2*t+1) := avoiding_of_online win c hc
  have opt : ∀ c, HasBound c t → HasAvoidingEdgeColoring G c (chiAvoid t G) :=
    Nat.sInf_mem (s := {q | ∀ c, HasBound c t → HasAvoidingEdgeColoring G c q}) ⟨_,allc⟩
  have size (p : Bool) (v : Vert V d 1) : (prescription f d t p v).card = t := by
    rcases v with j | ⟨A,x⟩ <;> simp [prescription,DenseFamily.blockAssignment]
  have low : d+2*t < chiAvoid t G := by
    by_contra! h
    exact no false (by change t+t*0 ≤ m; omega)
      (avoiding_mono h (opt _ (fun v => (size false v).le)))
  have on : chiOnline t G ≤ d+2*t+1 := Nat.sInf_le (s := {q | OnlineCompletable G (fun _ => t) q}) win
  have cmp := offline_le_online t G
  have adj := H.mem_edgeSet.mp (mem_games.mp ((P.matching i).1 he))
  refine ⟨Vert V d 1,inferInstance,inferInstance,G,connectedG,regG,chrom,cls,
    CenterPath.girth L none (lobe_girth adj girth),by omega,by omega,?_⟩
  intro big
  have proper : IsProperAbsence G (prescription f d t true) t := by
    have eq : prescription f d t true = DenseFamily.blockAssignment (fun v => (F v).val) t true := by
      funext v
      rcases v with j | ⟨A,x⟩
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
      · rfl
    rw [eq]
    exact blocks_of_coloring F t
  exact ⟨_,proper,size true,allc _ proper.1,
    fun r hr h => no true (by change t+t*1 ≤ m; omega) (avoiding_mono (by omega) h)⟩

end SchauzAbsence.Boundary
