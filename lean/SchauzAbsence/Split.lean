module

public import SchauzAbsence.Allocation

@[expose] public section

namespace SchauzAbsence.Split

open SpecGate
open scoped Classical BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {Q P R : SimpleGraph V}
    {A B : Finset V} {b c d : ℕ}

theorem placed_bounds (h : Placed A B P b c) :
    (∀ v ∈ A ∪ B, P.degree v ≤ c) ∧ (∑ v ∈ A, P.degree v) = ∑ v ∈ B, P.degree v := by
  obtain ⟨C,D,hC,hD,ac,bd,_,bip⟩ := h.placement
  have dis := Finset.disjoint_coe.mp bip.disjoint
  constructor
  · intro v hv
    rw [← P.card_neighborFinset_eq_degree]
    rcases Finset.mem_union.mp hv with a | a
    · refine (Finset.card_le_card (t := D) ?_).trans hD.le
      intro y hy
      have other := SimpleGraph.isBipartiteWith_neighborFinset_subset bip
        (Finset.mem_union_left C a) hy
      exact (Finset.mem_union.mp other).resolve_left
        (fun k => h.outside v a y k ((P.mem_neighborFinset _ _).mp hy))
    · refine (Finset.card_le_card (t := C) ?_).trans hC.le
      intro x hx
      have other := SimpleGraph.isBipartiteWith_neighborFinset_subset' bip
        (Finset.mem_union_left D a) hx
      exact (Finset.mem_union.mp other).resolve_left
        (fun k => h.outside x k v a ((P.mem_neighborFinset _ _).mp hx).symm)
  · have eq := SimpleGraph.isBipartiteWith_sum_degrees_eq bip
    have l : (∑ x ∈ C, P.degree x) = c*b := by
      calc
        _ = ∑ _x ∈ C, b := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          apply h.full
          intro k
          rcases Finset.mem_union.mp k with ha | hb
          · exact Finset.disjoint_left.mp ac ha hx
          · exact Finset.disjoint_left.mp dis (Finset.mem_union_right A hx) (Finset.mem_union_left D hb)
        _ = _ := by rw [Finset.sum_const,smul_eq_mul,hC]
    have r : (∑ x ∈ D, P.degree x) = c*b := by
      calc
        _ = ∑ _x ∈ D, b := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          apply h.full
          intro k
          rcases Finset.mem_union.mp k with ha | hb
          · exact Finset.disjoint_left.mp dis (Finset.mem_union_left C ha) (Finset.mem_union_right B hx)
          · exact Finset.disjoint_left.mp bd hb hx
        _ = _ := by rw [Finset.sum_const,smul_eq_mul,hD]
    rw [Finset.sum_union ac,Finset.sum_union bd,l,r] at eq
    exact Nat.add_right_cancel eq

theorem split_count (T : Finset Q.edgeSet) (v : V) :
    edgeDegree T v + edgeDegree Tᶜ v = Q.degree v := by
  classical
  let I := Finset.univ.filter (fun e : Q.edgeSet => v ∈ e.val)
  have l : T.filter (fun e => v ∈ e.val) = I.filter (fun e => e ∈ T) := by
    ext e
    simp [I,and_comm]
  have r : Tᶜ.filter (fun e => v ∈ e.val) = I.filter (fun e => e ∉ T) := by
    ext e
    simp [I,and_comm]
  unfold edgeDegree
  rw [l,r,Finset.card_filter_add_card_filter_not]
  exact Join.incidence_card Q v

omit [Fintype V] [DecidableEq V] in
theorem only_one (bip : Q.IsBipartiteWith (↑A) (↑B))
    (e : Q.edgeSet) (v w : V) (hv : v ∈ e.val) (hw : w ∈ e.val) :
    v = w ∨ (v ∈ A ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ A) := by
  obtain ⟨x,hx⟩ := Sym2.mem_iff_exists.mp hv
  have h := e.property
  rw [hx] at h hw
  rcases Sym2.mem_iff.mp hw with eq | eq
  · exact .inl eq.symm
  · subst w
    exact .inr (bip.mem_of_adj (Q.mem_edgeSet.mp h))

theorem directed (bip : Q.IsBipartiteWith (↑A) (↑B)) (f : Q.edgeSet → V)
    (hit : ∀ e, f e ∈ e.val) (v : V) (hv : v ∈ A) :
    edgeDegree (Finset.univ.filter (fun e => f e ∈ A)) v =
      (Finset.univ.filter (fun e => f e = v)).card := by
  unfold edgeDegree
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨ha,h⟩
    rcases only_one bip e _ _ (hit e) h with eq | ⟨_,b⟩ | ⟨b,_⟩
    · exact eq
    · exact False.elim (Set.disjoint_left.mp bip.disjoint hv b)
    · exact False.elim (Set.disjoint_left.mp bip.disjoint ha b)
  · intro eq
    rw [eq]
    exact ⟨hv,eq ▸ hit e⟩

theorem select (h : SplitInput A B Q P R d b c)
    (dense : ∀ v ∈ A ∪ B, d + 2*c ≤ 2*Q.degree v) : SplitCompletion Q P R b := by
  classical
  obtain ⟨pp,bal⟩ := placed_bounds h.first
  have rr := (placed_bounds h.second).1
  have dis := Finset.disjoint_coe.mp h.cross.disjoint
  let p (x : V) := if x ∈ A then b-P.degree x else b-R.degree x
  let r (x : V) := if x ∈ A then b-R.degree x else b-P.degree x
  have localBounds (v : V) (hv : v ∈ A ∪ B) :
      P.degree v ≤ b ∧ R.degree v ≤ b ∧
        d ≤ 4*(b-P.degree v) ∧ d ≤ 4*(b-R.degree v) := by
    have deg := h.regular v
    have lo := dense v hv
    have hp := pp v hv
    have hr := rr v hv
    have hi : Q.degree v ≤ d := by
      rcases Finset.mem_union.mp hv with ha | hb
      · exact (SimpleGraph.isBipartiteWith_degree_le h.cross ha).trans h.right.le
      · exact (SimpleGraph.isBipartiteWith_degree_le' h.cross hb).trans h.left.le
    omega
  have sizes (v : V) (hv : v ∈ A ∪ B) :
      p v + r v = Q.degree v ∧ d ≤ 4*p v ∧ d ≤ 4*r v := by
    obtain ⟨hp,hr,lp,lr⟩ := localBounds v hv
    have := h.regular v
    unfold p r
    split <;> omega
  have same : (∑ v ∈ A, p v) = ∑ v ∈ B, r v := by
    have left : (∑ v ∈ A, (p v + P.degree v)) = ∑ _v ∈ A, b := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      unfold p
      rw [ite_eq_left hv,Nat.sub_add_cancel (localBounds v (Finset.mem_union_left B hv)).1]
    have right : (∑ v ∈ B, (r v + P.degree v)) = ∑ _v ∈ B, b := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      unfold r
      rw [ite_eq_right (Finset.disjoint_right.mp dis hv),
        Nat.sub_add_cancel (localBounds v (Finset.mem_union_right A hv)).1]
    rw [Finset.sum_add_distrib,Finset.sum_const,bal,h.left] at left
    rw [Finset.sum_add_distrib,Finset.sum_const,h.right] at right
    exact Nat.add_right_cancel (left.trans right.symm)
  have total : (∑ v ∈ A ∪ B, p v) = Fintype.card Q.edgeSet := by
    rw [Finset.sum_union dis,same,Nat.add_comm,← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ B, Q.degree v := Finset.sum_congr rfl
        (fun v hv => (sizes v (Finset.mem_union_right A hv)).1)
      _ = _ := (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' h.cross).trans
        SimpleGraph.edgeFinset_card
  have order : (A ∪ B).card = 2*d := by rw [Finset.card_union_of_disjoint dis,h.left,h.right,two_mul]
  obtain ⟨f,hf,load⟩ := Allocation.orient h.cross order p r total sizes
  let T := Finset.univ.filter (fun e => f e ∈ A)
  have rev : Tᶜ = Finset.univ.filter (fun e => f e ∈ B) := by
    ext e
    simp only [T,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and]
    have belongs : f e ∈ A ∪ B := by
      obtain ⟨w,hx⟩ := Sym2.mem_iff_exists.mp (hf e)
      have he := e.property
      rw [hx] at he
      exact Finset.mem_union.mpr ((h.cross.mem_of_adj (Q.mem_edgeSet.mp he)).imp And.left And.left)
    exact ⟨(Finset.mem_union.mp belongs).resolve_left,fun b => Finset.disjoint_right.mp dis b⟩
  refine ⟨T,?_⟩
  intro v
  have add := split_count T v
  have deg := h.regular v
  by_cases inside : v ∈ A ∪ B
  · obtain ⟨hp,hr,_,_⟩ := localBounds v inside
    have eq := load v inside
    rcases Finset.mem_union.mp inside with ha | hb
    · have first : edgeDegree T v = p v := (directed h.cross f hf v ha).trans eq
      unfold p at first
      rw [ite_eq_left ha] at first
      omega
    · have second : edgeDegree Tᶜ v = p v := by rw [rev,directed h.cross.symm f hf v hb,eq]
      unfold p at second
      rw [ite_eq_right (Finset.disjoint_right.mp dis hb)] at second
      omega
  · have hp := h.first.full v inside
    have hr := h.second.full v inside
    omega

theorem complete_part (cross : Q.IsBipartiteWith (↑A) (↑B)) (part : Placed A B P b c)
    (T : Finset Q.edgeSet) (fill : ∀ v, edgeDegree T v + P.degree v = b) :
    IsRegular (completedPart P T) b ∧ (completedPart P T).IsBipartite := by
  classical
  have selected (e : Sym2 V) :
      e ∈ (completedPart P T).edgeSet ↔ e ∈ P.edgeSet ∨ ∃ a ∈ T, a.val = e := by
    induction e using Sym2.ind with
    | _ x y => rfl
  have apart (e : Q.edgeSet) : e.val ∉ P.edgeSet := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      intro hp
      have a : P.Adj x y := P.mem_edgeSet.mp hp
      rcases cross.mem_of_adj (Q.mem_edgeSet.mp he) with ⟨u,v⟩ | ⟨u,v⟩
      · exact part.outside _ u _ v a
      · exact part.outside _ v _ u a.symm
  constructor
  · intro v
    let U := (T.filter fun e => v ∈ e.val).image Subtype.val
    have dis : Disjoint U (P.incidenceFinset v) := by
      apply Finset.disjoint_left.mpr
      intro e hu he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
      exact apart a (SimpleGraph.mem_incidenceFinset.mp he).1
    have eq : (completedPart P T).incidenceFinset v = U ∪ P.incidenceFinset v := by
      ext e
      rw [SimpleGraph.mem_incidenceFinset,Finset.mem_union,SimpleGraph.mem_incidenceFinset]
      change (e ∈ (completedPart P T).edgeSet ∧ v ∈ e) ↔
        e ∈ U ∨ (e ∈ P.edgeSet ∧ v ∈ e)
      rw [selected]
      constructor
      · rintro ⟨hp | ⟨a,ha,rfl⟩,hv⟩
        · exact .inr ⟨hp,hv⟩
        · exact .inl (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hv⟩,rfl⟩)
      · rintro (hu | ⟨hp,hv⟩)
        · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
          exact ⟨.inr ⟨a,(Finset.mem_filter.mp ha).1,rfl⟩,(Finset.mem_filter.mp ha).2⟩
        · exact ⟨.inl hp,hv⟩
    have size : U.card = edgeDegree T v := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← SimpleGraph.card_incidenceFinset_eq_degree,eq,Finset.card_union_of_disjoint dis,
      size,P.card_incidenceFinset_eq_degree,fill]
  · obtain ⟨C,D,_,_,_,_,_,bip⟩ := part.placement
    have h : (completedPart P T).IsBipartiteWith (↑(A ∪ C)) (↑(B ∪ D)) := by
      refine ⟨bip.disjoint,?_⟩
      rintro x y (a | ⟨e,_,eq⟩)
      · exact bip.mem_of_adj a
      have he := e.property
      rw [eq] at he
      rcases cross.mem_of_adj (Q.mem_edgeSet.mp he) with ⟨u,v⟩ | ⟨u,v⟩
      · exact .inl ⟨Finset.mem_union_left C u,Finset.mem_union_left D v⟩
      · exact .inr ⟨Finset.mem_union_left D u,Finset.mem_union_left C v⟩
    exact h.isBipartite

theorem lemma7_1_split : Lemma7_1_SplitStmt.{u} := by
  classical
  intro V _ _ A B Q P R d b c h dense
  obtain ⟨T,eq⟩ := select h dense
  obtain ⟨reg,bip⟩ := complete_part h.cross h.first T (fun v => (eq v).1)
  exact ⟨T,eq,reg,bip,complete_part h.cross h.second Tᶜ (fun v => (eq v).2)⟩

end SchauzAbsence.Split
