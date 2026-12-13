module

public import SchauzAbsence.Rounding

@[expose] public section

namespace SchauzAbsence.Rows

open SpecGate
open scoped Classical BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def pop (p : I → Prop) := (Finset.univ.filter p).card

theorem as_sum (p : I → Prop) : pop p = ∑ i, if p i then 1 else 0 := by
  rw [pop,Finset.card_filter]

theorem all (I : Type*) [Fintype I] : pop (fun _ : I => True) = Fintype.card I := by
  simp [pop]

theorem ext {p q : I → Prop} (eq : ∀ i, p i ↔ q i) : pop p = pop q :=
  congrArg pop (funext fun i => propext (eq i))

theorem mono {p q : I → Prop} (sub : ∀ i, p i → q i) : pop p ≤ pop q :=
  Finset.card_le_card (fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub i (Finset.mem_filter.mp h).2⟩)

theorem join {p q : I → Prop} (dis : ∀ i, p i → ¬q i) :
    pop (fun i => p i ∨ q i) = pop p + pop q := by
  rw [as_sum,as_sum,as_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have := dis i
  split_ifs <;> grind

theorem split (p q : I → Prop) :
    pop (fun i => p i ∧ q i) + pop (fun i => p i ∧ ¬q i) = pop p := by
  rw [← join (p := fun i => p i ∧ q i) (q := fun i => p i ∧ ¬q i) (fun _ a b => b.2 a.2)]
  exact ext (fun _ => by tauto)

theorem compl (p : I → Prop) : pop p + pop (fun i => ¬p i) = Fintype.card I := by
  rw [← join (p := p) (q := fun i => ¬p i) (fun _ a b => b a),← all I]
  exact ext (fun _ => by tauto)

theorem countSum (p : I ⊕ J → Prop) :
    pop p = pop (fun i => p (.inl i)) + pop (fun j => p (.inr j)) := by
  rw [as_sum,Fintype.sum_sum_type,as_sum,as_sum]

theorem commute (M : I → J → Prop) :
    (∑ i, pop (M i)) = ∑ j, pop (fun i => M i j) := by
  simp_rw [as_sum]
  rw [Finset.sum_comm]

theorem atMostOne {p : I → Prop} (single : ∀ a b, p a → p b → a = b) : pop p ≤ 1 :=
  Finset.card_le_one.mpr (fun a ha b hb => single a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

theorem one {p : I → Prop} (single : ∀ a b, p a → p b → a = b) :
    pop p = if ∃ a, p a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a,ha⟩ := h
    exact (atMostOne single).antisymm (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩)
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a k =>
    h ⟨a,(Finset.mem_filter.mp k).2⟩)

theorem collect (M : I → J → Prop) (single : ∀ i j k, M i j → M i k → j = k) :
    pop (fun i => ∃ j, M i j) = ∑ j, pop (fun i => M i j) := by
  rw [← commute,as_sum]
  exact Finset.sum_congr rfl (fun i _ => by convert (one (single i)).symm)

theorem pair {M : I → J → Prop} (f : ∀ i j k, M i j → M i k → j = k)
    (g : ∀ j i k, M i j → M k j → i = k) :
    pop (fun i => ∃ j, M i j) = pop (fun j => ∃ i, M i j) := by
  rw [collect M f,collect (fun j i => M i j) g,commute]

theorem remain (p q : I → Prop) : pop p ≤ pop (fun i => p i ∧ ¬q i) + pop q := by
  have h := split p q
  have le : pop (fun i => p i ∧ q i) ≤ pop q := mono fun _ a => a.2
  omega

def graph (M : I → J → Prop) : SimpleGraph (I ⊕ J) where
  Adj
    | .inl i,.inr j | .inr j,.inl i => M i j
    | _,_ => False
  symm.symm u v h := by cases u <;> cases v <;> exact h
  loopless.irrefl u := by cases u <;> exact id

omit [Fintype I] [Fintype J] in
theorem bip (M : I → J → Prop) : (graph M).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => v.elim (fun _ => 0) (fun _ => 1)) ?_⟩
  rintro (i | j) (i' | j') h
  · exact False.elim h
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · exact False.elim h

theorem left (M : I → J → Prop) (i : I) : (graph M).degree (.inl i) = pop (M i) := by
  classical
  have eq : (graph M).neighborFinset (.inl i) = (Finset.univ.filter (M i)).image Sum.inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [graph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,Finset.card_image_of_injective _ Sum.inr_injective,pop]

theorem right (M : I → J → Prop) (j : J) :
    (graph M).degree (.inr j) = pop (fun i => M i j) := by
  classical
  have eq : (graph M).neighborFinset (.inr j) = (Finset.univ.filter (fun i => M i j)).image Sum.inl := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v <;> simp [graph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,Finset.card_image_of_injective _ Sum.inl_injective,pop]

def pick (M : I → J → Prop) (T : Finset (graph M).edgeSet) (i : I) (j : J) :=
  ∃ e ∈ T, e.val = s(Sum.inl i,Sum.inr j)

theorem picked (M : I → J → Prop) (T : Finset (graph M).edgeSet) :
    (∀ i j, pick M T i j → M i j) ∧
    (∀ i, pop (pick M T i) = edgeDegree T (.inl i)) ∧
    (∀ j, pop (fun i => pick M T i j) = edgeDegree T (.inr j)) := by
  classical
  constructor
  · rintro i j ⟨e,_,he⟩
    have h := e.property
    rw [he] at h
    exact (graph M).mem_edgeSet.mp h
  constructor
  · intro i
    let f (j : J) := s((Sum.inl i : I ⊕ J),Sum.inr j)
    have eq : (Finset.univ.filter (pick M T i)).image f =
        (T.filter (fun e => Sum.inl i ∈ e.val)).image Subtype.val := by
      ext e
      constructor
      · intro he
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨a,ha,eq⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by rw [eq]; exact Sym2.mem_mk_left _ _⟩,eq⟩
      · intro he
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp ha).2
        have h := a.property
        rw [hv] at h
        cases v with
        | inl k => exact False.elim ((graph M).mem_edgeSet.mp h)
        | inr j => exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            a,(Finset.mem_filter.mp ha).1,hv⟩,hv.symm⟩
    have inj : Function.Injective f := by
      intro x y h
      rcases Sym2.eq_iff.mp h with a | a
      · exact Sum.inr.inj a.2
      · cases a.1
    exact (Finset.card_image_of_injective _ inj).symm.trans ((congrArg Finset.card eq).trans
      (Finset.card_image_of_injective _ Subtype.val_injective))
  · intro j
    let f (i : I) := s((Sum.inl i : I ⊕ J),Sum.inr j)
    have eq : (Finset.univ.filter (fun i => pick M T i j)).image f =
        (T.filter (fun e => Sum.inr j ∈ e.val)).image Subtype.val := by
      ext e
      constructor
      · intro he
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨a,ha,eq⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by rw [eq]; exact Sym2.mem_mk_right _ _⟩,eq⟩
      · intro he
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
        obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp ha).2
        have h := a.property
        rw [hv] at h
        cases v with
        | inr k => exact False.elim ((graph M).mem_edgeSet.mp h)
        | inl i =>
          have k : a.val = s(Sum.inl i,Sum.inr j) := hv.trans Sym2.eq_swap
          exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,
            (Finset.mem_filter.mp ha).1,k⟩,k.symm⟩
    have inj : Function.Injective f := by
      intro x y h
      rcases Sym2.eq_iff.mp h with a | a
      · exact Sum.inl.inj a.1
      · cases a.1
    exact (Finset.card_image_of_injective _ inj).symm.trans ((congrArg Finset.card eq).trans
      (Finset.card_image_of_injective _ Subtype.val_injective))

theorem halve (M : I → J → Prop) (evenL : ∀ i, Even (pop (M i)))
    (evenR : ∀ j, Even (pop (fun i => M i j))) :
    ∃ T : I → J → Prop, (∀ i j, T i j → M i j) ∧
      (∀ i, 2*pop (T i) = pop (M i)) ∧ (∀ j, 2*pop (fun i => T i j) = pop (fun i => M i j)) := by
  classical
  obtain ⟨T,near⟩ := Rounding.proportional (d := 2) (t := 1) (by decide) (by decide) _ (bip M)
  obtain ⟨sub,a,b⟩ := picked M T
  refine ⟨pick M T,sub,?_,?_⟩
  · intro i
    have h := near (Sum.inl i)
    rw [left] at h
    rw [a]
    obtain ⟨k,hk⟩ := evenL i
    omega
  · intro j
    have h := near (Sum.inr j)
    rw [right] at h
    rw [b]
    obtain ⟨k,hk⟩ := evenR j
    omega

end SchauzAbsence.Rows
