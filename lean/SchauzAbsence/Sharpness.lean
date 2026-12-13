module

public import SchauzAbsence.Split

@[expose] public section

namespace SchauzAbsence.Sharpness

open SpecGate
open scoped Classical BigOperators

variable {c : ℕ}

abbrev old (s i : Bool) (x : Fin (sharpM c)) : SharpVertex c := .inl (s,i,x)
abbrev aux (i : Bool) (x : Fin c) : SharpVertex c := .inr (i,x)

def extra (c : ℕ) (i : Bool) : Finset (SharpVertex c) := Finset.univ.image (aux i)

@[simp] theorem mem_shore (s t i : Bool) (x : Fin (sharpM c)) :
    old t i x ∈ sharpShore c s ↔ s = t := by simp [sharpShore,old]

@[simp] theorem aux_out (s i : Bool) (x : Fin c) : aux i x ∉ sharpShore c s := by
  simp [sharpShore,aux]

@[simp] theorem mem_extra (i j : Bool) (x : Fin c) : aux j x ∈ extra c i ↔ i = j := by
  simp [extra,aux]

@[simp] theorem old_out (s i j : Bool) (x : Fin (sharpM c)) : old s i x ∉ extra c j := by
  simp [extra,old]

theorem extra_count (i : Bool) : (extra c i).card = c := by
  have inj : Function.Injective (aux (c := c) i) :=
    fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
  rw [extra,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem shore_count (s : Bool) : (sharpShore c s).card = 2*sharpM c := by
  have inj : Function.Injective (fun i : Bool × Fin (sharpM c) => (Sum.inl (s,i) : SharpVertex c)) :=
    fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
  rw [sharpShore,Finset.card_image_of_injective _ inj,Finset.card_univ]
  simp

theorem old_inj (s i : Bool) : Function.Injective (old (c := c) s i) :=
  fun _ _ h => congrArg (fun p => p.2.2) (Sum.inl.inj h)

theorem degree_cross (s i : Bool) (x : Fin (sharpM c)) :
    (sharpQ c).degree (old s i x) = sharpM c + (c-1) := by
  let shift (a : Fin (c-1)) := old (!s) (!i) (sharpShift (c := c) a - x)
  let U := Finset.univ.image (old (c := c) (!s) i)
  let W := Finset.univ.image shift
  have eq : (sharpQ c).neighborFinset (old s i x) = U ∪ W := by
    ext v
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_union]
    constructor
    · intro h
      rcases v with ⟨t,j,y⟩ | z
      · obtain ⟨ne,h⟩ := h
        have ht : t = !s := by cases s <;> cases t <;> simp_all
        subst t
        by_cases hij : i = j
        · subst j
          exact .inl (Finset.mem_image_of_mem _ (Finset.mem_univ y))
        have hj : j = !i := by cases i <;> cases j <;> simp_all
        subst j
        obtain ⟨a,ha⟩ := h.resolve_left hij
        right
        exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by
          unfold shift
          exact congrArg (old (!s) (!i)) (by rw [← ha,add_sub_cancel_left])⟩
      · exact False.elim h
    · rintro (h | h)
      · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨by cases s <;> decide,.inl rfl⟩
      · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨by cases s <;> decide,.inr ⟨a,by rw [add_comm,sub_add_cancel]⟩⟩
  have dis : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp k
    have ne : (!i) = i := congrArg (fun p => p.2.1) (Sum.inl.inj e)
    cases i <;> contradiction
  have inj : Function.Injective shift := by
    intro a b e
    have sh : sharpShift (c := c) a - x = sharpShift (c := c) b - x := old_inj _ _ e
    have sh' : sharpShift (c := c) a = sharpShift (c := c) b := by
      have := congrArg (· + x) sh
      simpa only [sub_add_cancel] using this
    exact Fin.ext (by simpa [sharpShift] using congrArg Fin.val sh')
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,Finset.card_union_of_disjoint dis]
  unfold U W
  rw [Finset.card_image_of_injective _ (old_inj _ _),Finset.card_image_of_injective _ inj]
  simp

theorem degree_old (p s i : Bool) (x : Fin (sharpM c)) :
    (sharpOutside c p).degree (old s i x) = if s = sharpSide p i then c else 0 := by
  have eq : (sharpOutside c p).neighborFinset (old s i x) =
      if s = sharpSide p i then extra c i else ∅ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨t,j,y⟩ | ⟨j,y⟩
    · change False ↔ old t j y ∈ _
      split <;> simp
    · change (i = j ∧ s = sharpSide p i) ↔ aux j y ∈ _
      split <;> simp_all
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq]
  split <;> simp [extra_count]

theorem degree_aux (p i : Bool) (a : Fin c) :
    (sharpOutside c p).degree (aux i a) = sharpM c := by
  have eq : (sharpOutside c p).neighborFinset (aux i a) =
      Finset.univ.image (old (c := c) (sharpSide p i) i) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with ⟨t,j,y⟩ | ⟨j,y⟩
    · change (j = i ∧ t = sharpSide p j) ↔ _
      constructor
      · rintro ⟨rfl,rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
      · intro h
        obtain ⟨w,_,e⟩ := Finset.mem_image.mp h
        have es := Sum.inl.inj e
        obtain ⟨rfl,eq⟩ := Prod.mk.inj es
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨rfl,rfl⟩
    · change False ↔ _
      simp [old]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,Finset.card_image_of_injective _ (old_inj _ _),
    Finset.card_univ,Fintype.card_fin]

theorem placed (p : Bool) :
    Placed (sharpShore c false) (sharpShore c true) (sharpOutside c p) (sharpM c) c := by
  refine ⟨?_,?_,extra c (!p),extra c p,extra_count _,extra_count _,?_,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨⟨i,u⟩,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨j,v⟩,_,rfl⟩ := Finset.mem_image.mp hy
    exact id
  · rintro (⟨s,i,x⟩ | ⟨i,x⟩) h
    · change old s i x ∉ _ at h
      cases s <;> simp at h
    · exact degree_aux p i x
  · apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact old_out _ _ _ _ k
  · apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact old_out _ _ _ _ k
  · apply Finset.eq_univ_of_forall
    rintro (⟨s,i,x⟩ | ⟨j,y⟩)
    · change old s i x ∈ _
      cases s <;> simp
    · change aux j y ∈ _
      cases p <;> cases j <;> simp
  · constructor
    · apply Finset.disjoint_coe.mpr
      apply Finset.disjoint_left.mpr
      rintro (⟨s,i,x⟩ | ⟨j,y⟩)
      · change old s i x ∈ _ → old s i x ∉ _
        cases s <;> simp
      · change aux j y ∈ _ → aux j y ∉ _
        cases p <;> cases j <;> simp
    · rintro (⟨s,i,x⟩ | ⟨i,x⟩) (⟨t,j,y⟩ | ⟨j,y⟩) h
      · exact False.elim h
      · have ij : i = j := h.1
        have side : s = sharpSide p i := h.2
        subst j
        subst s
        cases i <;> cases p <;> simp [sharpShore,extra,aux,sharpSide]
      · have ij : j = i := h.1
        have side : t = sharpSide p j := h.2
        subst i
        subst t
        cases j <;> cases p <;> simp [sharpShore,extra,aux,sharpSide]
      · exact False.elim h

theorem setup (hc : 1 ≤ c) : SplitInput (sharpShore c false) (sharpShore c true)
    (sharpQ c) (sharpOutside c false) (sharpOutside c true) (2*sharpM c) (sharpM c) c := by
  refine ⟨shore_count _,shore_count _,?_,placed _,placed _,?_,?_⟩
  · constructor
    · apply Finset.disjoint_coe.mpr
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨⟨i,u⟩,_,rfl⟩ := Finset.mem_image.mp hx
      exact Bool.false_ne_true ((mem_shore _ _ _ _).mp hy).symm
    · rintro (⟨s,i,x⟩ | a) (⟨t,j,y⟩ | b) h
      · have ne : s ≠ t := h.1
        cases s <;> cases t <;> first | contradiction | simp [sharpShore]
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
  · rintro (⟨s,i,x⟩ | ⟨i,x⟩) (⟨t,j,y⟩ | ⟨j,y⟩) h k
    · exact h
    · have eq : i = !i := h.2.symm.trans k.2
      cases i <;> contradiction
    · have eq : j = !j := h.2.symm.trans k.2
      cases j <;> contradiction
    · exact h
  · rintro (⟨s,i,x⟩ | ⟨i,x⟩)
    · change (sharpQ c).degree (old s i x) + (sharpOutside c false).degree (old s i x) +
        (sharpOutside c true).degree (old s i x) = _
      rw [degree_cross,degree_old,degree_old]
      cases s <;> cases i <;> simp [sharpSide,sharpM] <;> omega
    · have zero : (sharpQ c).degree (aux i x) = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y h
        exact ((sharpQ c).mem_neighborFinset _ _).mp h
      change (sharpQ c).degree (aux i x) + (sharpOutside c false).degree (aux i x) +
        (sharpOutside c true).degree (aux i x) = _
      rw [zero,degree_aux,degree_aux,zero_add,two_mul]

def pair (x y : Fin (sharpM c)) : (sharpQ c).edgeSet :=
  ⟨s(old false false x,old true false y),(sharpQ c).mem_edgeSet.mpr ⟨by decide,.inl rfl⟩⟩

theorem obstruction (hc : 1 ≤ c) :
    ¬SplitCompletion (sharpQ c) (sharpOutside c false) (sharpOutside c true) (sharpM c) := by
  classical
  rintro ⟨T,full⟩
  let E := (Finset.univ : Finset (Fin (sharpM c) × Fin (sharpM c)))
  let F (p : Fin (sharpM c) × Fin (sharpM c)) := pair p.1 p.2
  have inj : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    have eq : s(old false false x,old true false y) = s(old false false u,old true false v) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp eq with ⟨p,q⟩ | ⟨p,_⟩
    · exact Prod.ext (old_inj _ _ p) (old_inj _ _ q)
    · cases p
  have left (x : Fin (sharpM c)) : edgeDegree T (old false false x) = sharpM c-c := by
    have h := (full (old false false x)).1
    rw [degree_old,ite_eq_left (by rfl)] at h
    omega
  have right (x : Fin (sharpM c)) : edgeDegree (Finset.univ \ T) (old true false x) = sharpM c-c := by
    have h := (full (old true false x)).2
    rw [Finset.compl_eq_univ_sdiff] at h
    rw [degree_old,ite_eq_left (by rfl)] at h
    omega
  have block (p : Finset (Fin (sharpM c) × Fin (sharpM c))) (s : Bool)
      (index : Fin (sharpM c) × Fin (sharpM c) → Fin (sharpM c))
      (U : Finset (sharpQ c).edgeSet) (mem : ∀ a ∈ p, F a ∈ U)
      (endpoint : ∀ a, old s false (index a) ∈ (F a).val)
      (size : ∀ x, edgeDegree U (old s false x) = sharpM c-c) :
      p.card ≤ sharpM c*(sharpM c-c) := by
    calc
      p.card = ∑ x, (p.filter (fun a => index a = x)).card :=
        Finset.card_eq_sum_card_fiberwise (f := index) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _x : Fin (sharpM c), (sharpM c-c) := by
        refine Finset.sum_le_sum ?_
        intro x _
        rw [← size x,edgeDegree]
        apply Finset.card_le_card_of_injOn F _ inj.injOn
        intro a ha
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨mem a hp,he ▸ endpoint a⟩
      _ = _ := by simp
  have l := block (E.filter (fun p => F p ∈ T)) false Prod.fst T
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ => Sym2.mem_mk_left _ _) left
  have r := block (E.filter (fun p => F p ∉ T)) true Prod.snd (Finset.univ \ T)
    (fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩) (fun _ => Sym2.mem_mk_right _ _) right
  have sum := Finset.card_filter_add_card_filter_not (s := E) (fun p => F p ∈ T)
  have eq : E.card = sharpM c * sharpM c := by simp [E]
  have lt : (sharpM c-c)+(sharpM c-c) < sharpM c := by unfold sharpM; omega
  have pos : 0 < sharpM c := by unfold sharpM; omega
  have bad := Nat.mul_lt_mul_of_pos_left lt pos
  rw [Nat.mul_add] at bad
  omega

theorem lemma7_1_sharpness : Lemma7_1_SharpnessStmt := by
  intro c hc
  have eq : 2*c-1 = sharpM c := by unfold sharpM; omega
  dsimp only
  rw [eq]
  refine ⟨setup hc,?_,obstruction hc⟩
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp h
    have := degree_cross (c := c) false i x
    exact this.trans (by omega)
  · obtain ⟨⟨i,x⟩,_,rfl⟩ := Finset.mem_image.mp h
    have := degree_cross (c := c) true i x
    exact this.trans (by omega)

end SchauzAbsence.Sharpness
