module

public import SchauzAbsence.RowSplit
public import SchauzAbsence.EditLower

@[expose] public section

namespace SchauzAbsence.Slate

open SpecGate Rows
open scoped Classical BigOperators

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- One matching with edges between the two shores, from each shore
to the centers, or amongst the centers. -/
structure Round (I J : Type) [Fintype I] [Fintype J] where
  q : I → I → Prop
  u : J → I → Prop
  v : J → I → Prop
  w : J → J → Prop
  sym : ∀ i j, w i j → w j i
  a : ∀ i, pop (q i) + pop (fun j => u j i) ≤ 1
  b : ∀ i, pop (fun j => q j i) + pop (fun j => v j i) ≤ 1
  c : ∀ j, pop (u j) + pop (v j) + pop (w j) ≤ 1

noncomputable def load (R : Round I J) (i : I) := pop (R.q i) + pop (fun j => R.u j i)

def roundEdge (R : Round I J) : CenterVertices I J → CenterVertices I J → Prop
  | .inl (false,i),.inl (true,j) | .inl (true,j),.inl (false,i) => R.q i j
  | .inl (_,_),.inl (_,_) => False
  | .inl (false,i),.inr j | .inr j,.inl (false,i) => R.u j i
  | .inl (true,i),.inr j | .inr j,.inl (true,i) => R.v j i
  | .inr i,.inr j => R.w i j

theorem sym (R : Round I J) (x y) (h : roundEdge R x y) : roundEdge R y x := by
  rcases x with ⟨s,i⟩ | i <;> rcases y with ⟨t,j⟩ | j
  · cases s <;> cases t <;> exact h
  · cases s <;> exact h
  · cases t <;> exact h
  · exact R.sym _ _ h

theorem degree (R : Round I J) (x) : pop (roundEdge R x) =
    (match x with
    | .inl (false,i) => load R i
    | .inl (true,i) => pop (fun j => R.q j i) + pop (fun j => R.v j i)
    | .inr j => pop (R.u j) + pop (R.v j) + pop (R.w j)) := by
  rw [countSum]
  have prod (p : Bool × I → Prop) :
      pop p = pop (fun i => p (false,i)) + pop (fun i => p (true,i)) := by
    rw [as_sum,Fintype.sum_prod_type,Fintype.sum_bool,add_comm,as_sum,as_sum]
  rw [prod]
  have nothing : pop (fun _ : I => False) = 0 := by simp [pop]
  rcases x with ⟨s,i⟩ | j
  · cases s <;> simp only [roundEdge,nothing,zero_add,add_zero,load]
  · rfl

theorem atMost (R : Round I J) (x) : pop (roundEdge R x) ≤ 1 := by
  rw [degree]
  rcases x with ⟨s,i⟩ | j
  · cases s
    · exact R.a i
    · exact R.b i
  · exact R.c j

theorem single (R : Round I J) (x y z) (h : roundEdge R x y) (k : roundEdge R x z) : y = z :=
  Finset.card_le_one.mp (atMost R x) y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)

theorem absent (F : L → Round I J) (x : I) (h : (∑ l, load (F l) x) < Fintype.card L) :
    ∃ l, ∀ y, ¬roundEdge (F l) (.inl (false,x)) y := by
  by_contra! all
  have le (l : L) (_ : l ∈ Finset.univ) : 1 ≤ load (F l) x := by
    obtain ⟨y,hy⟩ := all l
    have hh : 0 < pop (roundEdge (F l) (.inl (false,x))) :=
      Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
    rw [degree] at hh
    exact hh
  have ge := Finset.sum_le_sum (s := Finset.univ) le
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at ge
  exact h.not_ge ge

structure Covers (F : L → Round I J) (Q : I → I → Prop) (U V : J → I → Prop) : Prop where
  q : ∀ i j, Q i j → ∃ l, (F l).q i j
  u : ∀ z i, U z i → ∃ l, (F l).u z i
  v : ∀ z i, V z i → ∃ l, (F l).v z i
  exactLoad : ∀ i, ∑ l, load (F l) i = pop (Q i) + pop (fun z => U z i)

theorem halfColor {b : ℕ} (Q : I → I → Prop) (U V : J → I → Prop)
    (a : ∀ i, pop (Q i) + pop (fun z => U z i) ≤ b)
    (c : ∀ i, pop (fun j => Q j i) + pop (fun z => V z i) ≤ b)
    (u : ∀ z, pop (U z) ≤ b) (v : ∀ z, pop (V z) ≤ b)
    (ne : ∀ z i j, U z i → ¬V z j) :
    ∃ F : Fin b → Round I J, Covers F Q U V ∧ ∀ l i j, ¬(F l).w i j := by
  classical
  let M : I ⊕ J → I ⊕ J → Prop
    | .inl i,.inl j => Q i j
    | .inl i,.inr z => U z i
    | .inr z,.inl j => V z j
    | .inr _,.inr _ => False
  have nothing : pop (fun _ : J => False) = 0 := by simp [pop]
  obtain ⟨f,lt,row,col⟩ := Rows.color (b := b) M (by
    rintro (i | z) <;> rw [countSum]
    · exact a i
    · simpa only [M,nothing,add_zero] using v z) (by
    rintro (i | z) <;> rw [countSum]
    · exact c i
    · simpa only [M,nothing,add_zero] using u z)
  let hit (l : Fin b) (x y : I ⊕ J) := M x y ∧ f x y = l.val
  have leftOne (l) (x) : pop (hit l x) ≤ 1 :=
    atMostOne (fun _ _ h k => row _ _ _ h.1 k.1 (h.2.trans k.2.symm))
  have rightOne (l) (y) : pop (fun x => hit l x y) ≤ 1 :=
    atMostOne (fun _ _ h k => col _ _ _ h.1 k.1 (h.2.trans k.2.symm))
  let F (l : Fin b) : Round I J := {
    q := fun i j => hit l (.inl i) (.inl j)
    u := fun z i => hit l (.inl i) (.inr z)
    v := fun z i => hit l (.inr z) (.inl i)
    w := fun _ _ => False, sym := fun _ _ h => h
    a := fun i => (countSum _).ge.trans (leftOne l (.inl i))
    b := fun j => (countSum _).ge.trans (rightOne l (.inl j))
    c := by
      intro z
      rw [nothing,add_zero]
      have ub := rightOne l (.inr z)
      have vb := leftOne l (.inr z)
      rw [countSum] at ub vb
      by_cases h : ∃ i, U z i
      · obtain ⟨i,hi⟩ := h
        have zero : pop (fun j => hit l (.inr z) (.inl j)) = 0 := by
          unfold pop
          exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
            rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)] at hj
            exact ne _ _ _ hi hj.2.1)
        rw [zero,add_zero]
        exact le_trans (Nat.le_add_right _ _) ub
      · have zero : pop (fun i => hit l (.inl i) (.inr z)) = 0 := by
          unfold pop
          exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
            rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)] at hi
            exact h ⟨i, hi.2.1⟩)
        rw [zero,zero_add]
        exact le_trans (Nat.le_add_right _ _) vb }
  have useEdge (x y) (h : M x y) : ∃ l, hit l x y := ⟨⟨f x y,lt _ _ h⟩,h,rfl⟩
  refine ⟨F,⟨fun i j => useEdge (.inl i) (.inl j),fun z i => useEdge (.inl i) (.inr z),
    fun z i => useEdge (.inr z) (.inl i),?_⟩,fun _ _ _ h => h⟩
  intro i
  have eq (l) : load (F l) i = pop (hit l (.inl i)) := by
    unfold load
    exact (countSum (hit l (.inl i))).symm
  simp_rw [eq]
  rw [← collect (fun y l => hit l (.inl i) y)
    (fun y l k hl hk => Fin.ext (hl.2.symm.trans hk.2))]
  have h : pop (fun y => ∃ l, hit l (.inl i) y) = pop (M (.inl i)) :=
    Rows.ext fun y => ⟨fun ⟨_,h⟩ => h.1,useEdge _ _⟩
  exact h.trans (countSum (M (.inl i)))

theorem finish {b : ℕ} (Q : I → I → Prop) (U V : J → I → Prop)
    (leftCount rightCount : I → ℕ) (side : J → Prop)
    (rows : ∀ i, pop (Q i) + pop (fun z => U z i) + leftCount i = 2*b)
    (cols : ∀ i, pop (fun j => Q j i) + pop (fun z => V z i) + rightCount i = 2*b)
    (degree : ∀ z, pop (U z) ≤ b ∧ pop (V z) ≤ b)
    (balance : (∑ z, if side z then pop (U z) else 0) + ∑ i, leftCount i =
      ∑ z, if ¬side z then pop (V z) else 0)
    (space : ∀ i, Fintype.card I + 4*(pop side + leftCount i) ≤ 4*b ∧
      Fintype.card I + 4*(pop side + rightCount i) ≤ 4*b ∧
      Fintype.card I + 4*(pop (fun z => ¬side z)) ≤ 4*b) :
    ∃ F : Bool × Fin b → Round I J, Covers F Q U V ∧ ∀ l i j, ¬(F l).w i j := by
  classical
  let P (z i) := U z i ∧ side z
  let R (z i) := V z i ∧ ¬side z
  let P' (z i) := U z i ∧ ¬side z
  let R' (z i) := V z i ∧ side z
  let a (i) := b - (pop (fun z => P z i) + leftCount i)
  let e (i) := b - pop (fun z => R z i)
  have bounds (i) :
      a i + pop (fun z => P z i) + leftCount i = b ∧
      e i + pop (fun z => R z i) = b ∧
      pop (Q i) + pop (fun z => P' z i) = b + a i ∧
      pop (fun j => Q j i) + pop (fun z => R' z i) + rightCount i = b + e i ∧
      4*a i ≥ Fintype.card I ∧ 4*(pop (Q i)-a i) ≥ Fintype.card I ∧
      4*e i ≥ Fintype.card I ∧ 4*(pop (fun j => Q j i)-e i) ≥ Fintype.card I := by
    have h := space i
    have pu : pop (fun z => P z i) ≤ pop side := mono fun _ k => k.2
    have pv : pop (fun z => R' z i) ≤ pop side := mono fun _ k => k.2
    have qu : pop (fun z => P' z i) ≤ pop (fun z => ¬side z) := mono fun _ k => k.2
    have qv : pop (fun z => R z i) ≤ pop (fun z => ¬side z) := mono fun _ k => k.2
    have x : pop (fun z => P z i) + pop (fun z => P' z i) = pop (fun z => U z i) :=
      Rows.split _ side
    have y : pop (fun z => R' z i) + pop (fun z => R z i) = pop (fun z => V z i) :=
      Rows.split _ side
    have := rows i
    have := cols i
    unfold a e
    omega
  have eq : ∑ i, a i = ∑ i, e i := by
    have l := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (bounds i).1)
    have r := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (bounds i).2.1)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← commute P] at l
    rw [Finset.sum_add_distrib,← commute R] at r
    have x (z) : pop (P z) = if side z then pop (U z) else 0 := by
      by_cases h : side z <;> simp [P,h,pop]
    have y (z) : pop (R z) = if ¬side z then pop (V z) else 0 := by
      by_cases h : side z <;> simp [R,h,pop]
    simp_rw [x] at l
    simp_rw [y] at r
    omega
  obtain ⟨T,sub,t,u⟩ := demand Q a e eq (by
    intro i
    obtain ⟨_,_,h,_,p,r,_,_⟩ := bounds i
    have s := (space i).2.2
    have le : pop (fun z => P' z i) ≤ pop (fun z => ¬side z) := mono fun _ k => k.2
    exact ⟨by omega,p,r⟩) (by
    intro i
    obtain ⟨_,_,_,h,_,_,p,r⟩ := bounds i
    have s := (space i).2.1
    have le : pop (fun z => R' z i) ≤ pop side := mono fun _ k => k.2
    exact ⟨by omega,p,r⟩)
  let T' (i j) := Q i j ∧ ¬T i j
  have part (i) : pop (T i) + pop (T' i) = pop (Q i) := by
    rw [← Rows.join (p := T i) (q := T' i) (fun _ h k => k.2 h)]
    exact Rows.ext (fun j => by unfold T'; have := sub i j; tauto)
  have opp (i) : pop (fun j => T j i) + pop (fun j => T' j i) = pop (fun j => Q j i) := by
    rw [← Rows.join (p := fun j => T j i) (q := fun j => T' j i) (fun _ h k => k.2 h)]
    exact Rows.ext (fun j => by unfold T'; have := sub j i; tauto)
  obtain ⟨F,f,noF⟩ := halfColor (b := b) T P R
    (fun i => by rw [t]; have := (bounds i).1; omega)
    (fun i => by rw [u]; exact (bounds i).2.1.le)
    (fun z => (mono fun _ h => h.1).trans (degree z).1)
    (fun z => (mono fun _ h => h.1).trans (degree z).2) (fun _ _ _ h k => k.2 h.2)
  obtain ⟨G,h,noG⟩ := halfColor (b := b) T' P' R'
    (fun i => by have := part i; have := t i; have := (bounds i).2.2.1; omega)
    (fun i => by have := opp i; have := u i; have := (bounds i).2.2.2.1; omega)
    (fun z => (mono fun _ k => k.1).trans (degree z).1)
    (fun z => (mono fun _ k => k.1).trans (degree z).2) (fun _ _ _ k l => k.2 l.2)
  let H (p : Bool × Fin b) := if p.1 then G p.2 else F p.2
  refine ⟨H,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j x
    by_cases y : T i j
    · obtain ⟨l,k⟩ := f.q i j y
      exact ⟨(false,l),k⟩
    · obtain ⟨l,k⟩ := h.q i j ⟨x,y⟩
      exact ⟨(true,l),k⟩
  · intro z i x
    by_cases y : side z
    · obtain ⟨l,k⟩ := f.u z i ⟨x,y⟩
      exact ⟨(false,l),k⟩
    · obtain ⟨l,k⟩ := h.u z i ⟨x,y⟩
      exact ⟨(true,l),k⟩
  · intro z i x
    by_cases y : side z
    · obtain ⟨l,k⟩ := h.v z i ⟨x,y⟩
      exact ⟨(true,l),k⟩
    · obtain ⟨l,k⟩ := f.v z i ⟨x,y⟩
      exact ⟨(false,l),k⟩
  · intro i
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ l, load (G l) i) + (∑ l, load (F l) i) = _
    rw [h.exactLoad,f.exactLoad]
    have x := part i
    have y : pop (fun z => P z i) + pop (fun z => P' z i) = pop (fun z => U z i) := Rows.split _ side
    omega
  · rintro ⟨s,l⟩
    cases s
    · exact noF l
    · exact noG l

end SchauzAbsence.Slate
