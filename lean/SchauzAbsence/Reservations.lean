module

public import SchauzAbsence.Slate

@[expose] public section

namespace SchauzAbsence.Reservations

open SpecGate Rows Slate UniqueColorable.Centers
open scoped Classical BigOperators

variable {E I J K R : Type} [Fintype E] [Fintype I] [Fintype J] [Fintype K] [Fintype R]

omit [Fintype E] [Fintype I] in
theorem greedy [Nonempty I] (A : Finset E) (N : E → Finset E) (colors : E → Finset I)
    (sym : ∀ e ∈ A, ∀ f ∈ A, f ∈ N e → e ∈ N f)
    (room : ∀ e ∈ A, (N e).card ≤ (colors e).card ∧ e ∈ N e) :
    ∃ g : E → I, (∀ e ∈ A, g e ∈ colors e) ∧
      ∀ e ∈ A, ∀ f ∈ A, f ∈ N e → g e = g f → e = f := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary I,by simp⟩
  | @insert e A fresh ih =>
    have sub := Finset.subset_insert e A
    obtain ⟨g,good,ok⟩ := ih (fun x h y k => sym x (sub h) y (sub k)) (fun x h => room x (sub h))
    let used := (A ∩ N e).image g
    have he : e ∈ insert e A := Finset.mem_insert_self _ _
    have lt : used.card < (colors e).card := by
      have sm : A ∩ N e ⊂ N e :=
        Finset.ssubset_iff_of_subset Finset.inter_subset_right |>.mpr
          ⟨e,(room e he).2,fun h => fresh (Finset.mem_inter.mp h).1⟩
      exact Finset.card_image_le.trans_lt ((Finset.card_lt_card sm).trans_le (room e he).1)
    obtain ⟨i,hi,free⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    let u (x) := if x = e then i else g x
    have val (x) (h : x ∈ A) : u x = g x := ite_eq_right (show x ≠ e from fun k => fresh (k ▸ h))
    have no (x) (h : x ∈ A) (k : x ∈ N e) : u e ≠ u x := by
      rw [val x h]
      unfold u
      rw [ite_eq_left rfl]
      exact fun eq => free (Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨h,k⟩,eq.symm⟩)
    refine ⟨u,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · subst x
        unfold u
        rw [ite_eq_left rfl]
        exact hi
      rw [val x h]
      exact good x h
    · intro x hx y hy k eq
      rcases Finset.mem_insert.mp hx with a | a <;> rcases Finset.mem_insert.mp hy with b | b
      · exact a.trans b.symm
      · subst x
        exact False.elim (no y b k eq)
      · subst y
        exact False.elim (no x a (sym _ hx _ he k) eq.symm)
      rw [val x a,val y b] at eq
      exact ok _ a _ b k eq

structure Choices (A : J → I → Prop) (need : R → J → Prop) where
  ticket : Option R → J → I → Prop
  allowed : ∀ r z i, ticket r z i → A z i
  same : ∀ r z i j, ticket r z i → ticket r z j → i = j
  distinct : ∀ r i z w, ticket r z i → ticket r w i → z = w
  once : ∀ z i r s, ticket r z i → ticket s z i → r = s
  first : ∀ z, ∃ i, ticket none z i
  request : ∀ r z, (∃ i, ticket (some r) z i) ↔ need r z

theorem chooseSpokes [Nonempty I] (A : J → I → Prop) (need : R → J → Prop)
    (room : ∀ z, Fintype.card J + 1 + pop (fun r => need r z) ≤ pop (A z)) :
    Nonempty (Choices A need) := by
  classical
  let active (e : Option R × J) := ∀ r, e.1 = some r → need r e.2
  let T := Finset.univ.filter active
  let dates (z : J) := insert none ((Finset.univ.filter (fun r => need r z)).image some)
  let N (e : Option R × J) :=
    ({e.1} ×ˢ (Finset.univ : Finset J)) ∪ (dates e.2 ×ˢ {e.2})
  have hit (e) (h : e ∈ T) : e.1 ∈ dates e.2 := by
    obtain ⟨r,z⟩ := e
    cases r with
    | none => exact Finset.mem_insert_self _ _
    | some r =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2 _ rfl⟩,rfl⟩)
  have iff (e f : Option R × J) (hf : f ∈ T) : f ∈ N e ↔ f.1 = e.1 ∨ f.2 = e.2 := by
    simp only [N,Finset.mem_union,Finset.mem_product,Finset.mem_singleton,Finset.mem_univ,and_true]
    exact or_congr Iff.rfl ⟨And.right,fun h => ⟨h ▸ hit f hf,h⟩⟩
  have space (e) (he : e ∈ T) :
      (N e).card ≤ (Finset.univ.filter (A e.2)).card ∧ e ∈ N e := by
    have le := Finset.card_union_le ({e.1} ×ˢ (Finset.univ : Finset J)) (dates e.2 ×ˢ {e.2})
    rw [Finset.card_product,Finset.card_product,Finset.card_singleton,Finset.card_singleton,
      Finset.card_univ,one_mul,mul_one] at le
    have bound : (dates e.2).card ≤ pop (fun r => need r e.2)+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add Finset.card_image_le le_rfl)
    refine ⟨le.trans (le_trans ?_ (room e.2)),(iff e e he).mpr (.inl rfl)⟩
    omega
  obtain ⟨g,mem,ok⟩ := greedy T N (fun e => Finset.univ.filter (A e.2))
    (fun x h y k e => (iff y x h).mpr (((iff x y k).mp e).imp Eq.symm Eq.symm)) space
  let p (r z i) := (r,z) ∈ T ∧ g (r,z) = i
  refine ⟨⟨p,fun r z i h => h.2 ▸ (Finset.mem_filter.mp (mem _ h.1)).2,
    fun _ _ _ _ h k => h.2.symm.trans k.2,?_,?_,?_,?_⟩⟩
  · intro r i z w h k
    exact congrArg Prod.snd (ok _ h.1 _ k.1 ((iff _ _ k.1).mpr (.inl rfl)) (h.2.trans k.2.symm))
  · intro z i r s h k
    exact congrArg Prod.fst (ok _ h.1 _ k.1 ((iff _ _ k.1).mpr (.inr rfl)) (h.2.trans k.2.symm))
  · intro z
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [active]⟩,rfl⟩
  · intro r z
    exact ⟨fun ⟨_,h,_⟩ => (Finset.mem_filter.mp h).2 _ rfl,fun h =>
      ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [active] using h⟩,rfl⟩⟩

namespace Choices
variable {A : J → I → Prop} {need : R → J → Prop} (D : Choices A need)

def occupied (r : Option R) (i : I) := ∃ z, D.ticket r z i
def leftOver (z : J) (i : I) := A z i ∧ ¬∃ r, D.ticket r z i

omit [Fintype J] in
theorem count (z : J) : pop (D.leftOver z) + 1 + pop (fun r => need r z) = pop (A z) := by
  let q (i) := ∃ r, D.ticket r z i
  have total : pop (D.leftOver z) + pop q = pop (A z) := by
    rw [← Rows.join (p := D.leftOver z) (q := q) (fun _ h k => h.2 k)]
    apply Rows.ext
    intro i
    have ok : q i → A z i := fun ⟨r,h⟩ => D.allowed r z i h
    change (A z i ∧ ¬q i) ∨ q i ↔ A z i
    tauto
  have size : pop q = 1 + pop (fun r => need r z) := by
    rw [show q = (fun i => ∃ r, D.ticket r z i) from rfl,
      collect (fun i r => D.ticket r z i) (fun i => D.once z i),Fintype.sum_option]
    have a (r) : pop (D.ticket r z) = if ∃ i, D.ticket r z i then 1 else 0 := one (D.same _ _)
    simp_rw [a,D.request]
    rw [ite_eq_left (D.first z),← as_sum]
  omega

omit [Fintype R] in
theorem used (r : R) : pop (D.occupied (some r)) = pop (need r) :=
  (Rows.pair (M := fun i z => D.ticket (some r) z i) (D.distinct _) (D.same _)).trans
    (Rows.ext (D.request r))

omit [Fintype R] in
theorem first_used : pop (D.occupied none) = Fintype.card J :=
  (Rows.pair (M := fun i z => D.ticket none z i) (D.distinct _) (D.same _)).trans
    ((Rows.ext (q := fun _ => True) fun z => iff_true_intro (D.first z)).trans (Rows.all J))

omit [Fintype I] in
theorem side (i : I) : pop (fun z => D.leftOver z i) + pop (fun r => D.occupied r i) =
    pop (fun z => A z i) := by
  unfold occupied
  rw [← Rows.pair (M := fun z r => D.ticket r z i) (fun z => D.once z i)
    (fun r => D.distinct r i)]
  rw [← Rows.join (p := fun z => D.leftOver z i) (q := fun z => ∃ r, D.ticket r z i) (fun _ h k => h.2 k)]
  apply Rows.ext
  intro z
  have ok : (∃ r, D.ticket r z i) → A z i := fun ⟨r,h⟩ => D.allowed r z i h
  unfold leftOver
  tauto

end Choices

end SchauzAbsence.Reservations
