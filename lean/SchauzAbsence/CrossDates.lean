module

public import SchauzAbsence.Reservations

@[expose] public section

namespace SchauzAbsence.CrossDates

open SpecGate Rows Reservations UniqueColorable.Centers
open scoped Classical BigOperators

variable {I J K R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype R]

theorem original (S : System I J K) (i : I) :
    pop (S.cross i) + pop (fun z => S.active z i) = Fintype.card I ∧
    pop (fun j => S.cross j i) + pop (fun z => S.active z i) = Fintype.card I := by
  classical
  have eq (b : Bool) : pop (S.graph.Adj (.inl (b,i))) = Fintype.card I := by
    rw [← original_degree S b i,← SimpleGraph.card_neighborFinset_eq_degree]
    unfold pop
    congr 1
    ext v
    simp [UniqueColorable.Centers.original]
  have a := eq false
  have b := eq true
  have lift (p : Bool × I → Prop) :
      pop p = pop (fun j => p (true,j)) + pop (fun j => p (false,j)) := by
    rw [as_sum,Fintype.sum_prod_type,Fintype.sum_bool,as_sum,as_sum]
  rw [countSum,lift] at a b
  have no (s : Bool) : pop (fun j => S.graph.Adj (.inl (s,i)) (.inl (s,j))) = 0 := by
    cases s <;> change pop (fun _ : I => False) = 0 <;> simp [pop]
  rw [no,add_zero] at a
  rw [no,zero_add] at b
  exact ⟨a,b⟩

structure Matching (Q : I → I → Prop) (A B : I → Prop) where
  e : I → I → Prop
  sub : ∀ i j, e i j → Q i j
  row : ∀ i j k, e i j → e i k → j = k
  col : ∀ j i k, e i j → e k j → i = k
  left : ∀ i, (∃ j, e i j) ↔ ¬A i
  right : ∀ j, (∃ i, e i j) ↔ ¬B j

theorem dense {h : ℕ} (Q : I → I → Prop) (A B : I → Prop)
    (rows : ∀ i, Fintype.card I ≤ pop (Q i) + h)
    (cols : ∀ j, Fintype.card I ≤ pop (fun i => Q i j) + h)
    (eq : pop A = pop B) (room : 2*h + pop A ≤ Fintype.card I) :
    Nonempty (Matching Q A B) := by
  classical
  let L := Finset.univ.filter (fun i => ¬A i)
  let U := Finset.univ.filter (fun j => ¬B j)
  have sizes : L.card = U.card := by
    have a := Rows.compl A
    have b := Rows.compl B
    have hL : L.card = pop (fun i => ¬A i) := by unfold L pop; congr 1; ext; simp
    have hU : U.card = pop (fun j => ¬B j) := by unfold U pop; congr 1; ext; simp
    rw [hL, hU]
    omega
  have le (p q : I → Prop) (hp : pop p = pop A)
      (hq : Fintype.card I ≤ pop q + h) :
      (Finset.univ.filter (fun i => ¬p i)).card ≤
        2*((Finset.univ.filter (fun i => ¬p i)).filter q).card := by
    have same : (Finset.univ.filter (fun i => ¬p i)).filter q =
        Finset.univ.filter (fun i => q i ∧ ¬p i) := by ext; simp [and_comm]
    rw [same]
    have h1 : (Finset.univ.filter (fun i => ¬p i)).card = pop (fun i => ¬p i) := by
      unfold pop; congr 1; ext; simp
    have h2 : (Finset.univ.filter (fun i => q i ∧ ¬p i)).card = pop (fun i => q i ∧ ¬p i) := by
      unfold pop; congr 1; ext; simp
    rw [h1, h2]
    have := remain q p
    have := Rows.compl p
    omega
  obtain ⟨T,sub,left,right,allL,allR⟩ := Rows.hall Q L U sizes
    (fun i _ => le _ _ eq.symm (rows i)) (fun j _ => le _ _ rfl (cols j))
  exact ⟨⟨T,fun i j k => (sub i j k).2.2,left,right,fun i => by simpa [L] using allL i,
    fun j => by simpa [U] using allR j⟩⟩

structure Initial (Q : I → I → Prop) (A B : I → Prop) (M : ℕ) where
  e : I → I → Prop
  sub : ∀ i j, e i j → Q i j ∧ ¬A i ∧ ¬B j
  row : ∀ i j k, e i j → e i k → j = k
  col : ∀ j i k, e i j → e k j → i = k
  size : pop (fun i => ∃ j, e i j) = M

theorem initial (S : System I J K) (A B : I → Prop) (M : ℕ)
    (left : pop A = Fintype.card J) (right : pop B = Fintype.card J)
    (room : 3*Fintype.card J ≤ Fintype.card I) (small : M+Fintype.card J ≤ Fintype.card I) :
    Nonempty (Initial S.cross A B M) := by
  classical
  have ub (i) : pop (fun z => S.active z i) ≤ Fintype.card J := Finset.card_le_univ _
  obtain ⟨T⟩ := dense (h := Fintype.card J) S.cross A B
    (fun i => by have := (original S i).1; have := ub i; omega)
    (fun i => by have := (original S i).2; have := ub i; omega) (left.trans right.symm) (by omega)
  have bound : M ≤ pop (fun i => ¬A i) := by have := Rows.compl A; omega
  obtain ⟨D,sub,size⟩ := Finset.exists_subset_card_eq bound
  refine ⟨⟨fun i j => i ∈ D ∧ T.e i j,?_,fun _ _ _ h k => T.row _ _ _ h.2 k.2,
    fun _ _ _ h k => T.col _ _ _ h.2 k.2,?_⟩⟩
  · exact fun i j h => ⟨T.sub _ _ h.2,(T.left _).mp ⟨j,h.2⟩,(T.right _).mp ⟨i,h.2⟩⟩
  · refine Eq.trans ?_ size
    unfold pop
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun ⟨_,h,_⟩ => h
    · intro hi
      have hi' : ¬A i := by
        have hsub := sub hi
        rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)] at hsub
        exact hsub.2
      obtain ⟨j,h⟩ := (T.left i).mpr hi'
      exact ⟨j,hi,h⟩

structure Dates (Q : I → I → Prop) (A B : R → I → Prop) where
  e : R → I → I → Prop
  sub : ∀ r i j, e r i j → Q i j
  row : ∀ r i j k, e r i j → e r i k → j = k
  col : ∀ r j i k, e r i j → e r k j → i = k
  once : ∀ i j r s, e r i j → e s i j → r = s
  left : ∀ r i, (∃ j, e r i j) ↔ ¬A r i
  right : ∀ r j, (∃ i, e r i j) ↔ ¬B r j

theorem successive (Q : I → I → Prop) (A B : R → I → Prop) (h : ℕ)
    (rows : ∀ i, Fintype.card I ≤ pop (Q i)+h)
    (cols : ∀ j, Fintype.card I ≤ pop (fun i => Q i j)+h)
    (eq : ∀ r, pop (A r) = pop (B r)) (room : ∀ r, 2*(h+Fintype.card R-1)+pop (A r) ≤ Fintype.card I) :
    Nonempty (Dates Q A B) := by
  classical
  let good (T : Finset R) (F : R → I → I → Prop) :=
    (∀ r ∈ T, ∀ i j, F r i j → Q i j) ∧
    (∀ r ∈ T, ∀ i j k, F r i j → F r i k → j = k) ∧
    (∀ r ∈ T, ∀ j i k, F r i j → F r k j → i = k) ∧
    (∀ i j, ∀ r ∈ T, ∀ s ∈ T, F r i j → F s i j → r = s) ∧
    (∀ r ∈ T, ∀ i, (∃ j, F r i j) ↔ ¬A r i) ∧
    (∀ r ∈ T, ∀ j, (∃ i, F r i j) ↔ ¬B r j)
  have build (T : Finset R) : ∃ F, good T F := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ _ _ => False,by simp [good]⟩
    | @insert r T fresh ih =>
      obtain ⟨F,sub,row,col,once,left,right⟩ := ih
      let seen (i j) := ∃ s ∈ T, F s i j
      let E (i j) := Q i j ∧ ¬seen i j
      have bound (P : R → I → Prop) (single : ∀ s ∈ T, ∀ i j, P s i → P s j → i = j) :
          pop (fun i => ∃ s ∈ T, P s i) ≤ T.card := by
        let D := Finset.univ.filter (fun i => ∃ s ∈ T, P s i)
        choose f mem useP using fun i : D => (Finset.mem_filter.mp i.property).2
        have inj : Function.Injective f := by
          intro i j e
          exact Subtype.ext (single _ (mem i) _ _ (useP i) (e ▸ useP j))
        have le := Fintype.card_le_of_injective (fun i => (⟨f i,mem i⟩ : T))
          (fun i j e => inj (congrArg Subtype.val e))
        rw [Fintype.card_coe,Fintype.card_coe] at le
        exact (show pop (fun i => ∃ s ∈ T, P s i) = D.card by
          unfold D pop; congr 1; ext; simp).trans_le le
      have upper (i) : Fintype.card I ≤ pop (E i) + (h+T.card) := by
        have le : pop (seen i) ≤ T.card := bound (fun s => F s i) (fun s hs => row s hs i)
        have rem : pop (Q i) ≤ pop (E i) + pop (seen i) := remain _ _
        have := rows i
        omega
      have lower (j) : Fintype.card I ≤ pop (fun i => E i j) + (h+T.card) := by
        have le : pop (fun i => seen i j) ≤ T.card := bound (fun s i => F s i j) (fun s hs => col s hs j)
        have rem : pop (fun i => Q i j) ≤ pop (fun i => E i j) + pop (fun i => seen i j) := remain _ _
        have := cols j
        omega
      have lt := Finset.card_le_univ (insert r T)
      rw [Finset.card_insert_of_notMem fresh] at lt
      obtain ⟨D⟩ := dense E (A r) (B r) upper lower (eq r) (by have := room r; omega)
      let G (s) := if s = r then D.e else F s
      have prev (s) (hs : s ∈ T) : G s = F s := ite_eq_right (show s ≠ r from fun e => fresh (e ▸ hs))
      have now : G r = D.e := ite_eq_left rfl
      refine ⟨G,?_,?_,?_,?_,?_,?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with a | a
        · subst s; rw [now]; exact fun _ _ k => (D.sub _ _ k).1
        · rw [prev _ a]; exact sub s a
      · intro s hs
        rcases Finset.mem_insert.mp hs with a | a
        · subst s; rw [now]; exact D.row
        · rw [prev _ a]; exact row s a
      · intro s hs
        rcases Finset.mem_insert.mp hs with a | a
        · subst s; rw [now]; exact D.col
        · rw [prev _ a]; exact col s a
      · intro i j u hu v hv p q
        rcases Finset.mem_insert.mp hu with a | a <;> rcases Finset.mem_insert.mp hv with b | b
        · exact a.trans b.symm
        · subst u; rw [now] at p; rw [prev _ b] at q
          exact False.elim ((D.sub _ _ p).2 ⟨_,b,q⟩)
        · subst v; rw [now] at q; rw [prev _ a] at p
          exact False.elim ((D.sub _ _ q).2 ⟨_,a,p⟩)
        · rw [prev _ a] at p; rw [prev _ b] at q
          exact once i j _ a _ b p q
      · intro s hs
        rcases Finset.mem_insert.mp hs with a | a
        · subst s; rw [now]; exact D.left
        · rw [prev _ a]; exact left s a
      · intro s hs
        rcases Finset.mem_insert.mp hs with a | a
        · subst s; rw [now]; exact D.right
        · rw [prev _ a]; exact right s a
  obtain ⟨F,s,r,c,u,l,b⟩ := build Finset.univ
  exact ⟨⟨F,fun i => s i (Finset.mem_univ _),fun i => r i (Finset.mem_univ _),
    fun i => c i (Finset.mem_univ _),fun i j a b' => u i j a (Finset.mem_univ _) b' (Finset.mem_univ _),
    fun i => l i (Finset.mem_univ _),fun i => b i (Finset.mem_univ _)⟩⟩

end SchauzAbsence.CrossDates
