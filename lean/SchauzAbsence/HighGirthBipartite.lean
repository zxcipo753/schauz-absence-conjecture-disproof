module

public import SchauzAbsence.SpecGate
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.HighGirthBipartite

open SchauzAbsence.SpecGate
open scoped BigOperators

abbrev Word (d p : ℕ) := {w : List (Fin d) // w.length < p}

instance wordFintype (d p : ℕ) : Fintype (Word d p) :=
  Fintype.ofSurjective (fun a : Σ n : Fin p, Fin n.val → Fin d =>
    (⟨List.ofFn a.2, by simp⟩ : Word d p)) (by
    intro w
    exact ⟨⟨⟨w.val.length,w.property⟩,w.val.get⟩, Subtype.ext (List.ofFn_get _)⟩)

abbrev Series (d p : ℕ) := Word d p → ZMod p
abbrev EndRing (d p : ℕ) := Module.End (ZMod p) (Series d p)

variable {d p : ℕ}

def pref (w : Word d p) (k : ℕ) : Word d p :=
  ⟨w.val.take k, (List.length_take_le' _ _).trans_lt w.property⟩

def suff (w : Word d p) (k : ℕ) : Word d p :=
  ⟨w.val.drop k, by rw [List.length_drop]; exact (Nat.sub_le _ _).trans_lt w.property⟩

/-- The coefficient of w in the product includes each cut of w exactly once. -/
def convolution (a b : Series d p) (w : Word d p) : ZMod p :=
  ∑ k : Fin (w.val.length + 1), a (pref w k.val) * b (suff w k.val)

/-- The left regular representation retains the coefficient of every word of length < p. -/
def leftMul (a : Series d p) : EndRing d p where
  toFun := convolution a
  map_add' b c := by
    funext w
    change (∑ k : Fin (w.val.length + 1),
      a (pref w k.val) * (b (suff w k.val) + c (suff w k.val))) =
      (∑ k : Fin (w.val.length + 1), a (pref w k.val) * b (suff w k.val)) +
      ∑ k : Fin (w.val.length + 1), a (pref w k.val) * c (suff w k.val)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' r b := by
    funext w
    change (∑ k : Fin (w.val.length + 1), a (pref w k.val) * (r * b (suff w k.val))) =
      r * ∑ k : Fin (w.val.length + 1), a (pref w k.val) * b (suff w k.val)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

def orderAtLeast (k : ℕ) (a : Series d p) : Prop := ∀ w, w.val.length < k → a w = 0

theorem raises {a b : Series d p} {k : ℕ} (ha : orderAtLeast 1 a)
    (hb : orderAtLeast k b) : orderAtLeast (k + 1) (convolution a b) := by
  intro w hw
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.val = 0
  · rw [ha (pref w i.val) (by simp [pref, hi]), zero_mul]
  · have short : (suff w i.val).val.length < k := by
      change (w.val.drop i.val).length < k
      rw [List.length_drop]
      have bound := i.isLt
      omega
    rw [hb (suff w i.val) short, mul_zero]

theorem augmentation_nilpotent {a : Series d p} (ha : orderAtLeast 1 a) : leftMul a ^ p = 0 := by
  have order (k : ℕ) (b : Series d p) : orderAtLeast k ((leftMul a ^ k) b) := by
    induction k with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ k ih =>
      rw [pow_succ']
      exact raises ha ih
  apply LinearMap.ext
  intro b
  funext w
  exact order p b w w.property

theorem augmentation_neg_pow_zero {a : Series d p} (ha : orderAtLeast 1 a) :
    (-leftMul a) ^ p = 0 :=
  calc
    (-leftMul a) ^ p = (-1 : EndRing d p) ^ p * leftMul a ^ p := neg_pow (leftMul a) p
    _ = 0 := by rw [augmentation_nilpotent ha, mul_zero]

/-- The finite geometric series gives the inverse of each element of 1 + I. -/
noncomputable def onePlus (a : Series d p) (ha : orderAtLeast 1 a) : (EndRing d p)ˣ :=
  { val := 1 + leftMul a
    inv := ∑ j ∈ Finset.range p, (-leftMul a)^j
    val_inv := by
      simpa only [sub_neg_eq_add, augmentation_neg_pow_zero ha, sub_zero] using mul_neg_geom_sum (-leftMul a) p
    inv_val := by
      simpa only [sub_neg_eq_add, augmentation_neg_pow_zero ha, sub_zero] using geom_sum_mul_neg (-leftMul a) p }

@[simp] theorem onePlus_val (a : Series d p) (ha : orderAtLeast 1 a) :
    (onePlus a ha : EndRing d p) = 1 + leftMul a := rfl

def letter (i : Fin d) : Series d p := fun w => if w.val = [i] then 1 else 0

theorem letter_positive (i : Fin d) : orderAtLeast 1 (letter (p := p) i) := by
  intro w hw
  apply ite_eq_right
  intro eq
  simp [eq] at hw

noncomputable def generator (p : ℕ) (i : Fin d) : (EndRing d p)ˣ :=
  onePlus (letter i) (letter_positive i)

private theorem letter_empty (i : Fin d) (f : Series d p) (h : 0 < p) :
    convolution (letter i) f ⟨[],h⟩ = 0 := by
  simp [convolution, letter, pref]

private theorem letter_cons (i j : Fin d) (t : List (Fin d)) (h : (j::t).length < p) (f : Series d p) :
    convolution (letter i) f ⟨j::t,h⟩ =
      if j = i then f ⟨t, by have ht := h; simp only [List.length_cons] at ht; omega⟩ else 0 := by
  let w : Word d p := ⟨j::t,h⟩
  let k : Fin (w.val.length+1) := ⟨1, by simp [w]⟩
  change (∑ n : Fin (w.val.length+1), letter i (pref w n.val) * f (suff w n.val)) = _
  rw [Finset.sum_eq_single k]
  · by_cases hj : j = i <;> simp [k, w, letter, pref, suff, hj]
  · intro n _ hnk
    have hn : n.val ≠ 1 := fun hn => hnk (Fin.ext hn)
    have hlen : n.val ≤ w.val.length := by have := n.isLt; omega
    have nz : (pref w n.val).val ≠ [i] := by
      intro eq
      have hh := congrArg List.length eq
      simp only [pref, List.length_take_of_le hlen, List.length_singleton] at hh
      exact hn hh
    simp [letter, nz]
  · simp

abbrev act (g : (EndRing d p)ˣ) (f : Series d p) := (g : EndRing d p) f

private theorem action_cons (i j : Fin d) (t : List (Fin d)) (h : (j::t).length < p) (f : Series d p) :
    act (generator p i) f ⟨j::t,h⟩ =
      f ⟨j::t,h⟩ + (if j = i then f ⟨t, by have ht := h; simp only [List.length_cons] at ht; omega⟩ else 0) := by
  simp only [act, generator, onePlus_val, LinearMap.add_apply, Module.End.one_apply]
  exact congrArg (_ + ·) (letter_cons i j t h f)

private theorem action_empty (i : Fin d) (f : Series d p) (h : 0 < p) :
    act (generator p i) f ⟨[],h⟩ = f ⟨[],h⟩ := by
  simp only [act, generator, onePlus_val, LinearMap.add_apply, Module.End.one_apply]
  change _ + convolution (letter i) f ⟨[],h⟩ = _
  rw [letter_empty, add_zero]

/-- Two consecutive coordinate functionals in a run-free target word form a
two-dimensional unipotent action, including for negative exponents. -/
private theorem coordinate_zpow (g : (EndRing d p)ˣ) (A B : Series d p → ZMod p)
    (advance : ∀ f, A (act g f) = A f + B f) (fixed : ∀ f, B (act g f) = B f)
    (z : ℤ) (f : Series d p) :
    A (act (g^z) f) = A f + (z : ZMod p)*B f ∧ B (act (g^z) f) = B f := by
  let F (n : ℤ) := act (g^n) f
  have stepAt (n : ℤ) : F (n+1) = act g (F n) :=
    congrArg (fun a : (EndRing d p)ˣ => act a f)
      ((congrArg (fun z : ℤ => g ^ z) (add_comm n 1)).trans (zpow_one_add g n))
  change A (F z) = _ ∧ B (F z) = _
  refine Int.inductionOn' z 0 ?_ ?_ ?_
  · simp [F, act]
  · intro n _ ih
    rw [stepAt, advance, fixed, ih.1, ih.2, Int.cast_add, Int.cast_one]
    constructor
    · ring
    · rfl
  · intro n _ ih
    have step : F n = act g (F (n-1)) := by simpa using stepAt (n-1)
    have aa := ih.1
    have bb := ih.2
    rw [step, advance] at aa
    rw [step, fixed] at bb
    rw [bb] at aa
    refine ⟨?_,bb⟩
    calc
      A (F (n-1)) = (A (F (n-1)) + B f) - B f := by abel
      _ = A f + ((n-1 : ℤ) : ZMod p)*B f := by rw [aa, Int.cast_sub, Int.cast_one]; ring

def separated {α : Type*} : List α → Prop
  | [] => True
  | i :: t => (∀ j s, t = j::s → i ≠ j) ∧ separated t

private theorem pow_cons (i j : Fin d) (t : List (Fin d)) (h : (j::t).length < p)
    (hs : separated (j::t)) (z : ℤ) (f : Series d p) :
    act ((generator p i)^z) f ⟨j::t,h⟩ = f ⟨j::t,h⟩ +
      (z : ZMod p) * (if j = i then f ⟨t, by have ht := h; simp only [List.length_cons] at ht; omega⟩ else 0) := by
  let A : Series d p → ZMod p := fun x => x ⟨j::t,h⟩
  let B : Series d p → ZMod p := fun x => if j = i then x ⟨t,by have ht := h; simp only [List.length_cons] at ht; omega⟩ else 0
  refine (coordinate_zpow (generator p i) A B (action_cons i j t h) ?_ z f).1
  intro x
  by_cases hij : j = i
  · subst i
    cases t with
    | nil => simpa [B] using action_empty j x (by simp only [List.length_cons,List.length_nil] at h; omega)
    | cons k t =>
      have neq : k ≠ j := (hs.1 k t rfl).symm
      simpa [B, neq] using action_cons j k t (by simp only [List.length_cons] at h ⊢; omega) x
  · simp [B,hij]

def identitySeries : Series d p := fun w => if w.val = [] then 1 else 0

/-- Products of p possibly different elements of the augmentation ideal vanish. -/
theorem ideal_product_zero (l : List (Series d p)) (positive : ∀ a ∈ l, orderAtLeast 1 a)
    (long : p ≤ l.length) : l.foldr convolution identitySeries = 0 := by
  have levels (factors : List (Series d p)) (h : ∀ a ∈ factors, orderAtLeast 1 a) :
      orderAtLeast factors.length (factors.foldr convolution identitySeries) := by
    induction factors with
    | nil => exact fun _ impossible => (Nat.not_lt_zero _ impossible).elim
    | cons a t ih =>
      exact raises (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
  funext w
  exact levels l positive w (w.property.trans_le long)

abbrev FirstCuts (w : Word d p) :=
  Σ k : Fin (w.val.length+1), Fin ((pref w k.val).val.length+1)

abbrev LastCuts (w : Word d p) :=
  Σ i : Fin (w.val.length+1), Fin ((suff w i.val).val.length+1)

theorem pref_length (w : Word d p) (k : Fin (w.val.length+1)) :
    (pref w k.val).val.length = k.val := List.length_take_of_le (by have := k.isLt; omega)

theorem suff_length (w : Word d p) (i : Fin (w.val.length+1)) :
    (suff w i.val).val.length = w.val.length - i.val := List.length_drop

theorem eq_of_cut_values {n : ℕ} {size : Fin n → ℕ} {x y : Σ i : Fin n, Fin (size i)}
    (outer : x.1.val = y.1.val) (inner : x.2.val = y.2.val) : x = y := by
  have first : x.1 = y.1 := Fin.ext outer
  exact Sigma.ext first ((Fin.heq_ext_iff (congrArg size first)).mpr inner)

def recut (w : Word d p) : FirstCuts w ≃ LastCuts w where
  toFun t :=
    let i : Fin (w.val.length + 1) := ⟨t.2.val, by
      have hi := t.2.isLt
      have hk := t.1.isLt
      have len := pref_length w t.1
      omega⟩
    ⟨i, ⟨t.1.val - t.2.val, by
      have len := suff_length w i
      have val : i.val = t.2.val := rfl
      have hk := t.1.isLt
      omega⟩⟩
  invFun t :=
    let k : Fin (w.val.length + 1) := ⟨t.1.val + t.2.val, by
      have hj := t.2.isLt
      have hi := t.1.isLt
      have len := suff_length w t.1
      omega⟩
    ⟨k, ⟨t.1.val, by
      rw [pref_length]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv := by
    rintro ⟨k, i⟩
    apply eq_of_cut_values
    · change i.val + (k.val - i.val) = k.val
      have hi := i.isLt
      have len := pref_length w k
      exact Nat.add_sub_of_le (by omega)
    · rfl
  right_inv := by
    rintro ⟨i, j⟩
    apply eq_of_cut_values
    · rfl
    · change (i.val + j.val) - i.val = j.val
      omega

/-- The same pair of cuts describes a word as three consecutive pieces,
irrespective of the parenthesization of its Cauchy product. -/
theorem convolution_assoc (a b c : Series d p) :
    convolution (convolution a b) c = convolution a (convolution b c) := by
  funext w
  let l (t : FirstCuts w) := a (pref (pref w t.1.val) t.2.val) *
    b (suff (pref w t.1.val) t.2.val) * c (suff w t.1.val)
  let r (t : LastCuts w) := a (pref w t.1.val) *
    (b (pref (suff w t.1.val) t.2.val) * c (suff (suff w t.1.val) t.2.val))
  have each (t : FirstCuts w) : l t = r (recut w t) := by
    rcases t with ⟨k,i⟩
    have il := i.isLt
    have len := pref_length w k
    have ik : i.val ≤ k.val := by omega
    have eq₁ : pref (pref w k.val) i.val = pref w i.val :=
      Subtype.ext (by
        change (w.val.take k.val).take i.val = w.val.take i.val
        rw [List.take_take, Nat.min_eq_left ik])
    have eq₂ : suff (pref w k.val) i.val = pref (suff w i.val) (k.val-i.val) :=
      Subtype.ext List.drop_take
    have eq₃ : suff (suff w i.val) (k.val-i.val) = suff w k.val :=
      Subtype.ext (by
        change (w.val.drop i.val).drop (k.val - i.val) = w.val.drop k.val
        rw [List.drop_drop, Nat.add_sub_of_le ik])
    change a (pref (pref w k.val) i.val) * b (suff (pref w k.val) i.val) * c (suff w k.val) =
      a (pref w i.val) * (b (pref (suff w i.val) (k.val - i.val)) *
        c (suff (suff w i.val) (k.val - i.val)))
    rw [eq₁, eq₂, eq₃, mul_assoc]
  calc
    convolution (convolution a b) c w = ∑ t : FirstCuts w, l t := by
      rw [Fintype.sum_sigma]
      simp only [l, convolution, Finset.sum_mul]
    _ = ∑ t : LastCuts w, r t := Fintype.sum_equiv (recut w) l r each
    _ = convolution a (convolution b c) w := by
      rw [Fintype.sum_sigma]
      simp only [r, convolution, Finset.mul_sum]

theorem convolution_one_left (a : Series d p) : convolution identitySeries a = a := by
  funext w
  unfold convolution
  rw [Finset.sum_eq_single (0 : Fin (w.val.length+1))]
  · simp [identitySeries,pref,suff]
  · intro i _ ne
    have len := pref_length w i
    have hn : (pref w i.val).val ≠ [] := by
      intro eq
      rw [eq] at len
      exact ne (Fin.ext len.symm)
    simp [identitySeries,hn]
  · simp

theorem convolution_one_right (a : Series d p) : convolution a identitySeries = a := by
  funext w
  let n := Fin.last w.val.length
  unfold convolution
  rw [Finset.sum_eq_single n]
  · simp [identitySeries,pref,suff,n]
  · intro i _ ne
    have len := suff_length w i
    have hn : (suff w i.val).val ≠ [] := by
      intro eq
      rw [eq] at len
      apply ne
      apply Fin.ext
      have := i.isLt
      dsimp [n] at *
      omega
    simp [identitySeries,hn]
  · simp

theorem faithful : Function.Injective (leftMul (d := d) (p := p)) := by
  intro a b e
  have eq := congrArg (fun f : EndRing d p => f identitySeries) e
  change convolution a identitySeries = convolution b identitySeries at eq
  simpa only [convolution_one_right] using eq

theorem image_zero : leftMul (0 : Series d p) = 0 := by
  apply LinearMap.ext
  intro f
  funext w
  change (∑ k : Fin (w.val.length + 1), (0 : ZMod p) * f (suff w k.val)) = 0
  simp

theorem image_add (a b : Series d p) : leftMul (a+b) = leftMul a + leftMul b := by
  apply LinearMap.ext
  intro f
  funext w
  change (∑ k : Fin (w.val.length + 1),
    (a (pref w k.val) + b (pref w k.val)) * f (suff w k.val)) =
    (∑ k : Fin (w.val.length + 1), a (pref w k.val) * f (suff w k.val)) +
    ∑ k : Fin (w.val.length + 1), b (pref w k.val) * f (suff w k.val)
  simp only [add_mul, Finset.sum_add_distrib]

theorem image_product (a b : Series d p) :
    leftMul (convolution a b) = leftMul a * leftMul b := by
  apply LinearMap.ext
  exact fun f => convolution_assoc a b f

theorem image_one : leftMul (identitySeries (d := d) (p := p)) = 1 :=
  LinearMap.ext (fun f => convolution_one_left f)

theorem image_scalar (x : ZMod p) (a : Series d p) : leftMul (x • a) = x • leftMul a := by
  apply LinearMap.ext
  intro f
  funext w
  change (∑ k : Fin (w.val.length + 1), (x * a (pref w k.val)) * f (suff w k.val)) =
    x * ∑ k : Fin (w.val.length + 1), a (pref w k.val) * f (suff w k.val)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- The actual truncated algebra, realized faithfully by left multiplication. -/
def truncatedAlgebra (d p : ℕ) : Subalgebra (ZMod p) (EndRing d p) where
  carrier := Set.range leftMul
  zero_mem' := ⟨0, image_zero⟩
  one_mem' := ⟨identitySeries,image_one⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,image_add a b⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨convolution a b,image_product a b⟩
  algebraMap_mem' x := ⟨x • identitySeries,by rw [image_scalar,image_one,Algebra.algebraMap_eq_smul_one]⟩

open scoped Pointwise in
noncomputable def augmentationGroup (d p : ℕ) [NeZero p] : Subgroup (EndRing d p)ˣ := by
  classical
  have : Finite (EndRing d p) := Finite.of_injective
    (fun f : EndRing d p => (f : Series d p → Series d p)) DFunLike.coe_injective
  let A : Set (EndRing d p)ˣ := {g | ∃ a : Series d p, orderAtLeast 1 a ∧ (g : EndRing d p) = 1+leftMul a}
  have one : 1 ∈ A := by
    refine ⟨0,fun _ _ => rfl,?_⟩
    rw [image_zero, add_zero, Units.val_one]
  have closed {x y : (EndRing d p)ˣ} (hx : x ∈ A) (hy : y ∈ A) : x*y ∈ A := by
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    refine ⟨a+b+convolution a b,?_,?_⟩
    · intro w hw
      have pos := raises ha (k := 0) (b := b) (fun _ impossible => (Nat.not_lt_zero _ impossible).elim)
      change a w + b w + convolution a b w = 0
      simp only [ha w hw,hb w hw,pos w hw,zero_add]
    · simp only [Units.val_mul,ea,eb,image_add,image_product]
      noncomm_ring
  exact subgroupOfIdempotent A ⟨1,one⟩ (Set.Subset.antisymm
    (by rintro _ ⟨x,hx,y,hy,rfl⟩; exact closed hx hy)
    (fun a ha => ⟨1,one,a,ha,one_mul _⟩))

theorem generator_mem (p : ℕ) [NeZero p] (i : Fin d) : generator p i ∈ augmentationGroup d p :=
  show ∃ a : Series d p, orderAtLeast 1 a ∧ (generator p i : EndRing d p) = 1 + leftMul a from
    ⟨letter i, letter_positive i, rfl⟩

/-- A syllable is a generator index together with its signed integral exponent. -/
noncomputable def product (p : ℕ) : List (Fin d × ℤ) → (EndRing d p)ˣ
  | [] => 1
  | (i,z)::s => generator p i ^ z * product p s

private theorem many_runs (s : List (Fin d × ℤ)) (w : Word d p) (hs : separated w.val)
    (long : s.length < w.val.length) : act (product p s) identitySeries w = 0 := by
  induction s generalizing w with
  | nil =>
    have h : w.val ≠ [] := fun eq => by simp [eq] at long
    simp [product, act, identitySeries, h]
  | cons iz s ih =>
    rcases iz with ⟨i,z⟩
    rcases w with ⟨w,hw⟩
    cases w with
    | nil => simp at long
    | cons j t =>
      have ht : t.length < p := by simp only [List.length_cons] at hw; omega
      let f := act (product p s) identitySeries
      change act ((generator p i)^z) f ⟨j::t,hw⟩ = 0
      rw [pow_cons i j t hw hs]
      have hw₀ : f ⟨j::t,hw⟩ = 0 := ih _ hs (by simp only [List.length_cons] at long ⊢; omega)
      have ht₀ : f ⟨t,ht⟩ = 0 := ih _ hs.2 (by simpa using long)
      simp [hw₀,ht₀]

theorem syllable_coefficient (s : List (Fin d × ℤ)) (short : s.length < p)
    (hs : separated (s.map Prod.fst)) :
    act (product p s) identitySeries ⟨s.map Prod.fst, by simpa using short⟩ =
      (s.map fun iz => (iz.2 : ZMod p)).prod := by
  induction s with
  | nil => simp [product, act, identitySeries]
  | cons iz s ih =>
    rcases iz with ⟨i,z⟩
    let w := s.map Prod.fst
    have hw : (i::w).length < p := by simpa [w] using short
    let f := act (product p s) identitySeries
    change act ((generator p i)^z) f ⟨i::w,hw⟩ = (z : ZMod p) * _
    rw [pow_cons i i w hw hs]
    have zero : f ⟨i::w,hw⟩ = 0 := many_runs s _ hs (by simp [w])
    rw [ite_eq_left rfl, zero, zero_add]
    exact congrArg ((z : ZMod p) * ·) (ih (Nat.lt_of_succ_lt short) hs.2)

theorem product_ne_one [Fact p.Prime] (s : List (Fin d × ℤ)) (hne : s ≠ [])
    (short : s.length < p) (hs : separated (s.map Prod.fst))
    (valid : ∀ (iz : Fin d × ℤ), iz ∈ s → iz.2 ≠ 0 ∧ iz.2.natAbs < p) : product p s ≠ 1 := by
  intro eq
  have coeff := syllable_coefficient s short hs
  rw [eq] at coeff
  have ns : s.map Prod.fst ≠ [] := by simpa using hne
  have bad : (s.map fun iz => (iz.2 : ZMod p)).prod = 0 := by
    simpa [act, identitySeries, ns] using coeff.symm
  have nz (iz : Fin d × ℤ) (hiz : iz ∈ s) : (iz.2 : ZMod p) ≠ 0 := by
    intro h
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have le := Int.natAbs_le_of_dvd_ne_zero dvd (valid iz hiz).1
    exact (valid iz hiz).2.not_ge le
  have nozero : ∀ l : List (ZMod p), (∀ a ∈ l, a ≠ 0) → l.prod ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      exact mul_ne_zero (h a (by simp)) (ih (fun v hv => h v (by simp [hv])))
  exact nozero _ (by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact nz j hj) bad

/-- Two steps between left vertices multiply by one of the generators of K.
Right vertices have underlying group values in the coset K s₀. -/
def evenSubgroup {Γ : Type*} [Group Γ] (s : Fin d → Γ) : Subgroup Γ :=
  Subgroup.closure {x | ∃ i j, x = s i * (s j)⁻¹}

section Directions

variable {X : Type*}

/-- Each direction pairs every vertex with its unique neighbor in that factor. -/
structure Directions (X : Type*) (d : ℕ) where
  mate : Fin d → X → X
  invol : ∀ i, Function.Involutive (mate i)
  fixedFree : ∀ i x, mate i x ≠ x
  distinct : ∀ x, Function.Injective (fun i => mate i x)

namespace Directions

variable (D : Directions X d)

def graph : SimpleGraph X where
  Adj x y := ∃ i, D.mate i x = y
  symm.symm _ _ := fun ⟨i,h⟩ => ⟨i, h ▸ D.invol i _⟩
  loopless.irrefl x := fun ⟨i,h⟩ => D.fixedFree i x h

def transport {Y : Type*} (b : X ≃ Y) : Directions Y d where
  mate i y := b (D.mate i (b.symm y))
  invol i y := by simp [D.invol i _]
  fixedFree i y := by
    intro h
    exact D.fixedFree i (b.symm y) (by simpa using congrArg b.symm h)
  distinct y i j h := D.distinct _ (b.injective h)

def iso {Y : Type*} (b : X ≃ Y) : D.graph ≃g (D.transport b).graph where
  toEquiv := b
  map_rel_iff' := by
    intro u v
    change (∃ i, b (D.mate i (b.symm (b u))) = b v) ↔ ∃ i, D.mate i u = v
    simp

open scoped Classical in
theorem regular [Fintype X] : IsRegular D.graph d := by
  classical
  intro x
  have eq : D.graph.neighborFinset x = Finset.univ.image (fun i => D.mate i x) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp [graph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, Finset.card_image_of_injective _ (D.distinct x)]
  simp

noncomputable def factors [Fintype X] [DecidableEq X] : OneFactorization D.graph d := by
  classical
  let E (i : Fin d) := Finset.univ.image (fun x => s(x, D.mate i x))
  have atVertex (i : Fin d) (e : Sym2 X) (he : e ∈ E i) (x : X) (hx : x ∈ e) :
      e = s(x, D.mate i x) := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rfl
    · rw [D.invol i]
      exact Sym2.eq_swap
  refine { factor := E, matching := ?_, covers := ?_, partition := ?_ }
  · intro i
    refine ⟨?_, by simp, ?_⟩
    · intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact mem_games.mpr (D.graph.mem_edgeSet.mpr ⟨i, rfl⟩)
    · intro e he f hf ne touch
      obtain ⟨x, hx, hy⟩ := touch
      exact ne ((atVertex i e he x hx).trans (atVertex i f hf x hy).symm)
  · intro i x
    exact ⟨s(x,D.mate i x), Finset.mem_image_of_mem _ (Finset.mem_univ _), Sym2.mem_mk_left _ _⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨i,hi⟩ := D.graph.mem_edgeSet.mp (mem_games.mp he)
      refine ⟨i, hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      intro j hj
      have eq := atVertex j _ hj x (Sym2.mem_mk_left _ _)
      have h : y = D.mate j x := by
        rcases Sym2.eq_iff.mp eq with a | a <;> grind
      exact D.distinct x (h.symm.trans hi.symm)

end Directions
end Directions

section Coset

variable {Γ : Type*} [Group Γ] (s : Fin d → Γ) (o : Fin d)

def shift (i : Fin d) : evenSubgroup s :=
  ⟨s i * (s o)⁻¹, Subgroup.subset_closure ⟨i,o,rfl⟩⟩

abbrev Shores := evenSubgroup s ⊕ evenSubgroup s

def mate (i : Fin d) : Shores s → Shores s
  | .inl x => .inr (x * shift s o i)
  | .inr y => .inl (y * (shift s o i)⁻¹)

def directions (inj : Function.Injective s) : Directions (Shores s) d where
  mate := mate s o
  invol i v := by cases v <;> simp [mate]
  fixedFree i v := by cases v <;> simp [mate]
  distinct v i j eq := by
    have sh : Function.Injective (shift s o) := by
      intro i j h
      exact inj (mul_right_cancel (congrArg Subtype.val h))
    cases v with
    | inl x => exact sh (mul_left_cancel (Sum.inr.inj eq))
    | inr y => exact sh (inv_inj.mp (mul_left_cancel (Sum.inl.inj eq)))

def cosetGraph (o : Fin d) (inj : Function.Injective s) : SimpleGraph (Shores s) := (directions s o inj).graph

private theorem across (inj : Function.Injective s) (i : Fin d) (x : evenSubgroup s) :
    (cosetGraph s o inj).Adj (.inl x) (.inr (x * shift s o i)) := ⟨i,rfl⟩

theorem coset_connected (inj : Function.Injective s) : (cosetGraph s o inj).Connected := by
  let H := cosetGraph s o inj
  have path {g : Γ} (hg : g ∈ evenSubgroup s) : ∀ x y : evenSubgroup s,
      x.val*g = y.val → H.Reachable (.inl x) (.inl y) := by
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨i,j,rfl⟩ := h
      intro x y eq
      have hit : x * shift s o i = y * shift s o j := by
        apply Subtype.ext
        change x.val*(s i*(s o)⁻¹) = y.val*(s j*(s o)⁻¹)
        rw [← eq]
        group
      apply (across s o inj i x).reachable.trans
      rw [hit]
      exact (across s o inj j y).reachable.symm
    | one =>
      intro x y eq
      have h : x = y := Subtype.ext (by simpa using eq)
      subst y
      exact SimpleGraph.Reachable.refl _
    | mul g k hg _ ihg ihk =>
      intro x y eq
      let w : evenSubgroup s := x * ⟨g,hg⟩
      exact (ihg x w rfl).trans (ihk w y (by change (x.val*g)*k = y.val; rwa [mul_assoc]))
    | inv g _ ih =>
      intro x y eq
      apply (ih y x ?_).symm
      rw [← eq, mul_assoc, inv_mul_cancel, mul_one]
  have reach : ∀ v : Shores s, (cosetGraph s o inj).Reachable (.inl 1) v := by
    intro v
    cases v with
    | inl x => exact path x.property 1 x (one_mul _)
    | inr y =>
      have h : shift s o o = 1 := Subtype.ext (mul_inv_cancel _)
      have edge := across s o inj o y
      rw [h, mul_one] at edge
      exact (path y.property 1 y (one_mul _)).trans edge.reachable
  exact { preconnected := fun u v => (reach u).symm.trans (reach v), nonempty := ⟨.inl 1⟩ }

def value : Shores s → Γ
  | .inl x => x.val
  | .inr y => y.val * s o

def sign : Shores s → ℤ
  | .inl _ => 1
  | .inr _ => -1

private theorem traversed (i : Fin d) (v : Shores s) :
    value s o v * (s i)^(sign s v) = value s o (mate s o i v) := by
  cases v <;> simp [value, mate, sign, shift, mul_assoc]

noncomputable def direction {inj : Function.Injective s} {u v : Shores s}
    (h : (cosetGraph s o inj).Adj u v) : Fin d := Classical.choose h

private theorem followed {inj : Function.Injective s} {u v : Shores s}
    (h : (cosetGraph s o inj).Adj u v) : mate s o (direction s o (inj := inj) h) u = v := Classical.choose_spec h

noncomputable def readWalk {inj : Function.Injective s} :
    {u v : Shores s} → (cosetGraph s o inj).Walk u v → List (Fin d × ℤ)
  | _, _, .nil => []
  | u, _, .cons h w => (direction s o (inj := inj) h, sign s u)::readWalk w

private theorem read_length {inj : Function.Injective s} {u v : Shores s}
    (w : (cosetGraph s o inj).Walk u v) : (readWalk s o (inj := inj) w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem read_sign {inj : Function.Injective s} {u v : Shores s}
    (w : (cosetGraph s o inj).Walk u v) :
    ∀ (a : Fin d × ℤ), a ∈ readWalk s o (inj := inj) w → a.2 = 1 ∨ a.2 = -1 := by
  induction w with
  | nil => simp [readWalk]
  | @cons u v x h w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h'
    · cases u <;> simp [sign]
    · exact ih a h'

private theorem consecutive_directions {inj : Function.Injective s} {u v x y : Shores s}
    (h : (cosetGraph s o inj).Adj u v) (k : (cosetGraph s o inj).Adj v x)
    (tail : (cosetGraph s o inj).Walk x y) (trail : ((tail.cons k).cons h).IsTrail) :
    direction s o (inj := inj) h ≠ direction s o (inj := inj) k := by
  intro same
  have back : x = u := calc
    x = mate s o (direction s o (inj := inj) k) v := (followed s o (inj := inj) k).symm
    _ = mate s o (direction s o (inj := inj) h)
          (mate s o (direction s o (inj := inj) h) u) :=
      congrArg₂ (mate s o) same.symm (followed s o (inj := inj) h).symm
    _ = u := (directions s o inj).invol _ u
  have absent := ((SimpleGraph.Walk.isTrail_cons h (tail.cons k)).mp trail).2
  apply absent
  change s(u,v) ∈ s(v,x) :: tail.edges
  apply List.mem_cons.mpr
  exact .inl (Sym2.eq_swap.trans (congrArg (fun a => s(v,a)) back.symm))

private theorem read_separated {inj : Function.Injective s} {u v : Shores s}
    (w : (cosetGraph s o inj).Walk u v) (ht : w.IsTrail) :
    separated ((readWalk s o (inj := inj) w).map Prod.fst) := by
  induction w with
  | nil => trivial
  | cons h w ih =>
    refine ⟨?_, ih (SimpleGraph.Walk.IsTrail.of_cons ht)⟩
    intro j t eq
    cases w with
    | nil => cases eq
    | cons k tail =>
      have head : direction s o (inj := inj) k = j := (List.cons.inj eq).1
      exact fun same => consecutive_directions s o (inj := inj) h k tail ht (same.trans head.symm)

def evaluate : List (Fin d × ℤ) → Γ
  | [] => 1
  | (i,z)::l => s i ^ z * evaluate l

private theorem walk_product {inj : Function.Injective s} {u v : Shores s}
    (w : (cosetGraph s o inj).Walk u v) : value s o u * evaluate s (readWalk s o (inj := inj) w) = value s o v := by
  induction w with
  | nil => simp [readWalk, evaluate]
  | @cons u v x h w ih =>
    let i := direction s o (inj := inj) h
    have step : value s o u * s i ^ sign s u = value s o v :=
      (traversed s o i u).trans (congrArg (value s o) (followed s o (inj := inj) h))
    change value s o u * (s i ^ sign s u * evaluate s (readWalk s o (inj := inj) w)) = _
    rw [← mul_assoc, step]
    exact ih

end Coset

private theorem gen_injective (hp : 2 ≤ p) : Function.Injective (generator (d := d) p) := by
  classical
  intro i j eq
  by_contra h
  let f : Series d p := identitySeries
  have h₁ := action_cons i i [] (p := p) hp f
  have h₂ := action_cons j i [] (p := p) hp f
  rw [eq] at h₁
  rw [h₂] at h₁
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  simp [f, identitySeries, h] at h₁

theorem lemma4_1 : Lemma4_1_AlgebraStmt := by
  classical
  intro d g hd hg
  obtain ⟨p, hpg, prime⟩ := Nat.exists_infinite_primes g
  have : Fact p.Prime := ⟨prime⟩
  have : NeZero p := ⟨prime.ne_zero⟩
  let Γ := augmentationGroup d p
  let s : Fin d → Γ := fun i => ⟨generator p i,generator_mem p i⟩
  let o : Fin d := ⟨0, by omega⟩
  have inj : Function.Injective s := fun _ _ e =>
    gen_injective (p := p) (by omega) (congrArg (fun x : Γ => x.val) e)
  let D := directions s o inj
  have : Finite (EndRing d p) := Finite.of_injective
    (fun a : EndRing d p => (a : Series d p → Series d p)) DFunLike.coe_injective
  let : Fintype (Shores s) := Fintype.ofFinite _
  let b := Fintype.equivFin (Shores s)
  let T := D.transport b
  let I := D.iso b
  refine ⟨Fintype.card (Shores s), T.graph, (coset_connected s o inj).map I.toHom I.surjective,
    T.regular, ?_, ?_, ⟨T.factors⟩⟩
  · let side : Shores s → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
    have bip : D.graph.Coloring (Fin 2) := SimpleGraph.Coloring.mk side (by
      rintro u v ⟨i,rfl⟩
      cases u <;> norm_num [side, D, directions, mate])
    exact ⟨bip.comp I.symm.toHom⟩
  · intro v walk hc
    let w := walk.map I.symm.toHom
    have cycle : w.IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective (f := I.symm.toHom) (p := walk) I.symm.injective).mpr hc
    have length : w.length = walk.length := by simp [w]
    let l := readWalk s o (inj := inj) w
    have len : l.length = walk.length := (read_length s o (inj := inj) w).trans length
    by_contra! short
    have positive := hc.three_le_length
    have eval_eq (xs : List (Fin d × ℤ)) : (evaluate s xs).val = product p xs := by
      induction xs with
      | nil => rfl
      | cons iz xs ih =>
        obtain ⟨i, n⟩ := iz
        change (generator p i)^n * (evaluate s xs).val = (generator p i)^n * product p xs
        exact congrArg (fun a : (EndRing d p)ˣ => (generator p i)^n * a) ih
    have closed : product p l = 1 := by
      have hw := walk_product s o (inj := inj) w
      change value s o (I.symm v) * evaluate s l = value s o (I.symm v) at hw
      have unit : evaluate s l = 1 := mul_left_cancel (hw.trans (mul_one _).symm)
      exact (eval_eq l).symm.trans (congrArg (fun x : Γ => x.val) unit)
    have nonempty : l ≠ [] := by
      intro empty
      have zero : 0 = walk.length := (congrArg List.length empty).symm.trans len
      omega
    refine product_ne_one l nonempty (by omega) (read_separated s o (inj := inj) w cycle.isTrail) ?_ closed
    intro iz hiz
    rcases read_sign s o (inj := inj) w iz hiz with e | e
    · rw [e]
      exact ⟨by decide, by change 1 < p; omega⟩
    · rw [e]
      exact ⟨by decide, by change 1 < p; omega⟩

end SchauzAbsence.HighGirthBipartite
