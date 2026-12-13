module

public import SchauzAbsence.SpecGate

@[expose] public section

namespace SchauzAbsence.CycleRound

open scoped Classical BigOperators

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
  (a b : I → X)

def unit (x y : X) : ℤ := if y = x then 1 else 0

def sign (e : I) (x : X) := unit (a e) x - unit (b e) x

def net (p : I → ℤ) (x : X) := ∑ e, p e * sign a b e x

/-- A signed path in A from s to x. The support condition lets us add
one edge to a fresh vertex without using any edge for a second time. -/
def Path (ok : I → Prop) (s : X) (A : Finset X) (x : X) :=
  ∃ p : I → ℤ, (∀ e, -1 ≤ p e ∧ p e ≤ 1 ∧
    (p e ≠ 0 → ok e ∧ a e ∈ A ∧ b e ∈ A)) ∧
    ∀ z, net a b p z = unit s z - unit x z

omit [Fintype X] in
theorem grow {ok : I → Prop} {s x : X} {A B : Finset X} (p : Path a b ok s A x)
    (sub : A ⊆ B) : Path a b ok s B x := by
  obtain ⟨f,h,k⟩ := p
  refine ⟨f,fun e => ⟨(h e).1,(h e).2.1,?_⟩,k⟩
  intro ne
  obtain ⟨allowed,l,r⟩ := (h e).2.2 ne
  exact ⟨allowed,sub l,sub r⟩

omit [Fintype X] in
theorem step {ok : I → Prop} {s x y : X} {A : Finset X} (p : Path a b ok s A x)
    (hx : x ∈ A) (hy : y ∉ A) (e : I) (he : ok e)
    (ends : (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)) :
    Path a b ok s (insert y A) y := by
  classical
  obtain ⟨f,h,k⟩ := p
  obtain ⟨t,small,eq⟩ : ∃ t : ℤ, (-1 ≤ t ∧ t ≤ 1) ∧
      ∀ z, t * sign a b e z = unit x z - unit y z := by
    rcases ends with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨1,by decide,fun z => by simp [sign,l,r]⟩
    · exact ⟨-1,by decide,fun z => by simp [sign,l,r]⟩
  have zero : f e = 0 := by
    by_contra ne
    obtain ⟨_,l,r⟩ := (h e).2.2 ne
    grind
  let g (i) := f i + if i = e then t else 0
  refine ⟨g,?_,?_⟩
  · intro i
    by_cases ie : i = e
    · subst i
      have l : a e ∈ insert y A := by rw [Finset.mem_insert]; grind
      have r : b e ∈ insert y A := by rw [Finset.mem_insert]; grind
      simp only [g, ite_true, zero, zero_add]
      exact ⟨small.1, small.2, fun _ => ⟨he, l, r⟩⟩
    have same : g i = f i := by simp [g,ie]
    rw [same]
    refine ⟨(h i).1,(h i).2.1,?_⟩
    intro ne
    obtain ⟨good,l,r⟩ := (h i).2.2 ne
    exact ⟨good,Finset.mem_insert_of_mem l,Finset.mem_insert_of_mem r⟩
  · intro z
    have diff : net a b g z = net a b f z + t * sign a b e z := by
      simp [net,g,add_mul,Finset.sum_add_distrib,ite_mul]
    rw [diff,k,eq]
    ring

theorem component (ok : I → Prop) (s : X) : ∃ A : Finset X,
    s ∈ A ∧ (∀ x ∈ A, Path a b ok s A x) ∧ ∀ e, ok e → (a e ∈ A ↔ b e ∈ A) := by
  classical
  let family := Finset.univ.filter (fun A : Finset X => s ∈ A ∧ ∀ x ∈ A, Path a b ok s A x)
  have seed : {s} ∈ family := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton_self _,?_⟩
    intro x hx
    have eq := Finset.mem_singleton.mp hx
    subst x
    exact ⟨fun _ => 0,by simp,by simp [net]⟩
  obtain ⟨A,member,maximum⟩ := Finset.exists_max_image family Finset.card ⟨_,seed⟩
  obtain ⟨inside,paths⟩ := (Finset.mem_filter.mp member).2
  have closed (x y : X) (hx : x ∈ A) (e : I) (he : ok e)
      (ends : (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)) : y ∈ A := by
    by_contra hy
    have h : insert y A ∈ family := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem inside,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with eq | mem
      · subst z
        exact step a b (paths x hx) hx hy e he ends
      · exact grow a b (paths z mem) (Finset.subset_insert _ _)
    have bad := maximum _ h
    rw [Finset.card_insert_of_notMem hy] at bad
    omega
  exact ⟨A,inside,paths,fun e he =>
    ⟨fun h => closed _ _ h e he (.inl ⟨rfl,rfl⟩),fun h => closed _ _ h e he (.inr ⟨rfl,rfl⟩)⟩⟩

variable {d : ℕ}

/-- A fractional edge cannot be a bridge in the fractional support.
Across its putative cut it would be the only contribution not divisible by d. -/
theorem cycle (w : I → ℕ) (bound : ∀ e, w e ≤ d)
    (balance : ∀ x, (d : ℤ) ∣ net a b (fun e => w e) x)
    (i : I) (pos : 0 < w i) (lt : w i < d) :
    ∃ δ : I → ℤ, δ i = 1 ∧ (∀ e, -1 ≤ δ e ∧ δ e ≤ 1 ∧
      (δ e ≠ 0 → 0 < w e ∧ w e < d)) ∧ ∀ x, net a b δ x = 0 := by
  classical
  let ok (e : I) := e ≠ i ∧ 0 < w e ∧ w e < d
  obtain ⟨A,start,paths,closed⟩ := component a b ok (a i)
  have finish : b i ∈ A := by
    by_contra out
    let c (e : I) := (w e : ℤ) * ((if a e ∈ A then (1 : ℤ) else 0) -
      (if b e ∈ A then 1 else 0))
    have total : (d : ℤ) ∣ ∑ e, c e := by
      have h : (d : ℤ) ∣ ∑ x ∈ A, net a b (fun e => w e) x :=
        Finset.dvd_sum (fun x _ => balance x)
      unfold net at h
      rw [Finset.sum_comm] at h
      simpa only [← Finset.mul_sum,sign,Finset.sum_sub_distrib,unit,Finset.sum_ite_eq',
        c] using h
    have rest : (d : ℤ) ∣ ∑ e ∈ Finset.univ.erase i, c e := by
      apply Finset.dvd_sum
      intro e he
      have ne := (Finset.mem_erase.mp he).1
      by_cases zero : w e = 0
      · simp [c,zero]
      by_cases full : w e = d
      · unfold c
        rw [full]
        exact dvd_mul_right _ _
      have same := closed e ⟨ne,by omega,by have := bound e; omega⟩
      simp [c,same]
    have h := dvd_sub total rest
    rw [← Finset.add_sum_erase _ c (Finset.mem_univ i),add_sub_cancel_right] at h
    have hd : (d : ℤ) ∣ (w i : ℤ) := by simpa [c,start,out] using h
    exact lt.not_ge (Nat.le_of_dvd pos (by exact_mod_cast hd))
  obtain ⟨p,safe,hp⟩ := paths _ finish
  have zero : p i = 0 := by
    by_contra h
    exact ((safe i).2.2 h).1.1 rfl
  let δ (e) := (if e = i then (1 : ℤ) else 0) - p e
  refine ⟨δ,by simp [δ,zero],?_,?_⟩
  · intro e
    by_cases eq : e = i
    · subst e
      simp [δ,zero,pos,lt]
    obtain ⟨l,r,h⟩ := safe e
    have same : δ e = -p e := by simp [δ,eq]
    rw [same]
    exact ⟨by omega,by omega,fun ne => (h (by omega)).1.2⟩
  · intro x
    have eq : net a b δ x = sign a b i x - net a b p x := by
      simp [net,δ,sub_mul,Finset.sum_sub_distrib,ite_mul]
    rw [eq,hp,sign,sub_self]

/-- At a maximum of the sum of squares, every entry is zero or d.
Otherwise one of the two unit moves around a fractional cycle strictly
increases this sum while preserving the balance at every vertex. -/
theorem round (w : I → ℕ) (bound : ∀ e, w e ≤ d)
    (balance : ∀ x, (d : ℤ) ∣ net a b (fun e => w e) x) :
    ∃ m : I → ℕ, (∀ e, w e = 0 → m e = 0) ∧ (∀ e, m e = 0 ∨ m e = d) ∧
      ∀ x, net a b (fun e => m e) x = net a b (fun e => w e) x := by
  classical
  let ok (m : I → Fin (d+1)) := (∀ e, w e = 0 → (m e).val = 0) ∧
    ∀ x, net a b (fun e => (m e).val) x = net a b (fun e => w e) x
  let D := Finset.univ.filter ok
  let energy (m : I → Fin (d+1)) := ∑ e, ((m e).val : ℤ)^2
  let init (e : I) : Fin (d+1) := ⟨w e,Nat.lt_succ_of_le (bound e)⟩
  have live : init ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h => h,fun _ => rfl⟩
  obtain ⟨m,hm,best⟩ := Finset.exists_max_image D energy ⟨_,live⟩
  obtain ⟨zeros,fixed⟩ : ok m := (Finset.mem_filter.mp hm).2
  refine ⟨fun e => (m e).val,zeros,?_,fixed⟩
  intro i
  by_contra! hi
  have mi := (m i).isLt
  obtain ⟨δ,jump,legal,flow⟩ := cycle a b (d := d) (fun e => (m e).val)
    (fun e => Nat.le_of_lt_succ (m e).isLt) (fun x => by rw [fixed]; exact balance x)
    i (by omega) (by omega)
  have move (t : ℤ) (ht : t = 1 ∨ t = -1) :
      (∑ e, (((m e).val : ℤ) + t * δ e)^2) ≤ energy m := by
    let z (e : I) := ((m e).val : ℤ) + t * δ e
    have bounds (e : I) : 0 ≤ z e ∧ z e ≤ d := by
      obtain ⟨l,r,pos⟩ := legal e
      have top := (m e).isLt
      unfold z
      by_cases h : δ e = 0
      · rw [h,mul_zero,add_zero]
        omega
      have interior := pos h
      rcases ht with rfl | rfl
      · rw [one_mul]
        omega
      · rw [neg_one_mul]
        omega
    let u (e : I) : Fin (d+1) := ⟨(z e).toNat,by have := bounds e; omega⟩
    have val (e : I) : ((u e).val : ℤ) = z e := Int.toNat_of_nonneg (bounds e).1
    have member : u ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · intro e h
        have v := zeros e h
        have off : δ e = 0 := by
          by_contra ne
          have := (legal e).2.2 ne
          omega
        have := val e
        unfold z at this
        rw [off,mul_zero,add_zero] at this
        omega
      · intro x
        rw [← fixed x]
        have sum : net a b (fun e => (u e).val) x =
            net a b (fun e => (m e).val) x + t * net a b δ x := by
          unfold net
          simp_rw [val]
          unfold z
          rw [Finset.mul_sum,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        rw [sum,flow,mul_zero,add_zero]
    have le := best u member
    unfold energy at le
    simp_rw [val] at le
    exact le
  let v (e : I) : ℤ := (m e).val
  have strict : (∑ e, ((v e)^2 + (v e)^2)) <
      ∑ e, ((v e + 1 * δ e)^2 + (v e + (-1) * δ e)^2) := by
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · nlinarith [sq_nonneg (δ e)]
    · rw [jump]
      nlinarith
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at strict
  exact strict.not_ge (add_le_add (move 1 (.inl rfl)) (move (-1) (.inr rfl)))

end SchauzAbsence.CycleRound
