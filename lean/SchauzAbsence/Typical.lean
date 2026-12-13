module

public import SchauzAbsence.SpecGate

@[expose] public section

namespace SchauzAbsence.Typical

open SpecGate
open scoped Classical BigOperators

universe u

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- Extend a partial prescription while leaving its domain fixed. -/
theorem extend (deg : ∀ v, G.degree v ≤ d) (f : V → Fin (d+2))
    (X : Finset V) (ok : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v) :
    ∃ g : G.Coloring (Fin (d+2)), ∀ x ∈ X, g x = f x := by
  classical
  suffices step : ∀ Y : Finset V, ∃ g : V → Fin (d+2), (∀ x ∈ X, g x = f x) ∧
      ∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, G.Adj u v → g u ≠ g v by
    obtain ⟨g,fix,hg⟩ := step Finset.univ
    exact ⟨SimpleGraph.Coloring.mk g (fun h => hg _ (by simp) _ (by simp) h),fix⟩
  intro Y
  induction Y using Finset.induction_on with
  | empty => exact ⟨f,fun _ _ => rfl,by simpa using ok⟩
  | @insert y Y _ ih =>
    obtain ⟨g,fix,hg⟩ := ih
    by_cases old : y ∈ X
    · have eq : X ∪ insert y Y = X ∪ Y := by
        ext
        simp only [Finset.mem_union,Finset.mem_insert]
        grind
      exact ⟨g,fix,by rw [eq]; exact hg⟩
    let used := (G.neighborFinset y).image g
    have few : used.card < (Finset.univ : Finset (Fin (d+2))).card := by
      have h : used.card ≤ d := Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree _).le.trans (deg y))
      rw [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨a,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card few
    let k (v : V) := if v = y then a else g v
    have free (v : V) (h : G.Adj y v) : k y ≠ k v := by
      have ne : a ≠ g v := fun e => fresh (Finset.mem_image.mpr
        ⟨v,(G.mem_neighborFinset _ _).mpr h,e.symm⟩)
      simpa only [k,ite_eq_left rfl,ite_eq_right (Ne.symm h.ne)] using ne
    have prior (v : V) (hv : v ∈ X ∪ insert y Y) (ne : v ≠ y) : v ∈ X ∪ Y := by
      simpa [ne] using hv
    refine ⟨k,?_,?_⟩
    · intro x hx
      have ne : x ≠ y := fun e => old (e ▸ hx)
      exact (ite_eq_right ne).trans (fix x hx)
    · intro u hu v hv adj
      by_cases a₁ : u = y
      · subst u
        exact free _ adj
      by_cases a₂ : v = y
      · subst v
        exact Ne.symm (free _ adj.symm)
      simpa only [k,ite_eq_right a₁,ite_eq_right a₂] using hg _ (prior _ hu a₁) _ (prior _ hv a₂) adj

theorem implant (deg : ∀ v, G.degree v ≤ d) (A U : Finset V) (sub : A ⊆ U)
    (closed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ U)
    (f₀ f : G.Coloring (Fin (d+2))) :
    ∃ g : G.Coloring (Fin (d+2)), (∀ v ∈ A, g v = f₀ v) ∧ (∀ v ∉ U, g v = f v) := by
  let k (v : V) := if v ∈ A then f₀ v else f v
  have ok (u : V) (hu : u ∈ A ∪ Uᶜ) (v : V) (hv : v ∈ A ∪ Uᶜ) (adj : G.Adj u v) :
      k u ≠ k v := by
    by_cases a : u ∈ A <;> by_cases b : v ∈ A
    · simp only [k, a, b, ite_true]
      exact f₀.valid adj
    · exact False.elim (Finset.mem_compl.mp ((Finset.mem_union.mp hv).resolve_left b) (closed u a v adj))
    · exact False.elim (Finset.mem_compl.mp ((Finset.mem_union.mp hu).resolve_left a) (closed v b u adj.symm))
    · simp only [k, a, b, ite_false]
      exact f.valid adj
  obtain ⟨g,fix⟩ := extend deg k _ ok
  exact ⟨g,fun v h => (fix v (Finset.mem_union_left _ h)).trans (ite_eq_left h),
    fun v h => (fix v (Finset.mem_union_right _ (Finset.mem_compl.mpr h))).trans
      (ite_eq_right (fun hv => h (sub hv)))⟩

section Count

variable {Ω I : Type*} [Fintype Ω]

/-- A weighted counting argument. A recoloring that forces event i and
preserves the remaining events has multiplicity at most K. -/
theorem density (P : Ω → Prop) (F : Ω → Ω) (W : Ω → ℝ) {K : ℝ}
    {Code : Type*} [Fintype Code] (record : Ω → Code)
    (inj : Function.Injective (fun x => (F x,record x)))
    (size : (Fintype.card Code : ℝ) ≤ K)
    (yes : ∀ x, P (F x)) (keep : ∀ x, W (F x) = W x) (nonneg : ∀ x, 0 ≤ W x) :
    (∑ x, W x) ≤ K * ∑ x, if P x then W x else 0 := by
  classical
  let w (x : Ω) := if P x then W x else 0
  have pos (x : Ω) : 0 ≤ w x := by unfold w; split; exact nonneg x; exact le_rfl
  let e (x : Ω) := (F x,record x)
  calc
    _ = ∑ x, w (e x).1 := Finset.sum_congr rfl (fun x _ => by simp [w,e,yes,keep])
    _ = ∑ y ∈ Finset.univ.image e, w y.1 :=
      (Finset.sum_image (f := fun y : Ω × Code => w y.1) (fun _ _ _ _ h => inj h)).symm
    _ ≤ ∑ y : Ω × Code, w y.1 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => pos _)
    _ = Fintype.card Code * ∑ x, w x := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right size (Finset.sum_nonneg (fun _ _ => pos _))

theorem damp {K : ℝ} (big : 1 ≤ K) (P : Ω → Prop) (W : Ω → ℝ)
    (nonneg : ∀ x, 0 ≤ W x) (freq : (∑ x, W x) ≤ K * ∑ x, if P x then W x else 0) :
    (∑ x, if P x then W x * Real.exp (-1) else W x) ≤
      Real.exp (-(1/(2*K))) * ∑ x, W x := by
  have pos : 0 < K := by linarith
  have half : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    show (if P x then W x * Real.exp (-1) else W x) ≤
      W x - (if P x then W x else 0) / 2 from by
        split
        · nlinarith [mul_le_mul_of_nonneg_left half (nonneg x)]
        · simp)
  rw [Finset.sum_sub_distrib,← Finset.sum_div] at sum
  refine sum.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.one_sub_le_exp_neg (1/(2*K))) (Finset.sum_nonneg (fun _ _ => nonneg _))))
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith

noncomputable def mass (P : I → Ω → Prop) (S : Finset I) (x : Ω) :=
  Real.exp (-(((S.filter (fun i => P i x)).card : ℕ) : ℝ))

theorem moment (P : I → Ω → Prop) {K : ℝ} (big : 1 ≤ K)
    (step : ∀ (i : I) (S : Finset I), i ∉ S →
      (∑ x, mass P S x) ≤ K * ∑ x, if P i x then mass P S x else 0)
    (S : Finset I) :
    (∑ x, mass P S x) ≤ Real.exp (S.card * (-(1/(2*K)))) * (Fintype.card Ω : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    have point (x : Ω) : mass P (insert i S) x =
        if P i x then mass P S x * Real.exp (-1) else mass P S x := by
      by_cases h : P i x
      · have fresh : i ∉ S.filter (fun j => P j x) := fun e => hi (Finset.mem_filter.mp e).1
        rw [ite_eq_left h]
        unfold mass
        rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem fresh,Nat.cast_add,
          Nat.cast_one,neg_add,Real.exp_add]
      · rw [ite_eq_right h]
        unfold mass
        rw [Finset.filter_insert, ite_eq_right h]
    simp_rw [point]
    have bound := damp big (P i) (mass P S) (fun _ => (Real.exp_pos _).le) (step i S hi)
    refine bound.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add]
    ring

end Count

theorem typical_count : TypicalCountStmt.{u} := by
  classical
  intro V I _ _ G d B f₀ A U deg sub size dis closed forced
  let Ω := G.Coloring (Fin (d+2))
  let P (i : I) (f : Ω) := ∀ x ∈ A i, f x = f₀ x
  let K := ((d+2 : ℕ) : ℝ)^B
  let r := (Fintype.card I : ℝ)/(4*K)
  have big : 1 ≤ K := one_le_pow₀ (by push_cast; linarith)
  have count (f : Ω) (Φ : TotalColoring G (d+2)) :
      (Finset.univ.filter (fun i => P i f)).card ≤ editCount Φ f := by
    choose x mem diff using fun i => forced i Φ
    have inj : Function.Injective x := by
      intro i j eq
      by_contra ne
      exact Finset.disjoint_left.mp (dis i j ne) (sub i (mem i)) (eq ▸ sub j (mem j))
    apply Finset.card_le_card_of_injOn x _ inj.injOn
    intro i hi
    have h : P i f := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => diff i (e.trans (h _ (mem i)))⟩
  have freq (i : I) (S : Finset I) (hi : i ∉ S) :
      (∑ f, mass P S f) ≤ K * ∑ f, if P i f then mass P S f else 0 := by
    choose F yes outside using fun f : Ω => implant deg (A i) (U i) (sub i) (closed i) f₀ f
    let record (f : Ω) (v : U i) := f v.val
    have inj : Function.Injective (fun f => (F f,record f)) := by
      intro f g eq
      have e₁ : F f = F g := congrArg Prod.fst eq
      have e₂ : record f = record g := congrArg Prod.snd eq
      apply RelHom.coe_fn_injective
      funext v
      by_cases h : v ∈ U i
      · exact congrFun e₂ ⟨v,h⟩
      · exact (outside f v h).symm.trans (by rw [e₁,outside g v h])
    have cap : (Fintype.card (↥(U i) → Fin (d+2)) : ℝ) ≤ K := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
      exact pow_le_pow_right₀ (by push_cast; linarith) (size i)
    have hkeep : ∀ f, mass P S (F f) = mass P S f := by
      intro f
      unfold mass
      apply congrArg (fun n : ℕ => Real.exp (-(n : ℝ)))
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun hj => ?_
      have ne : i ≠ j := fun e => hi (e ▸ hj)
      have fixed (x : V) (hx : x ∈ A j) : F f x = f x :=
        outside f x (Finset.disjoint_right.mp (dis i j ne) (sub j hx))
      exact ⟨fun h x hx => (fixed x hx).symm.trans (h x hx),
        fun h x hx => (fixed x hx).trans (h x hx)⟩
    have hd := density (P i) F (mass P S) record inj cap yes hkeep (fun _ => (Real.exp_pos _).le)
    convert hd
  refine ⟨⟨f₀,Finset.mem_univ _⟩,?_,?_⟩
  · intro Φ
    have yes : Finset.univ.filter (fun i => P i f₀) = Finset.univ := by
      ext i
      simp [P]
    have h := count f₀ Φ
    rwa [yes,Finset.card_univ] at h
  let bad := nearColorings G (d+2) r
  have le (f : Ω) (hf : f ∈ bad) : Real.exp (-r) ≤ mass P Finset.univ f := by
    obtain ⟨Φ,hΦ⟩ := (Finset.mem_filter.mp hf).2
    apply Real.exp_le_exp.mpr
    refine neg_le_neg (le_trans (Nat.cast_le.mpr ?_) hΦ.le)
    convert count f Φ
  have upper := moment P big (by convert freq) Finset.univ
  have exponent : (Fintype.card I : ℝ) * (-(1/(2*K))) = -r + -r := by
    unfold r
    ring
  rw [Finset.card_univ,exponent,Real.exp_add] at upper
  change (bad.card : ℝ) ≤ Real.exp (-r) * ((Finset.univ : Finset Ω).card : ℝ)
  rw [Finset.card_univ]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-r))
  calc
    _ = ∑ _f ∈ bad, Real.exp (-r) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ f ∈ bad, mass P Finset.univ f := Finset.sum_le_sum le
    _ ≤ ∑ f, mass P Finset.univ f := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ _ := upper.trans_eq (mul_assoc _ _ _)

end SchauzAbsence.Typical
