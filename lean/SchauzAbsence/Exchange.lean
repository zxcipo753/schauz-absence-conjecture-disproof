module

public import SchauzAbsence.Deficiency

@[expose] public section

namespace SchauzAbsence.Exchange

open SpecGate
open scoped Classical BigOperators

def unitFlow {W : Type*} [DecidableEq W] (x y v : W) : ℤ :=
  (if v = x then 1 else 0) - (if v = y then 1 else 0)

/-- Delete the first arc of a unit of flow. Unless its head already
has negative balance, it is a source in the remaining edge set. -/
theorem route {E W : Type*} [DecidableEq W] (w : E → W → ℤ)
    (arcs : ∀ e x, 0 < w e x → ∃ y, x ≠ y ∧ ∀ v, w e v = unitFlow x y v)
    (T : Finset E) (x : W) (supply : 0 < ∑ e ∈ T, w e x) :
    ∃ D ⊆ T, ∃ y, (∑ e ∈ T, w e y) < 0 ∧ ∀ v, (∑ e ∈ D, w e v) = unitFlow x y v := by
  classical
  induction T using Finset.strongInductionOn generalizing x with
  | _ T ih =>
    have pos : ∃ e ∈ T, 0 < w e x := by
      by_contra! no
      exact supply.not_ge (Finset.sum_nonpos no)
    obtain ⟨e,he,hx⟩ := pos
    obtain ⟨y,ne,eq⟩ := arcs e x hx
    by_cases sink : (∑ k ∈ T, w k y) < 0
    · exact ⟨{e},Finset.singleton_subset_iff.mpr he,y,sink,fun v => by rw [Finset.sum_singleton,eq]⟩
    have atV (v : W) : unitFlow x y v + (∑ k ∈ T.erase e, w k v) = ∑ k ∈ T, w k v := by
      rw [← eq,Finset.add_sum_erase _ (fun k => w k v) he]
    have gain : 0 < ∑ k ∈ T.erase e, w k y := by
      have h := atV y
      simp only [unitFlow,ite_eq_right (Ne.symm ne),ite_true] at h
      omega
    obtain ⟨D,sub,z,hz,path⟩ := ih _ (Finset.erase_ssubset he) y gain
    have fresh : e ∉ D := fun h => Finset.notMem_erase _ _ (sub h)
    refine ⟨insert e D,Finset.insert_subset he (sub.trans (Finset.erase_subset _ _)),z,?_,?_⟩
    · have h := atV z
      by_cases a : z = x
      · subst z
        simp only [unitFlow,ite_true,ite_eq_right ne] at h
        omega
      · unfold unitFlow at h
        rw [ite_eq_right a] at h
        split at h <;> omega
    · intro v
      rw [Finset.sum_insert fresh,eq,path]
      unfold unitFlow
      omega

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}

noncomputable def signed (side : W → Prop) (T : Finset G.edgeSet) (e : G.edgeSet) (v : W) : ℤ :=
  if e ∈ T ∧ v ∈ e.val then (if side v then 1 else -1) else 0

theorem signed_sum (side : W → Prop) (T : Finset G.edgeSet) (v : W) :
    (∑ e, signed side T e v) =
      if side v then (edgeDegree T v : ℤ) else -(edgeDegree T v : ℤ) := by
  have set : Finset.univ.filter (fun e => e ∈ T ∧ v ∈ e.val) = T.filter (fun e => v ∈ e.val) := by
    ext
    simp
  unfold signed
  rw [← Finset.sum_filter,set,Finset.sum_const,nsmul_eq_mul]
  by_cases h : side v <;> simp [h,edgeDegree]

omit [Fintype W] in
theorem arcs (side : W → Prop) (T P : Finset G.edgeSet)
    (bip : ∀ e ∈ T ∪ P, ∀ x y, e.val = s(x,y) → (side x ↔ ¬side y))
    (e : G.edgeSet) (x : W)
    (gain : 0 < signed side P e x - signed side T e x) :
    ∃ y, x ≠ y ∧ ∀ v, signed side P e v - signed side T e v = unitFlow x y v := by
  have hx : x ∈ e.val := by
    by_contra no
    simp [signed,no] at gain
  obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
  have h := e.property
  rw [hy] at h
  have adj := G.mem_edgeSet.mp h
  have ne := adj.ne
  have inside : e ∈ T ∪ P := by
    by_contra outside
    rw [Finset.mem_union,not_or] at outside
    simp [signed,outside.1,outside.2] at gain
  have opp := bip e inside x y hy
  have mem : y ∈ e.val := by rw [hy]; exact Sym2.mem_mk_right _ _
  refine ⟨y,ne,?_⟩
  intro v
  by_cases a : v = x
  · subst v
    simp only [signed,hx,and_true,unitFlow,ite_true,ite_eq_right ne] at gain ⊢
    split_ifs at gain ⊢ <;> omega
  by_cases b : v = y
  · subst v
    simp only [signed,hx,mem,and_true,unitFlow,ite_true,ite_eq_right a,opp] at gain ⊢
    split_ifs at gain ⊢ <;> omega
  have no : v ∉ e.val := by rw [hy,Sym2.mem_iff]; exact not_or.mpr ⟨a,b⟩
  simp [signed,no,unitFlow,a,b]

/-- Switch edges towards a comparison set. Only the two endpoints
change degree, and each moves by one towards its comparison degree. -/
theorem move (side : W → Prop) (T P : Finset G.edgeSet)
    (bip : ∀ e ∈ T ∪ P, ∀ x y, e.val = s(x,y) → (side x ↔ ¬side y))
    (x : W) (left : side x)
    (short : edgeDegree T x < edgeDegree P x) :
    ∃ U : Finset G.edgeSet, U ⊆ T ∪ P ∧ ∃ y, x ≠ y ∧
      edgeDegree U x = edgeDegree T x + 1 ∧
      ((side y ∧ edgeDegree T y = edgeDegree U y + 1 ∧ edgeDegree P y ≤ edgeDegree U y) ∨
        (¬side y ∧ edgeDegree U y = edgeDegree T y + 1 ∧ edgeDegree U y ≤ edgeDegree P y)) ∧
      ∀ v, v ≠ x → v ≠ y → edgeDegree U v = edgeDegree T v := by
  classical
  let w (e : G.edgeSet) (v : W) := signed side P e v - signed side T e v
  have sum (v : W) : (∑ e, w e v) = if side v then
      (edgeDegree P v : ℤ) - edgeDegree T v else (edgeDegree T v : ℤ) - edgeDegree P v := by
    unfold w
    rw [Finset.sum_sub_distrib,signed_sum,signed_sum]
    split <;> ring
  have gain : 0 < ∑ e, w e x := by rw [sum,ite_eq_left left]; omega
  obtain ⟨D,_,y,loss,flow⟩ := route w (arcs side T P bip) Finset.univ x gain
  have ne : x ≠ y := by intro h; subst y; omega
  let U := (T \ D) ∪ (P ∩ D)
  have step (v : W) : (if side v then (edgeDegree U v : ℤ) - edgeDegree T v
      else (edgeDegree T v : ℤ) - edgeDegree U v) = unitFlow x y v := by
    have point (e : G.edgeSet) : signed side U e v - signed side T e v =
        if e ∈ D then w e v else 0 := by
      by_cases h : e ∈ D <;> simp [U,w,signed,h]
    have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset G.edgeSet)) rfl (fun e _ => point e)
    rw [Finset.sum_sub_distrib,signed_sum,signed_sum,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,flow] at eq
    split_ifs at eq ⊢ <;> omega
  refine ⟨U,?_,y,ne,?_,?_,?_⟩
  · intro e h
    rcases Finset.mem_union.mp h with a | a
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp a).1
    · exact Finset.mem_union_right _ (Finset.mem_inter.mp a).1
  · have h := step x
    rw [ite_eq_left left,unitFlow,ite_eq_left rfl,ite_eq_right ne] at h
    omega
  · rw [sum] at loss
    have h := step y
    rw [unitFlow,ite_eq_right (Ne.symm ne),ite_eq_left rfl] at h
    by_cases hy : side y
    · left
      rw [ite_eq_left hy] at loss h
      exact ⟨hy,by omega,by omega⟩
    · right
      rw [ite_eq_right hy] at loss h
      exact ⟨hy,by omega,by omega⟩
  · intro v a b
    have h := step v
    rw [unitFlow,ite_eq_right a,ite_eq_right b] at h
    split at h <;> omega

end SchauzAbsence.Exchange
