module

public import SchauzAbsence.Rounding

@[expose] public section

namespace SchauzAbsence.Transition

open SpecGate
open scoped Classical BigOperators

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ceiling {d t e k b : ℕ} (low : d*k < t*e+d) (bound : t*e ≤ d*b) : k ≤ b := by
  by_contra! h
  have le := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at le
  omega

theorem weight_bound (S : SimpleGraph V) (Z : Finset V) (m : V → ℕ) (t : ℕ) :
    maxWeight S Z m t ≤ t*Zᶜ.card := by
  apply Finset.sup_le
  intro T hT
  have matchT : BMatching Z m t T := (Finset.mem_filter.mp hT).2
  calc
    incidenceWeight Z T ≤ ∑ _v ∈ Zᶜ, t := by
      refine Finset.sum_le_sum ?_
      intro v hv
      simpa only [portCapacity,ite_eq_right (Finset.mem_compl.mp hv)] using matchT v
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]

theorem transition_matching : TransitionMatchingStmt.{u} := by
  classical
  intro V _ _ S Z m d t bip centers degrees ht td dt
  obtain ⟨T,near⟩ := Rounding.proportional (by omega) td S bip
  have deg (v : V) : S.degree v ≤ d := by
    by_cases hv : v ∈ Z
    · have := degrees v hv
      omega
    · exact (centers v hv).le
  have atMost (v : V) : edgeDegree T v ≤ t :=
    ceiling (near v).1 ((Nat.mul_le_mul_left t (deg v)).trans_eq (Nat.mul_comm t d))
  have rest (v : V) : edgeDegree Tᶜ v ≤ d-t := by
    have eq := congrArg (fun x => d*x) (Split.split_count T v)
    rw [Nat.mul_add] at eq
    have lt := (near v).2
    have a : d*edgeDegree Tᶜ v < (d-t)*S.degree v+d := by
      rw [Nat.sub_mul]
      omega
    exact ceiling a ((Nat.mul_le_mul_left (d-t) (deg v)).trans_eq (Nat.mul_comm _ _))
  have full (y : V) (hy : y ∉ Z) : edgeDegree T y = t := by
    have eq := (Split.split_count T y).trans (centers y hy)
    have a := atMost y
    have b := rest y
    omega
  have feasible : BMatching Z m t T := by
    intro v
    by_cases h : v ∈ Z
    · rw [portCapacity,ite_eq_left h]
      refine le_min (atMost v) (ceiling (near v).1 ?_)
      have eq := degrees v h
      have a : m v ≤ 2*t := by omega
      have le : m v*d ≤ d*t + 2*m v*t := by
        by_cases lo : d ≤ 2*t
        · nlinarith [Nat.mul_le_mul_left (m v) lo]
        · have first := Nat.mul_le_mul_right (d-2*t) (show 2*m v ≤ d by omega)
          have second := Nat.mul_le_mul_left d (show d-2*t ≤ 2*t by omega)
          have sub : d - 2*t + 2*t = d := by omega
          nlinarith [congrArg (fun x => x*m v) sub]
      rw [Nat.mul_sub]
      exact Nat.le_sub_of_add_le (by nlinarith [congrArg (fun x => t*x) eq, le])
    · rw [portCapacity,ite_eq_right h]
      exact atMost v
  have W : maxWeight S Z m t = t*Zᶜ.card := by
    refine (weight_bound S Z m t).antisymm ?_
    have w : incidenceWeight Z T = t*Zᶜ.card := by
      unfold incidenceWeight
      calc
        _ = ∑ _y ∈ Zᶜ, t := Finset.sum_congr rfl (fun y hy => full y (Finset.mem_compl.mp hy))
        _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    rw [← w]
    exact Finset.le_sup (f := incidenceWeight Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ T,feasible⟩)
  refine ⟨⟨T,feasible,full,rest⟩,W,?_⟩
  have no : (∑ z ∈ Z, (m z - 2*t)) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have := degrees z hz
    omega
  rw [repairFormula,no,W,zero_add,Nat.sub_self]

end SchauzAbsence.Transition
