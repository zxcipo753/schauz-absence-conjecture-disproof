module

public import SchauzAbsence.Calendar

@[expose] public section

namespace SchauzAbsence.ThreeSharp

open SpecGate Rows UniqueColorable
open scoped Classical BigOperators

variable {d : ℕ}

theorem activeSize (c : Fin 3) : pop (threeActive d c) = d/2 := by
  classical
  let start := intervalStart d c.val
  have room : start+d/2 ≤ d := by unfold start intervalStart; split_ifs <;> omega
  let f (x : Fin (d/2)) : Fin d := ⟨start+x.val,by omega⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have eq : Finset.univ.filter (threeActive d c) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    change (start ≤ x.val ∧ x.val < start+d/2) ↔ ∃ y, f y = x
    constructor
    · intro a
      exact ⟨⟨x.val-start,by omega⟩,Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨y,rfl⟩
      dsimp [f]
      omega
  rw [pop,eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

def u (r : Fin 2) (z : Fin 3) := r = 1 ∧ z = 2
def v (r : Fin 2) (z : Fin 3) := r = 1 ∧ z = 0
def side (z : Fin 3) := z = 1

theorem plan (even : Even d) (hd : 12 ≤ d) :
    Nonempty (Calendar.Plan (Three.system d hd) (Fin 2) (d/2-5) (d/2-1)) := by
  classical
  have x (z : Fin 3) : pop (fun r => u r z) = if z = 2 then 1 else 0 := by
    rw [as_sum,Fin.sum_univ_two]
    simp [u]
  have y (z : Fin 3) : pop (fun r => v r z) = if z = 0 then 1 else 0 := by
    rw [as_sum,Fin.sum_univ_two]
    simp [v]
  have active (z) : pop ((Three.system d hd).active z) = d/2 := activeSize z
  have left (r) : pop (u r) = if r = 1 then 1 else 0 := by
    rw [as_sum,Fin.sum_univ_three]
    simp [u]
  have right (r) : pop (v r) = if r = 1 then 1 else 0 := by
    rw [as_sum,Fin.sum_univ_three]
    simp [v]
  obtain ⟨s,hs⟩ := even
  refine ⟨{
    γ := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
    u := u, v := v, w := fun _ _ _ => False, sym := fun _ _ _ h => h
    center := fun _ _ h => False.elim (h rfl)
    idle := ?_, single := ?_, even := fun r => (left r).trans (right r).symm
    side := side, palette := ?_, small := ?_, centers := ?_, dense := ?_,
    roomU := ?_, roomV := ?_, cap := ?_, balance := ?_, space := ?_ }⟩
  · intro z
    change ¬u 0 z ∧ ¬v 0 z ∧ ∀ _ : Fin 3, ¬False
    simp [u,v]
  · intro r z
    have none : pop (fun _ : Fin 3 => False) = 0 := by simp [pop]
    rw [none]
    unfold u v
    split_ifs <;> omega
  · rw [Fintype.card_fin,Fintype.card_fin]; omega
  · rw [Fintype.card_fin,Fintype.card_fin]; omega
  · rw [Fintype.card_fin,Fintype.card_fin]; omega
  · intro r
    rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,left]
    split <;> omega
  · intro z
    rw [Fintype.card_fin,x,active]
    split <;> omega
  · intro z
    rw [Fintype.card_fin,y,active]
    split <;> omega
  · intro z
    unfold Calendar.rest
    rw [active,x,y]
    split_ifs <;> omega
  · simp only [Fin.sum_univ_three,Calendar.rest,active,x,y,Fintype.card_fin,side]
    norm_num
    omega
  · simp only [as_sum,Fin.sum_univ_three,Fintype.card_fin,side]
    norm_num
    omega

theorem theorem6_three : Theorem6_ThreeStmt := by
  classical
  intro d even hd f ι
  let S := Three.system d hd
  let e : threeCenterGraph d ≃g S.graph := SimpleGraph.Iso.comap (threeCoordinates d).symm S.graph
  let c := f.comp e.symm.toHom
  obtain ⟨P⟩ := plan even hd
  obtain ⟨Φ,eq,left⟩ := Calendar.attain P (Three.geometry even hd) (by decide : Fintype.card Unit+2=3)
    (Fintype.card_fin d) c ι
  let Ψ := EditDistance.restrictTotal e.toHom e.injective Φ
  have old (i) : c (e i) = f i := congrArg f (e.symm_apply_apply i)
  have diff (i) : Ψ.vColor i ≠ ι (f i) → Φ.vColor (e i) ≠ ι (c (e i)) := by
    rw [old]
    exact id
  have upper : editCount Ψ (ι ∘ f) ≤ editCount Φ (ι ∘ c) := by
    apply Finset.card_le_card_of_injOn e _ e.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff _ (Finset.mem_filter.mp hi).2⟩
  have lower := EditLower.three d even hd f ι
  have size := (upper.trans_eq eq).antisymm (lower Ψ)
  refine ⟨⟨⟨Ψ,size⟩,lower⟩,Ψ,size,?_⟩
  intro i hi
  exact left _ (diff i hi)

end SchauzAbsence.ThreeSharp
