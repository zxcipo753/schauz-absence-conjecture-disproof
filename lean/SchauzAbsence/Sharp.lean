module

public import SchauzAbsence.GroupPlan

@[expose] public section

namespace SchauzAbsence.Sharp

open SpecGate UniqueColorable Intervals
open scoped Classical

universe u

theorem theorem6_grouped_lower : Theorem6_GroupedLowerStmt := by
  classical
  intro k d hk div
  dsimp only
  intro hd
  let p := k-2
  have hp : 0 < p := by unfold p; omega
  obtain ⟨geom⟩ := geometry hp hd div
  let S := system p d hp hd
  have kc : Fintype.card (Fin p)+2 = k := by rw [Fintype.card_fin]; unfold p; omega
  obtain ⟨deficitEq,maxEq,cls⟩ := totals hp hd div
  refine ⟨Centers.connected S geom,maxEq,Centers.unique S geom kc,cls,deficitEq,?_⟩
  intro f ι
  have lower (Ψ : TotalColoring (groupedGraph p d) (d+2)) :
      GroupPlan.edits p d ≤ editCount Ψ (ι ∘ f) := by
    let name := (Centers.palette S geom kc f).toEmbedding.trans ι
    have eq : name ∘ groupKind S.group = ι ∘ f := by
      funext v
      have kind : groupKind S.group v = S.kind v := by rcases v with ⟨s,i⟩ | z <;> rfl
      rw [Function.comp_apply,kind]
      exact congrArg ι (Centers.rigid S geom kc f v).symm
    have low := EditLower.grouped S.group S.active S.partner (Fintype.card_fin d) (odd hp) name Ψ
    rw [eq] at low
    change (d-totalDeficit (groupedGraph p d) d)/2 + groupLoss S.group - 2*groupH p ≤ _ at low
    rw [deficitEq] at low
    exact low
  exact lower

theorem theorem6_sharp : Theorem6_SharpStmt.{u} := by
  classical
  refine ⟨EditLower.theorem6_lower,ThreeSharp.theorem6_three,theorem6_grouped_lower,?_⟩
  intro k d hk div
  dsimp only
  intro hd
  let p := k-2
  have hp : 0 < p := by unfold p; omega
  let a := atStripe (⟨0,hp⟩ : Fin p) 0
  obtain ⟨plan⟩ := GroupPlan.plan hp hd div a rfl
  have bound := GroupPlan.geometry_bound hd
  obtain ⟨geom⟩ := geometry hp bound div
  have kc : Fintype.card (Fin p)+2 = k := by rw [Fintype.card_fin]; unfold p; omega
  obtain ⟨connected,maxEq,unique,cls,deficitEq,lo⟩ := theorem6_grouped_lower k d hk div bound
  refine ⟨connected,maxEq,unique,cls,deficitEq,?_⟩
  intro f ι
  obtain ⟨Φ,cost,left⟩ := Calendar.attain plan geom kc (Fintype.card_fin d) f ι
  exact ⟨⟨⟨Φ,cost⟩,lo f ι⟩,Φ,cost,left⟩

end SchauzAbsence.Sharp
