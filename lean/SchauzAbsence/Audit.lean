module

public import SchauzAbsence.SpecGate
public import SchauzAbsence.FinalTheorem

@[expose] public section

namespace SchauzAbsence.Audit

open SchauzAbsence.SpecGate SchauzAbsence.FinalTheorem
open scoped Classical BigOperators

universe u

theorem appendixA_rfl : AppendixA_VizingStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    chromaticIndex G ≤ maxDegree G + 1) := rfl

theorem appendixA_export : (@appendixA.{u} : AppendixA_VizingStmt.{u}) = @appendixA.{u} := rfl

theorem offline_le_online_rfl : OfflineLeOnlineStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (t : ℕ) (G : SimpleGraph V),
    chiAvoid t G ≤ chiOnline t G) := rfl

theorem offline_le_online_export : (@offline_le_online.{u} : OfflineLeOnlineStmt.{u}) = @offline_le_online.{u} := rfl

theorem lemma3_1_rfl : Lemma3_1_RoundsStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : LineDigraph G) (d t : ℕ), IsKernelPerfect D → OutDegLe D d →
      chiOnline t G ≤ d + 2 * t + 1) := rfl

theorem lemma3_1_export : (@lemma3_1.{u} : Lemma3_1_RoundsStmt.{u}) = @lemma3_1.{u} := rfl

theorem lemma3_2_rfl : Lemma3_2_ApexStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (d m : ℕ)
    (i₀ : Fin d) (P : OneFactorization H d) (R : Finset (Sym2 V)),
    IsRegular H d → H.IsBipartite → R ⊆ P.factor i₀ → R.card = m → 1 ≤ 2*m → 2*m ≤ d →
      ∃ D : LineDigraph (apexGraph H R), IsKernelPerfect D ∧ OutDegLe D d ∧
        ∀ e : (apexGraph H R).edgeSet, none ∈ e.val → (outNeighbors D e).card ≤ 2*m - 1) := rfl

theorem lemma3_2_export : (@lemma3_2.{u} : Lemma3_2_ApexStmt.{u}) = @lemma3_2.{u} := rfl

theorem theorem1_rfl : Theorem1_DenseStmt =
    ((∀ t d : ℕ, 1 ≤ t → Even d → 2*t < d →
    let G := denseGraph d
    IsRegular G d ∧ IsKVertexConnected G d ∧ IsClassTwo G ∧
    chiAvoid t G = d + 2*t + 1 ∧ chiOnline t G = d + 2*t + 1 ∧
    chromaticIndex G + 2*t = d + 2*t + 1 ∧ (4*t < d → ProperAttainment G t (d + 2*t + 1))) ∧
  (maxDegree (denseGraph 4) = 4 ∧ chiAvoid 1 (denseGraph 4) = 7 ∧
    chiOnline 1 (denseGraph 4) = 7 ∧ chiAvoid 1 (denseGraph 4) ≠ maxDegree (denseGraph 4) + 2*1)) := rfl

theorem theorem1_export : (theorem1 : Theorem1_DenseStmt) = theorem1 := rfl

theorem lemma4_1_rfl : Lemma4_1_AlgebraStmt =
    (∀ d g : ℕ, 2 ≤ d → 3 ≤ g → ∃ n : ℕ, ∃ H : SimpleGraph (Fin n),
    H.Connected ∧ IsRegular H d ∧ H.IsBipartite ∧ GirthGe H g ∧ Nonempty (OneFactorization H d)) := rfl

theorem lemma4_1_export : (lemma4_1 : Lemma4_1_AlgebraStmt) = lemma4_1 := rfl

theorem theorem2_rfl : Theorem2_GirthStmt =
    (∀ t d g : ℕ, 1 ≤ t → 2*t + 2 ≤ d → 3 ≤ g → ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI := fin
    letI := dec
    ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
    chiAvoid t G = d + 2*t + 1 ∧ chiOnline t G = d + 2*t + 1 ∧
    (4*t + 2 ≤ d → ProperAttainment G t (d + 2*t + 1))) := rfl

theorem theorem2_export : (theorem2 : Theorem2_GirthStmt) = theorem2 := rfl

theorem lemma5_1_rfl : Lemma5_1_EditsStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : G.Subgraph)
    (q : ℕ) (f₀ : V → Fin q) (M : Fin q → ℕ) (Φ : TotalColoring G q),
    (∀ c, CapacityBound F f₀ c (M c)) →
    (subEdges F).card ≤ (∑ c, M c) + localEditCount F Φ f₀ ∧
    localEditCount F Φ f₀ ≤ editCount Φ f₀) := rfl

theorem lemma5_1_export : (@lemma5_1.{u} : Lemma5_1_EditsStmt.{u}) = @lemma5_1.{u} := rfl

theorem theorem3a_rfl : Theorem3a_EvenPinsStmt =
    (∀ d g : ℕ, Even d → 4 ≤ d → 3 ≤ g → ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI := fin
    letI := dec
    ∃ G : SimpleGraph V, Odd (Fintype.card V) ∧ G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
    ∃ (f₀ : G.Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d + 2)),
      EditDistanceEq G (d + 2) (ι ∘ f₀) (d / 2 - 2)) := rfl

theorem theorem3a_export : (theorem3a : Theorem3a_EvenPinsStmt) = theorem3a := rfl

theorem theorem3b_rfl : Theorem3b_OddPinsStmt =
    (∀ m d g h : ℕ, d = 2*m + 1 → 7 ≤ d → 3 ≤ g → Even h → 2 ≤ h →
    ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
      letI := fin
      letI := dec
      ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
      ∃ (f₀ : G.Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d + 2)),
        EditDistanceEq G (d + 2) (ι ∘ f₀) ((m - 2) * ((d - 2)*h + 2))) := rfl

theorem theorem3b_export : (theorem3b : Theorem3b_OddPinsStmt) = theorem3b := rfl

theorem theorem3c_rfl : Theorem3c_UniqueStmt =
    ((∀ k D₀ : ℕ, 3 ≤ k → ∃ d ≥ D₀, ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI := fin
    letI := dec
    ∃ G : SimpleGraph V, G.Connected ∧ maxDegree G = d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
    ¬HasRestrictedTotalColoring G (d + 2) k ∧
    ∀ (f₀ : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d + 2)) (Φ : TotalColoring G (d + 2)),
      d ≤ 2 * editCount Φ (ι ∘ f₀) + 27*k) ∧
    (∀ d : ℕ, Even d → 12 ≤ d →
      let G := threeCenterGraph d
      G.Connected ∧ IsRegular G d ∧ IsUniquelyKColorable G 3 ∧ IsClassTwo G ∧
        MinRestrictedTotalPaletteEq G 3 (d + 3))) := rfl

theorem theorem3c_export : (theorem3c : Theorem3c_UniqueStmt) = theorem3c := rfl

theorem all_results_rfl : FinalTheorem.AllResultsStmt.{u} = SpecGate.AllResultsStmt.{u} := rfl

theorem verified_bundle : SpecGate.AllResultsStmt.{u} := FinalTheorem.all_results.{u}

end SchauzAbsence.Audit
