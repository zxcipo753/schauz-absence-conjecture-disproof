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

theorem theorem2_full_rfl : Theorem2_FullStmt =
    (∀ t d g : ℕ, 1 ≤ t → 2*t + 1 ≤ d → 3 ≤ g → ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    let _ := fin
    let _ := dec
    ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
    chiAvoid t G = d + 2*t + 1 ∧ chiOnline t G = d + 2*t + 1 ∧
    (4*t + 1 ≤ d → ProperAttainment G t (d + 2*t + 1))) := rfl

theorem theorem2_full_export : (theorem2_full : Theorem2_FullStmt) = theorem2_full := rfl

theorem prop4_1_join_rfl : Prop4_1_JoinStmt.{u} =
    (∀ {W V Z : Type u} [Fintype W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i))),
    Joined S G d root X H R → IsRegular G d ∧ G.Connected ∧ ChromaticNumberEq G 3 ∧
      IsClassTwo G ∧ ∀ t : ℕ, chiOnline t G = d + 2*t + 1) := rfl

theorem prop4_1_join_export : (@prop4_1_join.{u} : Prop4_1_JoinStmt.{u}) = @prop4_1_join.{u} := rfl

theorem prop7_1_palette_rfl : Prop7_1_PaletteStmt.{u} =
    ((∀ {I J K : Type u} [Fintype I] [Fintype J] (group : J → K)
      (active : J → I → Prop) (partner : J → I → I),
    let d := Fintype.card I
    let H := Fintype.card J
    let G := centerGraph group active partner
    let L := totalDeficit G d
    Odd H → ∀ Φ : TotalColoring G (d+2),
      (3*H+1)*numVertexColors Φ + L + 2*(H-1) ≥ d) ∧
  (∀ d : ℕ, Even d → 12 ≤ d → ∀ Φ : TotalColoring (threeCenterGraph d) (d+2),
    8*numVertexColors Φ + 4 ≥ d)) := rfl

theorem prop7_1_palette_export : (@prop7_1_palette.{u} : Prop7_1_PaletteStmt.{u}) = @prop7_1_palette.{u} := rfl

theorem lemma7_1_split_rfl : Lemma7_1_SplitStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V)
    (Q P R : SimpleGraph V) (d b c : ℕ), SplitInput A B Q P R d b c →
    (∀ v ∈ A ∪ B, d + 2*c ≤ 2*Q.degree v) →
      ∃ T : Finset Q.edgeSet,
        (∀ v, edgeDegree T v + P.degree v = b ∧ edgeDegree Tᶜ v + R.degree v = b) ∧
        IsRegular (completedPart P T) b ∧ (completedPart P T).IsBipartite ∧
        IsRegular (completedPart R Tᶜ) b ∧ (completedPart R Tᶜ).IsBipartite) := rfl

theorem lemma7_1_split_export : (@lemma7_1_split.{u} : Lemma7_1_SplitStmt.{u}) = @lemma7_1_split.{u} := rfl

theorem lemma7_1_sharpness_rfl : Lemma7_1_SharpnessStmt =
    (∀ c : ℕ, 1 ≤ c →
    let m := 2*c-1
    let d := 2*m
    let A := sharpShore c false
    let B := sharpShore c true
    let Q := sharpQ c
    let P := sharpOutside c false
    let R := sharpOutside c true
    SplitInput A B Q P R d m c ∧
      (∀ v ∈ A ∪ B, Q.degree v = d/2 + c - 1) ∧ ¬SplitCompletion Q P R m) := rfl

theorem lemma7_1_sharpness_export : (lemma7_1_sharpness : Lemma7_1_SharpnessStmt) = lemma7_1_sharpness := rfl

theorem theorem6_lower_rfl : Theorem6_LowerStmt.{u} =
    ((∀ {I J K : Type u} [Fintype I] [Fintype J] [Fintype K]
      (group : J → K) (active : J → I → Prop) (partner : J → I → I),
    let d := Fintype.card I
    let H := Fintype.card J
    let G := centerGraph group active partner
    let L := totalDeficit G d
    let M := (d-L)/2 + groupLoss group - 2*H
    Odd H →
      (∀ (name : (Bool ⊕ K) ↪ Fin (d+2)) (Φ : TotalColoring G (d+2)),
        M ≤ editCount Φ (name ∘ groupKind group)) ∧
      (IsUniquelyKColorable G (Fintype.card K+2) →
        ∀ (f : G.Coloring (Fin (Fintype.card K+2))) (ι : Fin (Fintype.card K+2) ↪ Fin (d+2))
          (Φ : TotalColoring G (d+2)), M ≤ editCount Φ (ι ∘ f))) ∧
  (∀ d : ℕ, Even d → 12 ≤ d → ∀ (f : (threeCenterGraph d).Coloring (Fin 3))
    (ι : Fin 3 ↪ Fin (d+2)) (Φ : TotalColoring (threeCenterGraph d) (d+2)),
    d/2 - 5 ≤ editCount Φ (ι ∘ f))) := rfl

theorem theorem6_lower_export : (@theorem6_lower.{u} : Theorem6_LowerStmt.{u}) = @theorem6_lower.{u} := rfl

theorem transition_matching_rfl : TransitionMatchingStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    (Z : Finset V) (m : V → ℕ) (d t : ℕ), S.IsBipartite →
    (∀ y ∉ Z, S.degree y = d) → (∀ z ∈ Z, S.degree z + 2*m z = d) →
    1 ≤ t → t ≤ d → d ≤ 4*t →
      (∃ T : Finset S.edgeSet, BMatching Z m t T ∧
        (∀ y ∉ Z, edgeDegree T y = t) ∧ (∀ v, edgeDegree Tᶜ v ≤ d-t)) ∧
      maxWeight S Z m t = t*Zᶜ.card ∧ repairFormula S Z m t = 0) := rfl

theorem transition_matching_export : (@transition_matching.{u} : TransitionMatchingStmt.{u}) = @transition_matching.{u} := rfl

theorem typical_count_rfl : TypicalCountStmt.{u} =
    (∀ {V I : Type u} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (d B : ℕ) (f₀ : G.Coloring (Fin (d+2))) (A U : I → Finset V),
    (∀ v, G.degree v ≤ d) →
    (∀ i, A i ⊆ U i) → (∀ i, (U i).card ≤ B) →
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ U i) →
    (∀ i, ∀ Φ : TotalColoring G (d+2), ∃ x ∈ A i, Φ.vColor x ≠ f₀ x) →
    let r := (Fintype.card I : ℝ) / (4*((d+2 : ℕ) : ℝ)^B)
    let Ω := (Finset.univ : Finset (G.Coloring (Fin (d+2))))
    Ω.Nonempty ∧ (∀ Φ : TotalColoring G (d+2), Fintype.card I ≤ editCount Φ f₀) ∧
      ((nearColorings G (d+2) r).card : ℝ) ≤ Real.exp (-r) * (Ω.card : ℝ)) := rfl

theorem typical_count_export : (@typical_count.{u} : TypicalCountStmt.{u}) = @typical_count.{u} := rfl

theorem theorem4_deletion_rfl : Theorem4_DeletionStmt.{u} =
    (∀ {W V Z : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d t : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    1 ≤ t → t ≤ d → RoundBlocks t (d+2*t) P → Canonical J P c₀ →
    ∀ c : AbsenceAssignment V, HasAvoidingEdgeColoring G c (d+2*t) →
      repairFormula S (Finset.univ.image root)
        (Function.extend root (fun i => (R i).card) (fun _ => 0)) t ≤ deletionCost c₀ c) := rfl

theorem theorem4_deletion_export : (@theorem4_deletion.{u} : Theorem4_DeletionStmt.{u}) = @theorem4_deletion.{u} := rfl

theorem special_selection_rfl : SpecialSelectionStmt.{u} =
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    (Z : Finset V) (m : V → ℕ) (d t : ℕ), S.IsBipartite →
    (∀ z ∈ Z, ∀ w ∈ Z, ¬S.Adj z w) →
    (∀ y ∉ Z, S.degree y = d) → (∀ z ∈ Z, S.degree z + 2*m z = d) →
    1 ≤ t → t ≤ d →
    ∃ R L : Finset S.edgeSet, (∀ e ∈ R, ∀ v ∈ e.val, v ∉ Z) ∧
      (∀ e ∈ L, ∃ z ∈ Z, z ∈ e.val) ∧
      (∀ v, edgeDegree R v ≤ t ∧ edgeDegree L v ≤ t ∧ edgeDegree (R ∪ L)ᶜ v ≤ d-t) ∧
      (∑ z ∈ Z, (m z + edgeDegree L z - 2*t)) ≤ repairFormula S Z m t) := rfl

theorem special_selection_export : (@special_selection.{u} : SpecialSelectionStmt.{u}) = @special_selection.{u} := rfl

theorem theorem4_repair_rfl : Theorem4_RepairStmt.{u} =
    (∀ {W V Z : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d t : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    1 ≤ t → t ≤ d → RoundBlocks t (d+2*t) P → ∀ C : Canonical J P c₀,
    (∀ i, ∀ e ∈ R i, ∀ a ∈ R i, ∀ x ∈ e, ∀ y ∈ a, (H i).Reachable x y → e = a) →
    let ρ := repairFormula S (Finset.univ.image root)
      (Function.extend root (fun i => (R i).card) (fun _ => 0)) t
    repairCost G t (d+2*t) c₀ = ρ ∧
      (∃ c, ValidRepair G t (d+2*t) c ∧ deletionCost c₀ c = ρ ∧
        ∀ v, c v ≠ c₀ v → (c₀ v \ c v).card = 1 ∧
          ∃ i x, J.embed i (some x) = v ∧ IsPort (R i) x ∧ C.piece i x = 0) ∧
      ∀ c, HasAvoidingEdgeColoring G c (d+2*t) → ρ ≤ deletionCost c₀ c) := rfl

theorem theorem4_repair_export : (@theorem4_repair.{u} : Theorem4_RepairStmt.{u}) = @theorem4_repair.{u} := rfl

theorem cor5_1_transition_rfl : Cor5_1_TransitionStmt.{u} =
    ((∀ {W V Z : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d t : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    1 ≤ t → t ≤ d → RoundBlocks t (d+2*t) P → Canonical J P c₀ →
    (∀ i, ∀ e ∈ R i, ∀ a ∈ R i, ∀ x ∈ e, ∀ y ∈ a, (H i).Reachable x y → e = a) →
    d ≤ 4*t → repairCost G t (d+2*t) c₀ = 0 ∧ ValidRepair G t (d+2*t) c₀) ∧
    (∀ d t g : ℕ, 1 ≤ t → 4*t < d → 3 ≤ g → TransitionExample d t g)) := rfl

theorem cor5_1_transition_export : (@cor5_1_transition.{u} : Cor5_1_TransitionStmt.{u}) = @cor5_1_transition.{u} := rfl

theorem theorem5_typical_rfl : Theorem5_TypicalStmt =
    (∀ d g : ℕ, 5 ≤ d → 3 ≤ g →
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ N₀ : ℕ,
      ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
      let _ := fin
      let _ := dec
      ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧
        IsClassTwo G ∧ GirthGe G g ∧ N₀ ≤ Fintype.card V ∧
        ∃ (f₀ : G.Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d+2)) (δ : ℕ),
          let n := (Fintype.card V : ℝ)
          let Ω := (Finset.univ : Finset (G.Coloring (Fin (d+2))))
          EditDistanceEq G (d+2) (ι ∘ f₀) δ ∧ α*n ≤ δ ∧ Ω.Nonempty ∧
          ((nearColorings G (d+2) (α*n)).card : ℝ) ≤ Real.exp (-β*n) * (Ω.card : ℝ)) := rfl

theorem theorem5_typical_export : (theorem5_typical : Theorem5_TypicalStmt) = theorem5_typical := rfl

theorem theorem6_three_rfl : Theorem6_ThreeStmt =
    (∀ d : ℕ, Even d → 12 ≤ d →
    ∀ (f₀ : (threeCenterGraph d).Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d+2)),
      EditDistanceEq (threeCenterGraph d) (d+2) (ι ∘ f₀) (d/2-5) ∧
      ∃ Φ : TotalColoring (threeCenterGraph d) (d+2), editCount Φ (ι ∘ f₀) = d/2-5 ∧
        ∀ v, Φ.vColor v ≠ ι (f₀ v) → ∃ i, (threeCoordinates d).symm v = .inl (false,i)) := rfl

theorem theorem6_three_export : (theorem6_three : Theorem6_ThreeStmt) = theorem6_three := rfl

theorem theorem6_sharp_rfl : Theorem6_SharpStmt.{u} =
    (Theorem6_LowerStmt.{u} ∧ Theorem6_ThreeStmt ∧ Theorem6_GroupedLowerStmt ∧
    ∀ k d : ℕ, 3 ≤ k → 6 ∣ d →
      let p := k-2
      let H := groupH p
      let L := groupedDeficit p
      let G := groupedGraph p d
      let M := (d-L)/2 + groupLoss (fun z : GroupCenter p => z.1) - 2*H
      14*(H+1) ≤ d →
      G.Connected ∧ maxDegree G = d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
      totalDeficit G d = L ∧
        ∀ (f₀ : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)),
          EditDistanceEq G (d+2) (ι ∘ f₀) M ∧
          ∃ Φ : TotalColoring G (d+2), editCount Φ (ι ∘ f₀) = M ∧
            ∀ v, Φ.vColor v ≠ ι (f₀ v) → ∃ i, v = .inl (false,i)) := rfl

theorem theorem6_sharp_export : (@theorem6_sharp.{u} : Theorem6_SharpStmt.{u}) = @theorem6_sharp.{u} := rfl

theorem theorem6_grouped_lower_rfl : Theorem6_GroupedLowerStmt =
    (∀ k d : ℕ, 3 ≤ k → 6 ∣ d →
    let p := k-2
    let H := groupH p
    let L := groupedDeficit p
    let G := groupedGraph p d
    let M := (d-L)/2 + groupLoss (fun z : GroupCenter p => z.1) - 2*H
    12*(H+1) ≤ d →
    G.Connected ∧ maxDegree G = d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
    totalDeficit G d = L ∧
      ∀ (f₀ : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)) (Φ : TotalColoring G (d+2)),
        M ≤ editCount Φ (ι ∘ f₀)) := rfl

theorem theorem6_grouped_lower_export : (theorem6_grouped_lower : Theorem6_GroupedLowerStmt) = theorem6_grouped_lower := rfl

theorem all_results_rfl : FinalTheorem.AllResultsStmt.{u} = SpecGate.AllResultsStmt.{u} := rfl

theorem verified_bundle : SpecGate.AllResultsStmt.{u} := FinalTheorem.all_results.{u}

end SchauzAbsence.Audit
