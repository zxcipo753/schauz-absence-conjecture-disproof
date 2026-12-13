module

public import SchauzAbsence.SpecGate
public import SchauzAbsence.Vizing
public import SchauzAbsence.KernelOnline
public import SchauzAbsence.DenseFamily
public import SchauzAbsence.HighGirthBipartite
public import SchauzAbsence.GirthLobes
public import SchauzAbsence.EditDistance
public import SchauzAbsence.UniqueColorable
public import SchauzAbsence.Assembly
public import SchauzAbsence.Boundary
public import SchauzAbsence.BipartiteEdges
public import SchauzAbsence.Join
public import SchauzAbsence.Palette
public import SchauzAbsence.Allocation
public import SchauzAbsence.Split
public import SchauzAbsence.Sharpness
public import SchauzAbsence.EditLower
public import SchauzAbsence.CycleRound
public import SchauzAbsence.Rounding
public import SchauzAbsence.Transition
public import SchauzAbsence.Typical
public import SchauzAbsence.Deficiency
public import SchauzAbsence.Deletion
public import SchauzAbsence.Exchange
public import SchauzAbsence.Optimizer
public import SchauzAbsence.Connector
public import SchauzAbsence.SpokePlan
public import SchauzAbsence.Piece
public import SchauzAbsence.Glue
public import SchauzAbsence.Repair
public import SchauzAbsence.Threshold
public import SchauzAbsence.Fibers
public import SchauzAbsence.Names
public import SchauzAbsence.FanBlock
public import SchauzAbsence.Obstruction
public import SchauzAbsence.BlockColor
public import SchauzAbsence.TypicalFamily
public import SchauzAbsence.Rows
public import SchauzAbsence.RowSplit
public import SchauzAbsence.Slate
public import SchauzAbsence.Reservations
public import SchauzAbsence.CrossDates
public import SchauzAbsence.Calendar
public import SchauzAbsence.ThreeSharp
public import SchauzAbsence.Intervals
public import SchauzAbsence.CenterRounds
public import SchauzAbsence.GroupPlan
public import SchauzAbsence.Sharp

@[expose] public section

namespace SchauzAbsence.FinalTheorem

open SchauzAbsence.SpecGate

universe u

theorem appendixA : AppendixA_VizingStmt.{u} := @Vizing.appendixA.{u}
theorem offline_le_online : OfflineLeOnlineStmt.{u} := @KernelOnline.offline_le_online.{u}
theorem lemma3_1 : Lemma3_1_RoundsStmt.{u} := @KernelOnline.lemma3_1.{u}
theorem lemma3_2 : Lemma3_2_ApexStmt.{u} := @KernelOnline.lemma3_2.{u}
theorem theorem1 : Theorem1_DenseStmt := DenseFamily.theorem1
theorem lemma4_1 : Lemma4_1_AlgebraStmt := HighGirthBipartite.lemma4_1
theorem theorem2 : Theorem2_GirthStmt := GirthLobes.theorem2
theorem lemma5_1 : Lemma5_1_EditsStmt.{u} := @EditDistance.lemma5_1.{u}

theorem theorem3a : Theorem3a_EvenPinsStmt := EditDistance.theorem3a

theorem theorem3b : Theorem3b_OddPinsStmt := EditDistance.theorem3b

theorem theorem3c : Theorem3c_UniqueStmt := UniqueColorable.theorem3c

theorem theorem2_full : Theorem2_FullStmt := Boundary.theorem2_full

theorem prop4_1_join : Prop4_1_JoinStmt.{u} := @Join.prop4_1_join.{u}

theorem prop7_1_palette : Prop7_1_PaletteStmt.{u} := @Palette.prop7_1_palette.{u}

theorem lemma7_1_split : Lemma7_1_SplitStmt.{u} := @Split.lemma7_1_split.{u}

theorem lemma7_1_sharpness : Lemma7_1_SharpnessStmt := Sharpness.lemma7_1_sharpness

theorem theorem6_lower : Theorem6_LowerStmt.{u} := @EditLower.theorem6_lower.{u}

theorem transition_matching : TransitionMatchingStmt.{u} := @Transition.transition_matching.{u}

theorem typical_count : TypicalCountStmt.{u} := @Typical.typical_count.{u}

theorem theorem4_deletion : Theorem4_DeletionStmt.{u} := @Deletion.theorem4_deletion.{u}

theorem special_selection : SpecialSelectionStmt.{u} := @Optimizer.special_selection.{u}

theorem theorem4_repair : Theorem4_RepairStmt.{u} := @Repair.theorem4_repair.{u}

theorem cor5_1_transition : Cor5_1_TransitionStmt.{u} := @Threshold.cor5_1_transition.{u}

theorem theorem5_typical : Theorem5_TypicalStmt := TypicalFamily.theorem5_typical

theorem theorem6_three : Theorem6_ThreeStmt := ThreeSharp.theorem6_three

theorem theorem6_sharp : Theorem6_SharpStmt.{u} := @Sharp.theorem6_sharp.{u}

theorem theorem6_grouped_lower : Theorem6_GroupedLowerStmt := Sharp.theorem6_grouped_lower

abbrev AllResultsStmt : Prop := SpecGate.AllResultsStmt.{u}

theorem all_results : AllResultsStmt.{u} :=
  ⟨@appendixA.{u},@offline_le_online.{u},@lemma3_1.{u},@lemma3_2.{u},theorem1,lemma4_1,theorem2,@lemma5_1.{u},
    theorem3a,theorem3b,theorem3c,
    theorem2_full,
    @prop4_1_join.{u},
    @prop7_1_palette.{u},
    @lemma7_1_split.{u},
    lemma7_1_sharpness,
    @theorem6_lower.{u},
    @transition_matching.{u},
    @typical_count.{u},
    @theorem4_deletion.{u},
    @special_selection.{u},
    @theorem4_repair.{u},
    @cor5_1_transition.{u},
    theorem5_typical,
    theorem6_three,
    @theorem6_sharp.{u},
    theorem6_grouped_lower⟩

end SchauzAbsence.FinalTheorem
