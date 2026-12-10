module

public import SchauzAbsence.SpecGate
public import SchauzAbsence.Vizing
public import SchauzAbsence.KernelOnline
public import SchauzAbsence.DenseFamily
public import SchauzAbsence.HighGirthBipartite
public import SchauzAbsence.GirthLobes
public import SchauzAbsence.EditDistance
public import SchauzAbsence.UniqueColorable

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

abbrev AllResultsStmt : Prop := SpecGate.AllResultsStmt.{u}

theorem all_results : AllResultsStmt.{u} :=
  ⟨@appendixA.{u},@offline_le_online.{u},@lemma3_1.{u},@lemma3_2.{u},theorem1,lemma4_1,theorem2,@lemma5_1.{u},
    theorem3a,theorem3b,theorem3c⟩

end SchauzAbsence.FinalTheorem
