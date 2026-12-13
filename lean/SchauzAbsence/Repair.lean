module

public import SchauzAbsence.Glue

@[expose] public section

namespace SchauzAbsence.Repair

open SpecGate Connector Glue
open scoped Classical BigOperators

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {S : SimpleGraph W} {P : Fin 3 → Finset ℕ}
    {d t : ℕ}

theorem unused (f : S.edgeSet → ℕ)
    (small : ∀ e, f e < d+2*t) (proper : ∀ e a, Meet e.val a.val → f e = f a → e = a)
    (z : W) (L : Finset S.edgeSet) (avoid : ∀ e, z ∈ e.val → f e ∉ P 2)
    (cut : ∀ e, z ∈ e.val → (f e ∈ Deletion.double P ↔ e ∈ L)) :
    (used S f z).card = S.degree z ∧ ((used S f z) ∩ Deletion.double P).card = edgeDegree L z ∧
    ∀ a ∈ used S f z, a < d+2*t ∧ a ∉ P 2 := by
  classical
  let T := Finset.univ.filter fun e : S.edgeSet => z ∈ e.val
  let U := L.filter fun e => z ∈ e.val
  have inj : Set.InjOn f (↑T) :=
    fun e he a ha => proper e a ⟨z,(Finset.mem_filter.mp he).2,(Finset.mem_filter.mp ha).2⟩
  have sub : (U : Set S.edgeSet) ⊆ T :=
    fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have eq : used S f z ∩ Deletion.double P = U.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨h,b⟩ := Finset.mem_inter.mp ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      have hz := (Finset.mem_filter.mp he).2
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨(cut _ hz).mp b,hz⟩,rfl⟩
    · intro ha
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hl,hz⟩ := Finset.mem_filter.mp he
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨e,sub he,rfl⟩,(cut _ hz).mpr hl⟩
  refine ⟨(Finset.card_image_of_injOn inj).trans (Join.incidence_card S z),?_,?_⟩
  · rw [eq]
    exact Finset.card_image_of_injOn (inj.mono sub)
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨small _,avoid _ (Finset.mem_filter.mp he).2⟩

theorem theorem4_repair : Theorem4_RepairStmt.{u} := by
  classical
  intro W V Z _ _ _ _ _ S G d t root X _ _ H R J P c₀ ht td B C sep
  let roots := Finset.univ.image root
  let m := Function.extend root (fun i => (R i).card) (fun _ => 0)
  let ρ := repairFormula S roots m t
  have hz (i : Z) : root i ∈ roots := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have center (v : W) (h : v ∉ roots) := J.centers v (fun i eq => h (eq ▸ hz i))
  have degree (v : W) (h : v ∈ roots) : S.degree v + 2*m v = d := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    unfold m
    rw [J.distinct.extend_apply]
    exact J.degrees i
  have independent (v : W) (hv : v ∈ roots) (w : W) (hw : w ∈ roots) : ¬S.Adj v w := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact J.independent i j
  obtain ⟨E,L,inner,links,deg,charge⟩ :=
    Optimizer.special_selection S roots m d t J.bip independent center degree ht td
  obtain ⟨f,small,proper,free,cut⟩ := connector B roots C.side E L inner links deg
  let k (i : Z) := (R i).card + edgeDegree L (root i) - 2*t
  have total : (∑ i, k i) ≤ ρ := by
    unfold roots at charge
    rw [Finset.sum_image J.distinct.injOn] at charge
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) charge
    intro i _
    unfold m
    rw [J.distinct.extend_apply]
  have paint (i : Z) : Nonempty (Local (t := t) J C f k i) := by
    have avoid (e : S.edgeSet) (he : root i ∈ e.val) : f e ∉ P 2 := by
      have h := free e _ he
      rw [ite_eq_left (hz i)] at h
      exact h
    obtain ⟨card,usedL,legal⟩ := unused (P := P) f small proper (root i) L avoid (cut _ (hz i))
    have atRoot : edgeDegree (E ∪ L) (root i) = edgeDegree L (root i) := by
      unfold edgeDegree
      congr 1
      ext e
      simp only [Finset.mem_filter,Finset.mem_union]
      exact ⟨fun h => ⟨h.1.resolve_left (fun a => inner e a _ h.2 (hz i)),h.2⟩,
        fun h => ⟨.inr h.1,h.2⟩⟩
    have room : (used S f (root i)).card ≤ d-t + edgeDegree L (root i) := by
      have eq := Split.split_count (E ∪ L) (root i)
      rw [atRoot] at eq
      have := (deg (root i)).2.2
      omega
    have len : (used S f (root i)).card + 2*Fintype.card ↥(R i) = d := by
      rw [card,Fintype.card_coe,J.degrees]
    have plan := SpokePlan.make ↥(R i) B _ len (deg (root i)).2.1 room usedL legal
    rw [Fintype.card_coe] at plan
    obtain ⟨p⟩ := plan
    obtain ⟨parts⟩ := Piece.components (J.factors i) (J.label i) (J.cuts i) (J.reaches i)
      (sep i) (C.piece i)
    exact Piece.prepare (J.factors i) (J.label i) (J.cuts i) parts B ht td p
  let A (i) := Classical.choice (paint i)
  obtain ⟨c,core,embed⟩ := liftSets J C f k A
  have central (v) : c (J.core v) = P (if v ∈ roots then 2 else (C.side v).castSucc) := by
    rw [core]
    split
    · rename_i a
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      exact C.roots i
    · rename_i a
      exact C.centers v (fun i eq => a (eq ▸ hz i))
  have length (v) : (c v).card = t ∧ c v ⊆ Finset.range (d+2*t) := by
    rcases J.vertices v with ⟨y,rfl⟩ | ⟨i,x,rfl⟩
    · rw [central]
      exact ⟨B.size _,B.inside _⟩
    · rw [embed]
      exact ⟨((A i).modified x).1,((A i).modified x).2.1⟩
  have adjacent (x y) (h : G.Adj x y) : Disjoint (c x) (c y) := by
    rcases J.edges _ _ h with ⟨a,b,adj,rfl,rfl⟩ | ⟨i,a,b,adj,rfl,rfl⟩
    · rw [central,central]
      apply B.disjoint
      split_ifs with ha hb
      · exact False.elim (independent _ ha _ hb adj)
      · exact Ne.symm (cast_ne _)
      · exact cast_ne _
      · exact fun eq => C.side.valid adj (Fin.castSucc_injective _ eq)
    · rw [embed,embed]
      exact ((A i).valid a b adj).2.2.2
  have play : HasAvoidingEdgeColoring G c (d+2*t) :=
    schedule J C f k A c embed small proper (fun e v hv => by rw [central]; exact free e v hv)
  have valid : ValidRepair G t (d+2*t) c := ⟨⟨fun v => (length v).1.le,adjacent⟩,length,play⟩
  have lower := Deletion.theorem4_deletion S G d t root X H R J P c₀ ht td B C
  obtain ⟨upper,ports⟩ := changes J C f k A c core embed
  have eq : deletionCost c₀ c = ρ := (upper.trans total).antisymm (lower c play)
  refine ⟨?_,⟨c,valid,eq,ports⟩,lower⟩
  let D := {r | ∃ a, ValidRepair G t (d+2*t) a ∧ deletionCost c₀ a = r}
  have h : ρ ∈ D := ⟨c,valid,eq⟩
  obtain ⟨a,ha,he⟩ := Nat.sInf_mem (s := D) ⟨_,h⟩
  exact (Nat.sInf_le (s := D) h).antisymm ((lower a ha.2.2).trans_eq he)

end SchauzAbsence.Repair
