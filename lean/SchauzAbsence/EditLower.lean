module

public import SchauzAbsence.Palette

@[expose] public section

namespace SchauzAbsence.EditLower

open SpecGate UniqueColorable UniqueColorable.Centers
open scoped Classical BigOperators

universe u

/-- An eligible matching loses all vertices of the excluded group. -/
theorem excluded {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : Finset G.edgeSet) (U : Finset V)
    (miss : ∀ e ∈ T, ∀ v ∈ U, v ∉ e.val)
    (dis : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) :
    2*T.card + U.card ≤ Fintype.card V := by
  let ends (e : G.edgeSet) := e.val.toFinset
  have pair : (T : Set G.edgeSet).PairwiseDisjoint ends := by
    intro e he f hf ne
    exact Finset.disjoint_left.mpr (fun v a b =>
      dis e he f hf ne ⟨v,Sym2.mem_toFinset.mp a,Sym2.mem_toFinset.mp b⟩)
  have sep : Disjoint (T.biUnion ends) U := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨e,he,mem⟩ := Finset.mem_biUnion.mp hv
    exact miss e he v hu (Sym2.mem_toFinset.mp mem)
  have two (e : G.edgeSet) : (ends e).card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  have le := Finset.card_le_univ ((T.biUnion ends) ∪ U)
  rw [Finset.card_union_of_disjoint sep,Finset.card_biUnion pair] at le
  simpa only [two,Finset.sum_const,smul_eq_mul,Nat.mul_comm T.card] using le

theorem grouped {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (group : J → K) (active : J → I → Prop) (partner : J → I → I)
    {d : ℕ} (hd : Fintype.card I = d) (odd : Odd (Fintype.card J)) (name : (Bool ⊕ K) ↪ Fin (d+2))
    (Φ : TotalColoring (centerGraph group active partner) (d+2)) :
    (d - totalDeficit (centerGraph group active partner) d)/2 +
      groupLoss group - 2*Fintype.card J ≤ editCount Φ (name ∘ groupKind group) := by
  classical
  let G := centerGraph group active partner
  let H := Fintype.card J
  let L := totalDeficit G d
  let f : CenterVertices I J → Fin (d+2) := name ∘ groupKind group
  obtain ⟨r,hr⟩ := odd
  change H = 2*r+1 at hr
  let N := d+r
  have order : Fintype.card (CenterVertices I J) = 2*N+1 := by
    rw [show Fintype.card (CenterVertices I J) = 2*d+H by simp [CenterVertices,hd,H]]
    dsimp [N]
    omega
  let a := name (.inl false)
  let b := name (.inl true)
  let set (k : K) := Finset.univ.filter (fun j => group j = k)
  let cost (k : K) := (set k).card/2
  let loss (c : Fin (d+2)) := ∑ k : K, if name (.inr k) = c then cost k else 0
  let bonus (x : ℕ) (c : Fin (d+2)) := (if a=c then x else 0) + (if b=c then x else 0)
  let M (c : Fin (d+2)) := if a=c ∨ b=c then H else N-loss c
  have ab : a ≠ b := fun e => Bool.false_ne_true (Sum.inl.inj (name.injective e))
  have zero (s : Bool) : loss (name (.inl s)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _
    exact ite_eq_right (fun h => by cases name.injective h)
  have group_eq (k : K) : loss (name (.inr k)) = cost k := by
    simp [loss,name.injective.eq_iff]
  have rest (c : Fin (d+2)) (h : ¬∃ k, name (.inr k) = c) : loss c = 0 :=
    Finset.sum_eq_zero (fun k _ => ite_eq_right (fun e => h ⟨k,e⟩))
  have cap (c : Fin (d+2)) : CapacityBound (⊤ : G.Subgraph) f c (M c) := by
    intro T _ avail dis
    by_cases shore : a=c ∨ b=c
    · unfold M
      rw [ite_eq_left shore]
      have side : ∃ s, name (.inl s) = c :=
        shore.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      obtain ⟨s,hs⟩ := side
      let U : Finset (CenterVertices I J) := Finset.univ.image center
      have bound : U.card ≤ H := Finset.card_image_le.trans Finset.card_univ.le
      refine (Palette.cover_bound T U ?_ dis).trans bound
      intro e he
      rcases Palette.touches e s with ⟨j,h⟩ | ⟨i,h⟩
      · exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ j),h⟩
      · exact False.elim (avail e he (original s i) h hs)
    unfold M
    rw [ite_eq_right shore]
    by_cases h : ∃ k, name (.inr k) = c
    · obtain ⟨k,rfl⟩ := h
      let U : Finset (CenterVertices I J) := (set k).image center
      have miss (e : G.edgeSet) (he : e ∈ T) (v : CenterVertices I J) (hv : v ∈ U) (hit : v ∈ e.val) :
          False := by
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
        exact avail e he _ hit (congrArg (fun z => name (.inr z)) (Finset.mem_filter.mp hj).2)
      have count := excluded T U miss dis
      have size : U.card = (set k).card := Finset.card_image_of_injective _ Sum.inr_injective
      rw [order,size] at count
      rw [group_eq]
      unfold cost
      omega
    · rw [rest c h,Nat.sub_zero]
      have count := DenseFamily.matching_size T dis
      rw [order] at count
      omega
  have count := EditDistance.capacity_bound (⊤ : G.Subgraph) f M Φ cap
  rw [EditDistance.subEdges_top,Finset.card_univ] at count
  have point (c : Fin (d+2)) : M c + loss c + bonus N c ≤ N + bonus H c := by
    by_cases ha : a = c
    · subst c
      have h : loss a = 0 := zero false
      simp [M,bonus,Ne.symm ab,h,Nat.add_comm]
    by_cases hb : b = c
    · subst c
      have h : loss b = 0 := zero true
      simp [M,bonus,ab,h,Nat.add_comm]
    have le : loss c ≤ N := by
      by_cases h : ∃ k, name (.inr k) = c
      · obtain ⟨k,rfl⟩ := h
        rw [group_eq]
        have size : (set k).card ≤ H := Finset.card_le_univ _
        unfold cost N
        omega
      · rw [rest c h]; exact Nat.zero_le _
    simp [M,bonus,ha,hb,Nat.sub_add_cancel le]
  have sumCost : (∑ c, loss c) = groupLoss group := by
    unfold loss
    rw [Finset.sum_comm]
    simp [cost,set,groupLoss]
  have sumBonus (x : ℕ) : (∑ c, bonus x c) = x+x := by
    simp [bonus,Finset.sum_add_distrib]
  have all := Finset.sum_le_sum (s := Finset.univ) (fun c _ => point c)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumCost,sumBonus,
    Finset.sum_add_distrib,sumBonus,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  have total : d*(2*N+1) ≤ 2*Fintype.card G.edgeSet + L := by
    unfold L totalDeficit
    rw [order]
    omega
  rw [Nat.add_mul] at all
  rw [Nat.mul_add d, Nat.mul_one, Nat.mul_left_comm d 2] at total
  have bound : groupLoss group ≤ H := calc
    _ ≤ ∑ k, (set k).card := Finset.sum_le_sum (fun _ _ => Nat.div_le_self _ _)
    _ = (Finset.univ : Finset J).card := (Finset.card_eq_sum_card_fiberwise (f := group)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    _ = H := Finset.card_univ
  change (d-L)/2 + groupLoss group - 2*H ≤ editCount Φ f
  omega

theorem three (d : ℕ) (even : Even d) (hd : 12 ≤ d)
    (f : (threeCenterGraph d).Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d+2))
    (Φ : TotalColoring (threeCenterGraph d) (d+2)) : d/2-5 ≤ editCount Φ (ι ∘ f) := by
  classical
  let S := Three.system d hd
  let e : threeCenterGraph d ≃g S.graph := SimpleGraph.Iso.comap (threeCoordinates d).symm S.graph
  let Ψ := EditDistance.restrictTotal e.symm.toHom e.symm.injective Φ
  let g := f.comp e.symm.toHom
  let name := (Centers.palette S (Three.geometry even hd) (by decide : Fintype.card Unit+2=3)
    g).toEmbedding.trans ι
  have low := grouped S.group S.active S.partner (Fintype.card_fin d) (by rw [Fintype.card_fin]; decide) name Ψ
  have deficit : totalDeficit S.graph d = 0 := by
    have reg := (Three.family d even hd).2.1
    have sum := (threeCenterGraph d).sum_degrees_eq_twice_card_edges
    rw [SimpleGraph.edgeFinset_card] at sum
    simp_rw [reg] at sum
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
    unfold totalDeficit
    rw [← Fintype.card_congr e.mapEdgeSet,← Fintype.card_congr e.toEquiv,← sum,Nat.mul_comm d,Nat.sub_self]
  have lost : groupLoss S.group = 1 := by simp [groupLoss,S,Three.system]
  have edits : editCount Ψ (name ∘ groupKind S.group) ≤ editCount Φ (ι ∘ f) := by
    apply Finset.card_le_card_of_injOn e.symm _ e.symm.injective.injOn
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have eq : ι (f (e.symm v)) = name (groupKind S.group v) := by
      have ev : groupKind S.group v = S.kind v := by rcases v with ⟨s,i⟩ | a <;> rfl
      rw [ev]
      exact congrArg ι (Centers.rigid S (Three.geometry even hd) (by decide) g v)
    exact fun h => (Finset.mem_filter.mp hv).2 (h.trans eq)
  change (d - totalDeficit S.graph d)/2 +
    groupLoss S.group - 2*Fintype.card (Fin 3) ≤ _ at low
  rw [Fintype.card_fin,deficit,lost] at low
  omega

theorem theorem6_lower : Theorem6_LowerStmt.{u} := by
  refine ⟨?_,three⟩
  intro I J K _ _ _ group active partner
  dsimp only
  intro odd
  refine ⟨grouped group active partner rfl odd,?_⟩
  intro unique f ι Φ
  let e : (Bool ⊕ K) ≃ Fin (Fintype.card K+2) := Fintype.equivFinOfCardEq (by simp [Nat.add_comm])
  let col : (centerGraph group active partner).Coloring (Fin (Fintype.card K+2)) :=
    SimpleGraph.Coloring.mk (e ∘ groupKind group) (by
      rintro (⟨s,i⟩ | a) (⟨t,j⟩ | b) h eq
      · obtain rfl := Sum.inl.inj (e.injective eq)
        cases s <;> exact h
      · cases e.injective eq
      · cases e.injective eq
      · exact h (Sum.inr.inj (e.injective eq)))
  obtain ⟨σ,hσ⟩ := unique.2 col f
  let name := (e.trans σ).toEmbedding.trans ι
  have eq : ι ∘ f = name ∘ groupKind group := funext (fun v => congrArg ι (hσ v))
  rw [eq]
  exact grouped group active partner rfl odd name Φ

end SchauzAbsence.EditLower
