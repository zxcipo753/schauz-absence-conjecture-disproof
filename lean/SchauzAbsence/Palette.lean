module

public import SchauzAbsence.UniqueColorable

@[expose] public section

namespace SchauzAbsence.Palette

open SpecGate UniqueColorable UniqueColorable.Centers
open scoped Classical BigOperators

universe u

variable {I J K : Type*} [Fintype I] [Fintype J] {group : J → K}
    {active : J → I → Prop} {partner : J → I → I}

omit [Fintype I] [Fintype J] in
theorem touches (e : (centerGraph group active partner).edgeSet) (side : Bool) :
    (∃ j, (center j : CenterVertices I J) ∈ e.val) ∨
      ∃ i, (original side i : CenterVertices I J) ∈ e.val := by
  rcases e with ⟨e,h⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨s,i⟩ | a <;> rcases y with ⟨t,j⟩ | b
    · right
      cases s <;> cases t
      · exact False.elim h
      · cases side
        · exact ⟨i,Sym2.mem_mk_left _ _⟩
        · exact ⟨j,Sym2.mem_mk_right _ _⟩
      · cases side
        · exact ⟨j,Sym2.mem_mk_right _ _⟩
        · exact ⟨i,Sym2.mem_mk_left _ _⟩
      · exact False.elim h
    · exact .inl ⟨b,Sym2.mem_mk_right _ _⟩
    · exact .inl ⟨a,Sym2.mem_mk_left _ _⟩
    · exact .inl ⟨a,Sym2.mem_mk_left _ _⟩

theorem cover_bound {V : Type*} {A : SimpleGraph V} (T : Finset A.edgeSet)
    (U : Finset V) (hits : ∀ e ∈ T, ∃ v ∈ U, v ∈ e.val)
    (dis : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) : T.card ≤ U.card := by
  let f (e : T) := Classical.choose (hits e.val e.property)
  have hf (e : T) : f e ∈ U ∧ f e ∈ e.val.val := Classical.choose_spec (hits e.val e.property)
  have inj : Function.Injective f := by
    intro e k eq
    apply Subtype.ext
    by_contra ne
    exact dis _ e.property _ k.property ne ⟨_,(hf e).2,eq ▸ (hf k).2⟩
  simpa using (Finset.card_le_card_of_injOn (s := T.attach) (t := U) f
    (fun e _ => (hf e).1) inj.injOn)

theorem shore {q : ℕ} (Φ : TotalColoring (centerGraph group active partner) q) (c : Fin q) (side : Bool) :
    (Finset.univ.filter (fun e => Φ.eColor e = c)).card +
    (Finset.univ.filter (fun i => Φ.vColor (original side i) = c)).card ≤
      Fintype.card I + Fintype.card J := by
  let U := Finset.univ.filter (fun i => Φ.vColor (original side i) ≠ c)
  let V : Finset (CenterVertices I J) := U.image (original side) ∪ Finset.univ.image center
  let T := Finset.univ.filter (fun e => Φ.eColor e = c)
  have hit (e : (centerGraph group active partner).edgeSet) (he : e ∈ T) : ∃ v ∈ V, v ∈ e.val := by
    rcases touches e side with ⟨j,hj⟩ | ⟨i,hi⟩
    · exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),hj⟩
    · have hi' : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun eq => Φ.incidence e _ hi (eq.trans (Finset.mem_filter.mp he).2.symm)⟩
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi'),hi⟩
  have size : T.card ≤ U.card + Fintype.card J :=
    (cover_bound T V hit (DenseFamily.color_matching Φ.edges Finset.univ c)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
        (Finset.card_image_le.trans (Finset.card_univ.le))))
  have partition := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => Φ.vColor (original side i) = c)
  rw [Finset.card_univ] at partition
  change T.card + _ ≤ _
  change _ + U.card = _ at partition
  omega

theorem bound {d H U : ℕ} (hd : Fintype.card I = d) (hh : Fintype.card J = H)
    (odd : Odd H) (Φ : TotalColoring (centerGraph group active partner) (d+2))
    (miss : ∀ i : I, (Finset.univ.filter (fun j : I =>
      ¬(centerGraph group active partner).Adj (original false i) (original true j))).card ≤ U) :
    d ≤ (2*U+H+1)*numVertexColors Φ + totalDeficit (centerGraph group active partner) d + 2*(H-1) := by
  classical
  obtain ⟨r,hr⟩ := odd
  let used := Finset.univ.image Φ.vColor
  let T (c : Fin (d+2)) := Finset.univ.filter (fun e => Φ.eColor e = c)
  let A (s : Bool) (c : Fin (d+2)) := Finset.univ.filter (fun i => Φ.vColor (original s i) = c)
  have order : Fintype.card (CenterVertices I J) = 2*d+H := by simp [CenterVertices,hd,hh]
  have one (c : Fin (d+2)) :
      2*(T c).card + 2*(A false c).card + 2*(A true c).card ≤
        2*d + 2*r + (if c ∈ used then 2*U+H+1 else 0) := by
    by_cases h : c ∈ used
    · rw [ite_eq_left h]
      have side (b : Bool) : (T c).card + (A b c).card ≤ d+H := by
        exact (shore Φ c b).trans_eq (congrArg₂ (· + ·) hd hh)
      by_cases left : (A false c).Nonempty
      · obtain ⟨i,hi⟩ := left
        have small : (A true c).card ≤ U := by
          refine (Finset.card_le_card ?_).trans (miss i)
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e =>
            Φ.vertices e ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)⟩
        have := side false
        omega
      · have := side true
        rw [Finset.not_nonempty_iff_eq_empty.mp left,Finset.card_empty]
        omega
    · rw [ite_eq_right h]
      have empty (b : Bool) : A b c = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h (Finset.mem_image.mpr ⟨original b i,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
      rw [empty,empty,Finset.card_empty]
      have m := DenseFamily.matching_size (T c) (DenseFamily.color_matching Φ.edges Finset.univ c)
      rw [order] at m
      omega
  have count := Finset.sum_le_sum (s := Finset.univ) (fun c _ => one c)
  have edges : (∑ c, (T c).card) = Fintype.card (centerGraph group active partner).edgeSet :=
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := Φ.eColor)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans Finset.card_univ
  have total (b : Bool) : (∑ c, (A b c).card) = d := by
    calc
      _ = (Finset.univ : Finset I).card :=
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := fun i => Φ.vColor (original b i))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
      _ = d := Finset.card_univ.trans hd
  have colors : (∑ c, if c ∈ used then 2*U+H+1 else 0) = (2*U+H+1)*numVertexColors Φ := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,edges,total,total,Finset.sum_add_distrib,colors,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at count
  have deficit : d*(2*d+H) ≤ 2*Fintype.card (centerGraph group active partner).edgeSet + totalDeficit (centerGraph group active partner) d := by
    unfold totalDeficit
    rw [order]
    omega
  have sub : H-1 = 2*r := by omega
  rw [sub]
  nlinarith [congrArg (fun x => d*x) hr]

theorem prop7_1_palette : Prop7_1_PaletteStmt.{u} := by
  classical
  constructor
  · intro I J K _ _ group active partner
    dsimp only
    intro odd Φ
    have miss (i : I) : (Finset.univ.filter (fun j : I =>
        ¬(centerGraph group active partner).Adj (original false i) (original true j))).card ≤
        Fintype.card J := by
      refine (Finset.card_le_card (t := Finset.univ.image (fun a => partner a i)) ?_).trans
        (Finset.card_image_le.trans Finset.card_univ.le)
      intro j hj
      have h : ¬¬∃ a, active a i ∧ partner a i = j := (Finset.mem_filter.mp hj).2
      obtain ⟨a,_,eq⟩ := not_not.mp h
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,eq⟩
    have h := bound rfl rfl odd Φ miss
    rw [show 2*Fintype.card J + Fintype.card J + 1 = 3*Fintype.card J+1 by omega] at h
    exact h
  · intro d even hd Φ
    let S := Three.system d hd
    let F := threeCenterGraph d
    let e : F ≃g S.graph := SimpleGraph.Iso.comap (threeCoordinates d).symm S.graph
    let Ψ := EditDistance.restrictTotal e.symm.toHom e.symm.injective Φ
    have miss (i : Fin d) : (Finset.univ.filter (fun j : Fin d =>
        ¬S.graph.Adj (original false i) (original true j))).card ≤ 2 := by
      refine (Finset.card_le_card (t := {i,threePartner d 1 i}) ?_).trans
        ((Finset.card_insert_le _ _).trans (by simp))
      intro j hj
      have h : ¬¬∃ a, threeActive d a i ∧ threePartner d a i = j := (Finset.mem_filter.mp hj).2
      obtain ⟨a,_,rfl⟩ := not_not.mp h
      by_cases ha : a = 1
      · simp [ha]
      · have hc : a.val ≠ 1 := fun he => ha (Fin.ext he)
        simp [threePartner,cutPartner,hc,i.isLt]
    have reg : IsRegular F d := (Three.family d even hd).2.1
    have deficit : totalDeficit S.graph d = 0 := by
      have sum := F.sum_degrees_eq_twice_card_edges
      rw [SimpleGraph.edgeFinset_card] at sum
      simp_rw [reg] at sum
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
      unfold totalDeficit
      rw [← Fintype.card_congr e.mapEdgeSet,← Fintype.card_congr e.toEquiv,← sum,Nat.mul_comm d,Nat.sub_self]
    have le : numVertexColors Ψ ≤ numVertexColors Φ := by
      apply Finset.card_le_card
      intro c hc
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_image_of_mem Φ.vColor (Finset.mem_univ (e.symm v))
    have h := bound (Fintype.card_fin d) (Fintype.card_fin 3) (by decide) Ψ miss
    change d ≤ (2*2+3+1)*numVertexColors Ψ + totalDeficit S.graph d + 2*(3-1) at h
    omega

end SchauzAbsence.Palette
