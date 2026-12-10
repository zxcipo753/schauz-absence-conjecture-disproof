module

public import SchauzAbsence.SpecGate
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.KernelOnline

open SchauzAbsence.SpecGate
open scoped Classical

universe u

variable {V : Type u}

private theorem survives {G : SimpleGraph V} {M : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ (deleteEdges G M).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ M := by
  rw [SimpleGraph.edgeSet_deleteEdges]
  rfl

theorem avoiding_mono {G : SimpleGraph V} {c : AbsenceAssignment V} {p q : ℕ}
    (hpq : p ≤ q) (h : HasAvoidingEdgeColoring G c p) : HasAvoidingEdgeColoring G c q := by
  obtain ⟨φ, proper, avoids⟩ := h
  refine ⟨fun e => (φ e).castLE hpq, ?_, avoids⟩
  intro e f hef shared eq
  exact proper e f hef shared (Fin.castLE_injective hpq eq)

noncomputable def live {G : SimpleGraph V} (H : SimpleGraph V) (N : Finset G.edgeSet) :
    Finset G.edgeSet := by
  classical
  exact N.filter fun e => e.val ∈ H.edgeSet

private theorem mem_live {G : SimpleGraph V} (H : SimpleGraph V) (N : Finset G.edgeSet)
    (e : G.edgeSet) : e ∈ live H N ↔ e ∈ N ∧ e.val ∈ H.edgeSet := by
  classical
  unfold live
  exact Finset.mem_filter

private theorem card_live_le {G : SimpleGraph V} (H : SimpleGraph V) (N : Finset G.edgeSet) :
    (live H N).card ≤ N.card := by
  classical
  exact Finset.card_filter_le _ _

section Rounds

variable [Fintype V] [DecidableEq V]

theorem mem_outNeighbors {G : SimpleGraph V} (D : LineDigraph G) (e f : G.edgeSet) :
    f ∈ outNeighbors D e ↔ D.arc e f := by
  classical
  simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Reveal the last label first. Erasing it from every absence set leaves the other
labels unchanged, so the recursive coloring embeds by Fin.castSucc. -/
theorem avoiding_of_online {G : SimpleGraph V} {b : V → ℕ} {q : ℕ}
    (win : OnlineCompletable G b q) (c : AbsenceAssignment V) (bound : ∀ v, (c v).card ≤ b v) :
    HasAvoidingEdgeColoring G c q := by
  classical
  induction q generalizing G b c with
  | zero =>
    have hempty : games G = ∅ := win
    have empty (e : G.edgeSet) : False := by
      have he := mem_games.mpr e.property
      rw [hempty] at he
      exact Finset.notMem_empty _ he
    exact ⟨fun e => (empty e).elim, fun e => (empty e).elim, fun e => (empty e).elim⟩
  | succ q ih =>
    have play := win
    let U := Finset.univ.filter (fun v => q ∈ c v)
    have hu (v : V) : v ∈ U ↔ q ∈ c v := by simp [U]
    obtain ⟨M, legal, remainingGame⟩ := play U (fun v hv =>
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨q, (hu v).mp hv⟩) (bound v))
    let c' : AbsenceAssignment V := fun v => (c v).erase q
    have bound' (v : V) : (c' v).card ≤ spend b U v := by
      by_cases hv : v ∈ U
      · simp only [c', Finset.card_erase_of_mem ((hu v).mp hv), spend, ite_eq_left hv]
        exact Nat.sub_le_sub_right (bound v) 1
      · simpa [c', spend, hv, Finset.erase_eq_of_notMem (fun hc => hv ((hu v).mpr hc))]
          using bound v
    obtain ⟨ψ, proper, avoids⟩ := ih (G := deleteEdges G M) (b := spend b U) (c := c') remainingGame bound'
    let later (e : G.edgeSet) (he : e.val ∉ M) : (deleteEdges G M).edgeSet :=
      ⟨e.val, survives.mpr ⟨e.property, he⟩⟩
    let φ (e : G.edgeSet) : Fin (q + 1) :=
      if h : e.val ∈ M then Fin.last q else (ψ (later e h)).castSucc
    refine ⟨φ, ?_, ?_⟩
    · intro e f hef shared eq
      by_cases he : e.val ∈ M <;> by_cases hf : f.val ∈ M
      · exact legal.2.2 _ he _ hf (fun h => hef (Subtype.ext h)) shared
      · simp only [φ, dite_eq_left he, dite_eq_right hf] at eq
        exact (ψ (later f hf)).castSucc_ne_last eq.symm
      · simp only [φ, dite_eq_right he, dite_eq_left hf] at eq
        exact (ψ (later e he)).castSucc_ne_last eq
      · simp only [φ, dite_eq_right he, dite_eq_right hf] at eq
        refine proper (later e he) (later f hf) ?_ shared (Fin.castSucc_injective q eq)
        intro same
        exact hef (Subtype.ext (congrArg (fun x : (deleteEdges G M).edgeSet => x.val) same))
    · intro e v hv hc
      by_cases he : e.val ∈ M
      · exact legal.2.1 _ he v hv ((hu v).mpr (by simpa [φ, he] using hc))
      · apply avoids (later e he) v hv
        exact Finset.mem_erase.mpr ⟨(ψ (later e he)).isLt.ne,
          by simpa [φ, he] using hc⟩

/-- A round deletes a matching. Every unplayed, available edge must lose a
member of its own finite set of possible charges. -/
private theorem complete_by_charging (G : SimpleGraph V) (N : G.edgeSet → Finset G.edgeSet)
    (select : ∀ S : Finset G.edgeSet, ∃ K : Finset G.edgeSet, K ⊆ S ∧
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬Meet e.val f.val) ∧
      ∀ e ∈ S, e ∉ K → ∃ f ∈ K, f ∈ N e)
    (q : ℕ) (H : SimpleGraph V) (sub : H ≤ G) (b : V → ℕ)
    (bound : ∀ (u v : V) (h : H.Adj u v),
      (live H (N ⟨s(u,v), G.mem_edgeSet.mpr (sub h)⟩)).card + b u + b v < q) :
    OnlineCompletable H b q := by
  classical
  induction q generalizing H b with
  | zero =>
    apply OnlineCompletable.zero
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    replace he := mem_games.mp he
    induction e using Sym2.ind with
    | _ u v => exact Nat.not_lt_zero _ (bound u v (H.mem_edgeSet.mp he))
  | succ q ih =>
    apply OnlineCompletable.succ
    intro U positive
    let S := (Finset.univ : Finset G.edgeSet).filter fun e =>
      e.val ∈ H.edgeSet ∧ ∀ v ∈ e.val, v ∉ U
    obtain ⟨K, ks, independent, absorb⟩ := select S
    have present {e : G.edgeSet} (hk : e ∈ K) :
        e.val ∈ H.edgeSet ∧ ∀ v ∈ e.val, v ∉ U := (Finset.mem_filter.mp (ks hk)).2
    let M := K.image Subtype.val
    have chosen (e : G.edgeSet) : e.val ∈ M ↔ e ∈ K := by
      constructor
      · rintro he
        obtain ⟨f, hf, eq⟩ := Finset.mem_image.mp he
        exact (Subtype.ext eq : f = e) ▸ hf
      · exact Finset.mem_image_of_mem _
    have legal : IsMatchingIn H U M := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        exact mem_games.mpr (present he).1
      · intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        exact (present he).2
      · intro x hx y hy hxy
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
        exact independent e he f hf (fun h => hxy (congrArg Subtype.val h))
    refine ⟨M, legal, ih (deleteEdges H M) (le_trans (H.deleteEdges_le _) sub) (spend b U) ?_⟩
    intro u v h
    obtain ⟨huv, hM⟩ := SimpleGraph.deleteEdges_adj.mp h
    let e : G.edgeSet := ⟨s(u,v), G.mem_edgeSet.mpr (sub huv)⟩
    let before := live H (N e)
    let after := live (deleteEdges H M) (N e)
    have prior : before.card + b u + b v < q + 1 := bound u v huv
    have shrink : after ⊆ before := by
      intro f hf
      obtain ⟨hfN, hfH⟩ := (mem_live (deleteEdges H M) (N e) f).mp hf
      exact (mem_live H (N e) f).mpr ⟨hfN, (survives.mp hfH).1⟩
    have weak := Finset.card_le_card shrink
    change after.card + spend b U u + spend b U v < q
    by_cases ua : u ∈ U
    · have := positive u ua
      have sv : spend b U v ≤ b v := by unfold spend; split <;> omega
      change after.card + (if u ∈ U then b u - 1 else b u) + spend b U v < q
      rw [ite_eq_left ua]
      omega
    by_cases va : v ∈ U
    · have := positive v va
      simp only [spend, ite_eq_right ua, ite_eq_left va]
      omega
    have offered : e ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.mem_edgeSet.mpr huv, ?_⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ua
      · exact va
    obtain ⟨f, hf, hn⟩ := absorb e offered (fun hk => hM ((chosen e).mpr hk))
    have hf₀ : f ∈ before := (mem_live H (N e) f).mpr ⟨hn, (present hf).1⟩
    have hf₁ : f ∉ after := fun hh =>
      (survives.mp ((mem_live (deleteEdges H M) (N e) f).mp hh).2).2 ((chosen f).mpr hf)
    have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset shrink).mpr ⟨f, hf₀, hf₁⟩)
    simp only [spend, ite_eq_right ua, ite_eq_right va]
    omega

theorem charging_deadline (G : SimpleGraph V) (N : G.edgeSet → Finset G.edgeSet) (d t : ℕ)
    (select : ∀ S : Finset G.edgeSet, ∃ K : Finset G.edgeSet, K ⊆ S ∧
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬Meet e.val f.val) ∧
      ∀ e ∈ S, e ∉ K → ∃ f ∈ K, f ∈ N e)
    (degree : ∀ e, (N e).card ≤ d) :
    OnlineCompletable G (fun _ => t) (d+2*t+1) := by
  classical
  refine complete_by_charging G N select _ G le_rfl _ ?_
  intro u v h
  let e : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr h⟩
  have le : (live G (N e)).card ≤ (N e).card := card_live_le G (N e)
  have bound := degree e
  change (live G (N e)).card + t + t < d+2*t+1
  omega

theorem rounds_completable (G : SimpleGraph V) (D : LineDigraph G) (d t : ℕ)
    (perfect : IsKernelPerfect D) (degree : OutDegLe D d) :
    OnlineCompletable G (fun _ => t) (d + 2*t + 1) := by
  classical
  refine complete_by_charging G (outNeighbors D) ?_ _ G le_rfl _ ?_
  · intro S
    obtain ⟨K, hk, independent, absorb⟩ := perfect S
    refine ⟨K, hk, ?_, ?_⟩
    · intro e he f hf hef touch
      rcases D.oriented (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, touch⟩) with h | h
      · exact independent e he f hf h
      · exact independent f hf e he h
    · intro e he h
      obtain ⟨f, hf, ha⟩ := absorb e he h
      exact ⟨f, hf, (mem_outNeighbors D e f).mpr ha⟩
  · intro u v h
    let e : G.edgeSet := ⟨s(u,v), G.mem_edgeSet.mpr h⟩
    have hi : (live G (outNeighbors D e)).card ≤ (outNeighbors D e).card :=
      card_live_le G (outNeighbors D e)
    have hd := degree e
    change (live G (outNeighbors D e)).card + t + t < d + 2*t + 1
    omega

theorem lemma3_1 : Lemma3_1_RoundsStmt.{u} := by
  intro V _ _ G D d t hp hd
  exact Nat.sInf_le (s := {q | OnlineCompletable G (fun _ => t) q})
    (rounds_completable G D d t hp hd)

/-- A single eligible edge per nonempty offer suffices for a finite deadline. -/
theorem feasible (G : SimpleGraph V) (t : ℕ) : ∃ q, OnlineCompletable G (fun _ => t) q := by
  classical
  let A : Finset G.edgeSet := Finset.univ
  refine ⟨A.card + 2*t + 1, complete_by_charging G (fun _ => A) ?_ _ G le_rfl _ ?_⟩
  · intro S
    by_cases hs : S.Nonempty
    · obtain ⟨f, hf⟩ := hs
      refine ⟨{f}, Finset.singleton_subset_iff.mpr hf, ?_, ?_⟩
      · simp
      · intro e _ _
        exact ⟨f, Finset.mem_singleton_self _, Finset.mem_univ _⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hs]⟩
  · intro u v _
    have hi : (live G A).card ≤ A.card := card_live_le G A
    change (live G A).card + t + t < A.card + 2*t + 1
    omega

theorem offline_le_online : OfflineLeOnlineStmt.{u} := by
  intro V _ _ t G
  have win : OnlineCompletable G (fun _ => t) (chiOnline t G) :=
    Nat.sInf_mem (s := {q | OnlineCompletable G (fun _ => t) q}) (feasible G t)
  apply Nat.sInf_le (s := {q | ∀ c : AbsenceAssignment V, HasBound c t → HasAvoidingEdgeColoring G c q})
  exact fun c hc => avoiding_of_online win c hc

end Rounds

section StableMatching

variable {E L R : Type*}

/-- Each rank increases in the direction of preference. Only comparisons at
a common endpoint matter. -/
def Preferred (left : E → L) (right : E → R) (a b : E → ℕ) (e f : E) : Prop :=
  (left e = left f ∧ a e < a f) ∨ (right e = right f ∧ b e < b f)

/-- Deferred acceptance. If two left vertices propose to the same right vertex,
reject the inferior proposal. In any stable outcome of the smaller instance, the
better proposal is either held or beaten at its right endpoint. -/
theorem stable_matching (left : E → L) (right : E → R) (a b : E → ℕ)
    (strictL : ∀ e f, left e = left f → a e = a f → e = f)
    (strictR : ∀ e f, right e = right f → b e = b f → e = f) (S : Finset E) :
    ∃ K : Finset E, K ⊆ S ∧
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → left e ≠ left f ∧ right e ≠ right f) ∧
      ∀ e ∈ S, e ∉ K → ∃ f ∈ K, Preferred left right a b e f := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    let best (e : E) := ∀ f ∈ S, left f = left e → a f ≤ a e
    let P := S.filter best
    have proposal (e : E) (he : e ∈ S) : ∃ f ∈ P, left f = left e ∧ a e ≤ a f := by
      let T := S.filter (fun f => left f = left e)
      have heT : e ∈ T := Finset.mem_filter.mpr ⟨he, rfl⟩
      obtain ⟨f, hf, high⟩ := T.exists_max_image a ⟨e, heT⟩
      obtain ⟨hfS, same⟩ := Finset.mem_filter.mp hf
      refine ⟨f, Finset.mem_filter.mpr ⟨hfS, ?_⟩, same, high e heT⟩
      intro g hg hgf
      exact high g (Finset.mem_filter.mpr ⟨hg, hgf.trans same⟩)
    by_cases collision : ∃ e ∈ P, ∃ f ∈ P, right e = right f ∧ b e < b f
    · obtain ⟨e, he, f, hf, hr, hbf⟩ := collision
      obtain ⟨heS, _⟩ := Finset.mem_filter.mp he
      obtain ⟨hfS, bestf⟩ := Finset.mem_filter.mp hf
      have nef : f ≠ e := fun h => hbf.ne (congrArg b h.symm)
      obtain ⟨K, hs, independent, absorbs⟩ := ih (S.erase e) (Finset.erase_ssubset heS)
      have ks : K ⊆ S := hs.trans (Finset.erase_subset _ _)
      refine ⟨K, ks, independent, ?_⟩
      intro g hg hK
      by_cases eq : g = e
      · subst g
        by_cases hfk : f ∈ K
        · exact ⟨f, hfk, Or.inr ⟨hr, hbf⟩⟩
        · obtain ⟨j, hj, hjf⟩ := absorbs f (Finset.mem_erase.mpr ⟨nef, hfS⟩) hfk
          rcases hjf with ⟨hjf, hbetter⟩ | ⟨hjf, hbetter⟩
          · exact False.elim ((bestf j (ks hj) hjf.symm).not_gt hbetter)
          · exact ⟨j, hj, Or.inr ⟨hr.trans hjf, hbf.trans hbetter⟩⟩
      · exact absorbs g (Finset.mem_erase.mpr ⟨eq, hg⟩) hK
    · refine ⟨P, Finset.filter_subset _ _, ?_, ?_⟩
      · intro e he f hf hef
        obtain ⟨heS, beste⟩ := Finset.mem_filter.mp he
        obtain ⟨hfS, bestf⟩ := Finset.mem_filter.mp hf
        constructor
        · intro same
          exact hef (strictL e f same ((bestf e heS same).antisymm (beste f hfS same.symm)))
        · intro same
          rcases lt_trichotomy (b e) (b f) with h | h | h
          · exact collision ⟨e, he, f, hf, same, h⟩
          · exact hef (strictR e f same h)
          · exact collision ⟨f, hf, e, he, same.symm, h⟩
      · intro e he hP
        obtain ⟨f, hf, same, hle⟩ := proposal e he
        refine ⟨f, hf, Or.inl ⟨same.symm, hle.lt_of_ne ?_⟩⟩
        exact fun eq => hP ((strictL e f same.symm eq).symm ▸ hf)

end StableMatching

/-- Galvin's orientation on a bipartite graph with a proper edge coloring.
At left endpoints lower edge colors are preferred, at right endpoints higher
colors are preferred. Every offer has a stable matching for these preferences. -/
theorem galvin [Fintype V] [DecidableEq V] (H : SimpleGraph V) (bip : H.IsBipartite) {q : ℕ} (φ : H.edgeSet → Fin q)
    (proper : IsProperEdgeColoring H q φ) :
    ∃ D : LineDigraph H, IsKernelPerfect D ∧ OutDegLe D (q-1) := by
  classical
  obtain ⟨C⟩ := bip
  have points (e : H.edgeSet) : ∃ x y, e.val=s(x,y) ∧ C x=0 ∧ C y=1 := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have different := C.valid (H.mem_edgeSet.mp he)
      have labels : ∀ a b : Fin 2, a≠b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide
      rcases labels _ _ different with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨x,y,rfl,ha,hb⟩
      · exact ⟨y,x,Sym2.eq_swap,hb,ha⟩
  choose l r ends cl cr using points
  have joinL {e f : H.edgeSet} (h : l e=l f) : Meet e.val f.val := by
    rw [ends e,ends f, h]
    exact ⟨_,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
  have joinR {e f : H.edgeSet} (h : r e=r f) : Meet e.val f.val := by
    rw [ends e,ends f, h]
    exact ⟨_,Sym2.mem_mk_right _ _,Sym2.mem_mk_right _ _⟩
  have common {e f : H.edgeSet} (h : Meet e.val f.val) : l e=l f ∨ r e=r f := by
    obtain ⟨v,hv,hw⟩ := h
    rw [ends e,Sym2.mem_iff] at hv
    rw [ends f,Sym2.mem_iff] at hw
    have separate (j k : H.edgeSet) : l j ≠ r k := by
      intro eq
      have clash := (cl j).symm.trans ((congrArg C eq).trans (cr k))
      exact (by decide : (0 : Fin 2) ≠ 1) clash
    rcases hv with h | h <;> rcases hw with w | w <;> grind
  let rank (e : H.edgeSet) := (φ e).val
  let rev (e : H.edgeSet) := q-rank e
  let arc := Preferred l r rev rank
  have rev_lt (e f : H.edgeSet) : rev e < rev f ↔ rank f < rank e := by
    have he := (φ e).isLt
    have hf := (φ f).isLt
    dsimp [rev,rank]
    omega
  have arc_iff (e f : H.edgeSet) : arc e f ↔
      (l e=l f ∧ rank f<rank e) ∨ (r e=r f ∧ rank e<rank f) := by simp [arc,Preferred,rev_lt]
  have strict {e f : H.edgeSet} (touch : Meet e.val f.val) (eq : rank e=rank f) : e=f := by
    by_contra h
    exact proper _ _ h touch (Fin.ext eq)
  let D : LineDigraph H := {
    arc := arc
    adjacent := by
      intro e f a
      apply SimpleGraph.lineGraph_adj_iff_exists.mpr
      rcases (arc_iff e f).mp a with ⟨h,lt⟩ | ⟨h,lt⟩
      · exact ⟨fun eq => lt.ne (congrArg rank eq.symm),joinL h⟩
      · exact ⟨fun eq => lt.ne (congrArg rank eq),joinR h⟩
    oriented := by
      intro e f h
      obtain ⟨diff,inc⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
      have ne : rank e ≠ rank f := fun eq => diff (strict inc eq)
      rw [arc_iff,arc_iff]
      rcases common inc with h | h <;> rcases lt_or_gt_of_ne ne with lt | lt <;> tauto
    asymmetric := by
      intro e f a b
      have same (hl : l e=l f) (hr : r e=r f) : e=f :=
        Subtype.ext (by rw [ends e,ends f,hl,hr])
      rcases (arc_iff _ _).mp a with ⟨h,lt⟩ | ⟨h,lt⟩ <;>
        rcases (arc_iff _ _).mp b with ⟨k,gt⟩ | ⟨k,gt⟩ <;> grind }
  refine ⟨D,?_,?_⟩
  · intro A
    have hl (e f : H.edgeSet) (h : l e=l f) (eq : rev e=rev f) : e=f := by
      apply strict (joinL h)
      have he := (φ e).isLt
      have hf := (φ f).isLt
      dsimp [rev,rank] at eq ⊢
      omega
    obtain ⟨M,sub,dis,absorb⟩ := stable_matching l r rev rank hl (fun _ _ h => strict (joinR h)) A
    refine ⟨M,sub,?_,absorb⟩
    intro e he f hf arcEF
    have dif : e≠f := by rintro rfl; exact D.asymmetric arcEF arcEF
    have neq := dis e he f hf dif
    exact arcEF.elim (fun a => neq.1 a.1) (fun b => neq.2 b.1)
  · intro e
    let N := outNeighbors D e
    have split {f : H.edgeSet} (hf : f∈N) := (arc_iff e f).mp ((mem_outNeighbors D e f).mp hf)
    have inj : Set.InjOn φ (N : Set H.edgeSet) := by
      intro f hf j hj eq
      have h : rank f=rank j := congrArg Fin.val eq
      rcases split hf with ⟨l₁,lt₁⟩ | ⟨r₁,lt₁⟩ <;> rcases split hj with ⟨l₂,lt₂⟩ | ⟨r₂,lt₂⟩
      · exact strict (joinL (l₁.symm.trans l₂)) h
      · omega
      · omega
      · exact strict (joinR (r₁.symm.trans r₂)) h
    have maps : Set.MapsTo φ (N : Set H.edgeSet) ((Finset.univ.erase (φ e) : Finset (Fin q)) : Set (Fin q)) := by
      intro f hf
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro eq
      have h : rank f = rank e := congrArg Fin.val eq
      rcases split hf with ⟨_,bad⟩ | ⟨_,bad⟩ <;> omega
    simpa [N,Finset.card_erase_of_mem] using Finset.card_le_card_of_injOn φ maps inj

/-- Endpoint and factor data used by the Galvin orientation away from the apex.
Index zero is the broken factor. -/
structure ApexOrder {V : Type*} (G : SimpleGraph V) (d : ℕ) where
  z : V
  left : G.edgeSet → V
  right : G.edgeSet → V
  res : G.edgeSet → Fin d
  ends : ∀ (e : G.edgeSet), z ∉ e.val → e.val = s(left e, right e)
  shores : ∀ (e f : G.edgeSet), z ∉ e.val → z ∉ f.val → left e ≠ right f
  factor : ∀ (e f : G.edgeSet), z ∉ e.val → z ∉ f.val → (left e = left f ∨ right e = right f) →
    res e = res f → e = f
  broken : ∀ (e p : G.edgeSet), z ∉ e.val → z ∈ p.val → left e ∈ p.val → (res e).val ≠ 0

namespace ApexOrder

variable {G : SimpleGraph V} {d : ℕ}

noncomputable def serial [Fintype V] (e : G.edgeSet) : ℕ := by
  classical
  exact (Fintype.equivFin G.edgeSet e).val

theorem serial_inj [Fintype V] : Function.Injective (serial (G := G)) := by
  classical
  exact (Fin.val_injective).comp (Fintype.equivFin G.edgeSet).injective

variable (A : ApexOrder G d)

def favors (e f : G.edgeSet) : Prop :=
  (A.left e = A.left f ∧ (A.res f).val < (A.res e).val) ∨
  (A.right e = A.right f ∧ (A.res e).val < (A.res f).val)

noncomputable def arrow [Fintype V] (e f : G.edgeSet) : Prop := by
  classical
  exact if A.z ∈ e.val then A.z ∈ f.val ∧ serial e < serial f
    else if A.z ∈ f.val then Meet e.val f.val else favors A e f

theorem arrow_from_spoke [Fintype V] {e f : G.edgeSet} (he : A.z ∈ e.val) :
    A.arrow e f ↔ A.z ∈ f.val ∧ serial e < serial f := by
  rw [arrow, ite_eq_left he]

theorem arrow_to_spoke [Fintype V] {e f : G.edgeSet} (he : A.z ∉ e.val) (hf : A.z ∈ f.val) :
    A.arrow e f ↔ Meet e.val f.val := by
  rw [arrow, ite_eq_right he, ite_eq_left hf]

theorem arrow_ordinary [Fintype V] {e f : G.edgeSet} (he : A.z ∉ e.val) (hf : A.z ∉ f.val) :
    A.arrow e f ↔ A.favors e f := by
  rw [arrow, ite_eq_right he, ite_eq_right hf]

theorem ordinary_incidence {e : G.edgeSet} (he : A.z ∉ e.val) (v : V) :
    v ∈ e.val ↔ v = A.left e ∨ v = A.right e := by
  rw [A.ends e he, Sym2.mem_iff]

theorem ordinary_meet {e f : G.edgeSet} (he : A.z ∉ e.val) (hf : A.z ∉ f.val) :
    Meet e.val f.val ↔ A.left e = A.left f ∨ A.right e = A.right f := by
  constructor
  · rintro ⟨v, hve, hvf⟩
    rw [A.ordinary_incidence he] at hve
    rw [A.ordinary_incidence hf] at hvf
    rcases hve with rfl | rfl
    · exact hvf.elim Or.inl (fun h => False.elim (A.shores e f he hf h))
    · exact hvf.elim (fun h => False.elim (A.shores f e hf he h.symm)) Or.inr
  · rintro (h | h)
    · exact ⟨A.left e, (A.ordinary_incidence he _).mpr (.inl rfl),
        (A.ordinary_incidence hf _).mpr (.inl h)⟩
    · exact ⟨A.right e, (A.ordinary_incidence he _).mpr (.inr rfl),
        (A.ordinary_incidence hf _).mpr (.inr h)⟩

theorem meet_swap {e f : Sym2 V} (h : Meet e f) : Meet f e := by
  obtain ⟨v, he, hf⟩ := h
  exact ⟨v, hf, he⟩

noncomputable def orientation [Fintype V] : LineDigraph G where
  arc := A.arrow
  adjacent := by
    classical
    intro e f h
    apply SimpleGraph.lineGraph_adj_iff_exists.mpr
    by_cases he : A.z ∈ e.val
    · obtain ⟨hf, hr⟩ := (A.arrow_from_spoke he).mp h
      exact ⟨fun eq => hr.ne (congrArg serial eq), A.z, he, hf⟩
    by_cases hf : A.z ∈ f.val
    · exact ⟨fun eq => he (eq.symm ▸ hf), (A.arrow_to_spoke he hf).mp h⟩
    have pref := (A.arrow_ordinary he hf).mp h
    refine ⟨?_, (A.ordinary_meet he hf).mpr (pref.imp And.left And.left)⟩
    rintro rfl
    exact pref.elim (fun p => lt_irrefl _ p.2) (fun p => lt_irrefl _ p.2)
  oriented := by
    classical
    intro e f adj
    obtain ⟨ne, meet⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp adj
    by_cases he : A.z ∈ e.val <;> by_cases hf : A.z ∈ f.val
    · have diff : serial e ≠ serial f := fun eq => ne (serial_inj eq)
      rcases lt_or_gt_of_ne diff with lt | gt
      · exact .inl ((A.arrow_from_spoke he).mpr ⟨hf, lt⟩)
      · exact .inr ((A.arrow_from_spoke hf).mpr ⟨he, gt⟩)
    · exact .inr ((A.arrow_to_spoke hf he).mpr (meet_swap meet))
    · exact .inl ((A.arrow_to_spoke he hf).mpr meet)
    · have common := (A.ordinary_meet he hf).mp meet
      have diff : (A.res e).val ≠ (A.res f).val :=
        fun eq => ne (A.factor e f he hf common (Fin.ext eq))
      rw [A.arrow_ordinary he hf, A.arrow_ordinary hf he]
      rcases common with left | right <;> rcases lt_or_gt_of_ne diff with lt | gt
      · exact .inr (.inl ⟨left.symm, lt⟩)
      · exact .inl (.inl ⟨left, gt⟩)
      · exact .inl (.inr ⟨right, lt⟩)
      · exact .inr (.inr ⟨right.symm, gt⟩)
  asymmetric := by
    classical
    intro e f h k
    by_cases he : A.z ∈ e.val
    · obtain ⟨hf, hr⟩ := (A.arrow_from_spoke he).mp h
      exact hr.not_gt ((A.arrow_from_spoke hf).mp k).2
    by_cases hf : A.z ∈ f.val
    · exact he ((A.arrow_from_spoke hf).mp k).1
    have crossed (hl : A.left e = A.left f) (hr : A.right e = A.right f) : e = f := by
      apply Subtype.ext
      rw [A.ends e he, A.ends f hf, hl, hr]
    rcases (A.arrow_ordinary he hf).mp h with ⟨hl, hlt⟩ | ⟨hr, hlt⟩ <;>
      rcases (A.arrow_ordinary hf he).mp k with ⟨hl', hlt'⟩ | ⟨hr', hlt'⟩
    · exact hlt.not_gt hlt'
    · exact hlt.ne (congrArg (fun x => (A.res x).val) (crossed hl hr'.symm).symm)
    · exact hlt.ne (congrArg (fun x => (A.res x).val) (crossed hl'.symm hr))
    · exact hlt.not_gt hlt'

private theorem ordinary_kernel [Fintype V] (S : Finset G.edgeSet) (hs : ∀ e ∈ S, A.z ∉ e.val) :
    ∃ K, IsKernel A.orientation S K := by
  classical
  let O := {e : G.edgeSet // A.z ∉ e.val}
  let T := S.subtype (fun e => A.z ∉ e.val)
  let l : O → V := fun e => A.left e.val
  let r : O → V := fun e => A.right e.val
  let a : O → ℕ := fun e => d - (A.res e.val).val
  let b : O → ℕ := fun e => (A.res e.val).val
  have sl (e f : O) (h : l e = l f) (eq : a e = a f) : e = f := by
    apply Subtype.ext
    apply A.factor _ _ e.property f.property (.inl h)
    apply Fin.ext
    have := (A.res e.val).isLt
    have := (A.res f.val).isLt
    dsimp [a] at eq
    omega
  have sr (e f : O) (h : r e = r f) (eq : b e = b f) : e = f :=
    Subtype.ext (A.factor _ _ e.property f.property (.inr h) (Fin.ext eq))
  obtain ⟨K, kt, indep, absorb⟩ := stable_matching l r a b sl sr T
  let K' := K.image Subtype.val
  have hk (e : O) : e.val ∈ K' ↔ e ∈ K := by
    constructor
    · intro h
      obtain ⟨f, hf, eq⟩ := Finset.mem_image.mp h
      exact (Subtype.ext eq : f = e) ▸ hf
    · exact Finset.mem_image_of_mem _
  refine ⟨K', ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_subtype.mp (kt hx)
  · intro e he f hf h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
    have ne : x ≠ y := by
      rintro rfl
      exact A.orientation.asymmetric h h
    have dist := indep x hx y hy ne
    have pref : A.favors x.val y.val := (A.arrow_ordinary x.property y.property).mp h
    exact pref.elim (fun hh => dist.1 hh.1) (fun hh => dist.2 hh.1)
  · intro e he hn
    let x : O := ⟨e, hs e he⟩
    obtain ⟨y, hy, nicer⟩ := absorb x (Finset.mem_subtype.mpr he) (fun h => hn ((hk x).mpr h))
    refine ⟨y.val, (hk y).mpr hy, ?_⟩
    change A.arrow e y.val
    apply (A.arrow_ordinary (hs e he) y.property).mpr
    rcases nicer with ⟨hl, hlt⟩ | ⟨hr, hlt⟩
    · refine Or.inl ⟨hl, ?_⟩
      change d - (A.res e).val < d - (A.res y.val).val at hlt
      omega
    · exact Or.inr ⟨hr, hlt⟩

theorem kernel_perfect [Fintype V] : IsKernelPerfect A.orientation := by
  classical
  intro S
  let T := S.filter fun e : G.edgeSet => A.z ∈ e.val
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp, high⟩ := T.exists_max_image serial hT
    obtain ⟨hpS, hzp⟩ := Finset.mem_filter.mp hp
    let W := S.filter fun e : G.edgeSet => ¬Meet e.val p.val
    have hW {e : G.edgeSet} (he : e ∈ W) : A.z ∉ e.val :=
      fun h => (Finset.mem_filter.mp he).2 ⟨A.z, h, hzp⟩
    obtain ⟨K, kw, ind, absorbs⟩ := A.ordinary_kernel W (fun _ he => hW he)
    have fresh {e : G.edgeSet} (he : e ∈ K) : ¬Meet e.val p.val := (Finset.mem_filter.mp (kw he)).2
    have noSelf : ¬A.orientation.arc p p := fun h => A.orientation.asymmetric h h
    refine ⟨insert p K, Finset.insert_subset hpS (kw.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro e he f hf ha
      have touch := (SimpleGraph.lineGraph_adj_iff_exists.mp (A.orientation.adjacent ha)).2
      rcases Finset.mem_insert.mp he with rfl | heK <;> rcases Finset.mem_insert.mp hf with rfl | hfK
      · exact noSelf ha
      · exact fresh hfK (meet_swap touch)
      · exact fresh heK touch
      · exact ind e heK f hfK ha
    · intro e he hn
      have ne : e ≠ p := fun eq => hn (Finset.mem_insert.mpr (.inl eq))
      by_cases meets : Meet e.val p.val
      · refine ⟨p, Finset.mem_insert_self _ _, ?_⟩
        change A.arrow e p
        by_cases hze : A.z ∈ e.val
        · have le := high e (Finset.mem_filter.mpr ⟨he, hze⟩)
          have lt := le.lt_of_ne (fun eq => ne (serial_inj eq))
          exact (A.arrow_from_spoke hze).mpr ⟨hzp, lt⟩
        · exact (A.arrow_to_spoke hze hzp).mpr meets
      · obtain ⟨f, hf, arr⟩ := absorbs e (Finset.mem_filter.mpr ⟨he, meets⟩)
            (fun hk => hn (Finset.mem_insert_of_mem hk))
        exact ⟨f, Finset.mem_insert_of_mem hf, arr⟩
  · exact A.ordinary_kernel S (fun e he hz => hT ⟨e, Finset.mem_filter.mpr ⟨he, hz⟩⟩)

theorem degree_spoke [Fintype V] [DecidableEq V] {e : G.edgeSet} (he : A.z ∈ e.val) :
    (outNeighbors A.orientation e).card ≤
      (Finset.univ.filter (fun f : G.edgeSet => A.z ∈ f.val)).card - 1 := by
  classical
  let P := Finset.univ.filter fun f : G.edgeSet => A.z ∈ f.val
  have heP : e ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have inc : outNeighbors A.orientation e ⊆ P.erase e := by
    intro f hf
    have ha : A.arrow e f := (mem_outNeighbors A.orientation e f).mp hf
    have h := (A.arrow_from_spoke he).mp ha
    exact Finset.mem_erase.mpr ⟨fun eq => h.2.ne (congrArg serial eq.symm),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
  simpa [Finset.card_erase_of_mem heP] using Finset.card_le_card inc

private theorem same_spoke {p q : G.edgeSet} (hp : A.z ∈ p.val) (hq : A.z ∈ q.val)
    {v : V} (hv : v ≠ A.z) (hvp : v ∈ p.val) (hvq : v ∈ q.val) : p = q :=
  Subtype.ext (Sym2.eq_of_ne_mem hv hvp hp hvq hq)

theorem degree_ordinary [Fintype V] [DecidableEq V] {e : G.edgeSet} (he : A.z ∉ e.val) :
    (outNeighbors A.orientation e).card ≤ d := by
  classical
  let N := outNeighbors A.orientation e
  let slot (f : G.edgeSet) : ℕ := if A.z ∉ f.val then (A.res f).val
    else if A.left e ∈ f.val then 0 else (A.res e).val
  have cases_out {f : G.edgeSet} (hf : f ∈ N) :
      (A.z ∉ f.val ∧ A.left f = A.left e ∧ (A.res f).val < (A.res e).val ∧ slot f = (A.res f).val) ∨
      (A.z ∉ f.val ∧ A.right f = A.right e ∧ (A.res e).val < (A.res f).val ∧ slot f = (A.res f).val) ∨
      (A.z ∈ f.val ∧ A.left e ∈ f.val ∧ slot f = 0) ∨
      (A.z ∈ f.val ∧ A.right e ∈ f.val ∧ slot f = (A.res e).val) := by
    have ha : A.arrow e f := (mem_outNeighbors A.orientation e f).mp hf
    by_cases hz : A.z ∈ f.val
    · have meets : Meet e.val f.val := (A.arrow_to_spoke he hz).mp ha
      by_cases hl : A.left e ∈ f.val
      · exact .inr (.inr (.inl ⟨hz, hl, by simp [slot, hz, hl]⟩))
      · obtain ⟨v, hv, hvf⟩ := meets
        rcases (A.ordinary_incidence he v).mp hv with rfl | rfl
        · exact False.elim (hl hvf)
        · exact .inr (.inr (.inr ⟨hz, hvf, by simp [slot, hz, hl]⟩))
    · have pref : A.favors e f := (A.arrow_ordinary he hz).mp ha
      rcases pref with ⟨h, k⟩ | ⟨h, k⟩
      · exact .inl ⟨hz, h.symm, k, by simp [slot, hz]⟩
      · exact .inr (.inl ⟨hz, h.symm, k, by simp [slot, hz]⟩)
  have lz : A.left e ≠ A.z := fun eq => he (eq ▸ (A.ordinary_incidence he _).mpr (.inl rfl))
  have rz : A.right e ≠ A.z := fun eq => he (eq ▸ (A.ordinary_incidence he _).mpr (.inr rfl))
  have inj : (N : Set G.edgeSet).InjOn slot := by
    intro f hf g hg eq
    have ff := cases_out hf
    have gg := cases_out hg
    have ofLeft {x y : G.edgeSet} (hx : A.z ∉ x.val) (hy : A.z ∉ y.val)
        (hl : A.left x = A.left y) (hr : (A.res x).val = (A.res y).val) : x = y :=
      A.factor _ _ hx hy (.inl hl) (Fin.ext hr)
    have ofRight {x y : G.edgeSet} (hx : A.z ∉ x.val) (hy : A.z ∉ y.val)
        (hl : A.right x = A.right y) (hr : (A.res x).val = (A.res y).val) : x = y :=
      A.factor _ _ hx hy (.inr hl) (Fin.ext hr)
    have nonzero {x p : G.edgeSet} (hx : A.z ∉ x.val) (hp : A.z ∈ p.val)
        (hl : A.left x = A.left e) (touch : A.left e ∈ p.val) : (A.res x).val ≠ 0 :=
      A.broken x p hx hp (hl.symm ▸ touch)
    rcases ff with ⟨hf₁, hf₂, hf₃, hf₄⟩ | ⟨hf₁, hf₂, hf₃, hf₄⟩ |
      ⟨hf₁, hf₂, hf₃⟩ | ⟨hf₁, hf₂, hf₃⟩ <;>
      rcases gg with ⟨hg₁, hg₂, hg₃, hg₄⟩ | ⟨hg₁, hg₂, hg₃, hg₄⟩ |
        ⟨hg₁, hg₂, hg₃⟩ | ⟨hg₁, hg₂, hg₃⟩
    · exact ofLeft hf₁ hg₁ (hf₂.trans hg₂.symm) (by omega)
    · omega
    · exact False.elim ((nonzero hf₁ hg₁ hf₂ hg₂) (by omega))
    · omega
    · omega
    · exact ofRight hf₁ hg₁ (hf₂.trans hg₂.symm) (by omega)
    · omega
    · omega
    · exact False.elim ((nonzero hg₁ hf₁ hg₂ hf₂) (by omega))
    · omega
    · exact A.same_spoke hf₁ hg₁ lz hf₂ hg₂
    · exact False.elim ((A.broken e f he hf₁ hf₂) (by omega))
    · omega
    · omega
    · exact False.elim ((A.broken e g he hg₁ hg₂) (by omega))
    · exact A.same_spoke hf₁ hg₁ rz hf₂ hg₂
  have maps : Set.MapsTo slot N (Finset.range d) := by
    intro f _
    apply Finset.mem_range.mpr
    have hd := (A.res e).isLt
    have hf := (A.res f).isLt
    dsimp [slot]
    split_ifs <;> omega
  simpa using Finset.card_le_card_of_injOn slot maps inj

end ApexOrder

section FactorizedApex

variable {H : SimpleGraph V} {d : ℕ} (C : H.Coloring (Fin 2)) (R : Finset (Sym2 V))

structure OrdinaryData (e : (apexGraph H R).edgeSet) where
  a : V
  b : V
  edge : e.val = s(some a, some b)
  adjacent : H.Adj a b
  kept : s(a,b) ∉ R
  leftColor : C a = 0
  rightColor : C b = 1

theorem ordinary_data (e : (apexGraph H R).edgeSet) (hz : none ∉ e.val) :
    Nonempty (OrdinaryData C R e) := by
  obtain ⟨e, h⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    cases u with
    | none => exact False.elim (hz (Sym2.mem_mk_left _ _))
    | some u =>
      cases v with
      | none => exact False.elim (hz (Sym2.mem_mk_right _ _))
      | some v =>
        have h' : H.Adj u v ∧ s(u,v) ∉ R := h
        have two : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
        rcases two _ _ (C.valid h'.1) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨⟨u, v, rfl, h'.1, h'.2, hu, hv⟩⟩
        · exact ⟨⟨v, u, Sym2.eq_swap, h'.1.symm,
            fun hmem => h'.2 (Sym2.eq_swap ▸ hmem), hv, hu⟩⟩

theorem port_of_spoke {p : (apexGraph H R).edgeSet} {v : V}
    (hz : none ∈ p.val) (hv : some v ∈ p.val) : IsPort R v := by
  have he : p.val = s(none, some v) :=
    Sym2.eq_of_ne_mem (by simp) hz hv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  have hp := p.property
  rw [he] at hp
  exact hp

variable [Fintype V] [DecidableEq V]

noncomputable def orderFromFactors (i₀ : Fin d) (P : OneFactorization H d)
    (hR : R ⊆ P.factor i₀) : ApexOrder (apexGraph H R) d := by
  classical
  let L := apexGraph H R
  let old (e : L.edgeSet) (h : none ∉ e.val) := Classical.choice (ordinary_data C R e h)
  let tag (e : H.edgeSet) := Classical.choose (P.partition e.val (mem_games.mpr e.property))
  have tagged (e : H.edgeSet) : e.val ∈ P.factor (tag e) :=
    (Classical.choose_spec (P.partition e.val (mem_games.mpr e.property))).1
  let zero : Fin d := ⟨0, by have := i₀.isLt; omega⟩
  let perm := Equiv.swap i₀ zero
  have pzero : perm i₀ = zero := Equiv.swap_apply_left _ _
  let src (e : L.edgeSet) (h : none ∉ e.val) : H.edgeSet :=
    ⟨s((old e h).a, (old e h).b), H.mem_edgeSet.mpr (old e h).adjacent⟩
  refine {
    z := none
    left := fun e => if h : none ∉ e.val then some (old e h).a else none
    right := fun e => if h : none ∉ e.val then some (old e h).b else none
    res := fun e => if h : none ∉ e.val then perm (tag (src e h)) else zero
    ends := ?_, shores := ?_, factor := ?_, broken := ?_ }
  · intro e he
    simpa only [dite_eq_left he] using (old e he).edge
  · intro e f he hf
    simp only [dite_eq_left he, dite_eq_left hf, ne_eq, Option.some.injEq]
    intro eq
    have bad : (0 : Fin 2) = 1 :=
      (old e he).leftColor.symm.trans ((congrArg C eq).trans (old f hf).rightColor)
    exact (by decide : (0 : Fin 2) ≠ 1) bad
  · intro e f he hf touch eq
    simp only [dite_eq_left he, dite_eq_left hf, Option.some.injEq] at touch eq
    have same := perm.injective eq
    have hmatch := (P.matching (tag (src e he))).2.2
    have hf' : (src f hf).val ∈ P.factor (tag (src e he)) := by rw [same]; exact tagged (src f hf)
    have meets : Meet (src e he).val (src f hf).val := by
      rcases touch with h | h
      · exact ⟨(old e he).a, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨(old e he).b, Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
    have srcEq : (src e he).val = (src f hf).val := by
      by_contra h
      exact hmatch _ (tagged _) _ hf' h meets
    apply Subtype.ext
    rw [(old e he).edge, (old f hf).edge]
    exact congrArg (Sym2.map (some : V → Option V)) srcEq
  · intro e p he hp hl eq
    simp only [dite_eq_left he] at hl eq
    have same : tag (src e he) = i₀ := perm.injective ((Fin.ext eq).trans pzero.symm)
    obtain ⟨f, hf, ha⟩ := port_of_spoke (H := H) (p := p) R hp hl
    have hsrc : (src e he).val ∈ P.factor i₀ := same ▸ tagged (src e he)
    have ne : (src e he).val ≠ f := fun h =>
      (old e he).kept (by change (src e he).val ∈ R; rw [h]; exact hf)
    exact (P.matching i₀).2.2 _ hsrc _ (hR hf) ne
      ⟨(old e he).a, Sym2.mem_mk_left _ _, ha⟩

private theorem spoke_count :
    (Finset.univ.filter (fun f : (apexGraph H R).edgeSet => none ∈ f.val)).card ≤ 2*R.card := by
  classical
  let P := Finset.univ.filter (fun f : (apexGraph H R).edgeSet => none ∈ f.val)
  let ports := R.biUnion Sym2.toFinset
  let lift (v : V) : Sym2 (Option V) := s(none, some v)
  have subset : P.image Subtype.val ⊆ ports.image lift := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have hz := (Finset.mem_filter.mp he).2
    obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hz
    cases v with
    | none =>
      have hp := e.property
      rw [hv] at hp
      exact False.elim ((apexGraph H R).loopless.irrefl none hp)
    | some v =>
      have hport : IsPort R v := port_of_spoke (H := H) (p := e) R hz
        (by rw [hv]; exact Sym2.mem_mk_right _ _)
      obtain ⟨f, hf, hfv⟩ := hport
      exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨f, hf, Sym2.mem_toFinset.mpr hfv⟩, hv.symm⟩
  calc
    P.card = (P.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (ports.image lift).card := Finset.card_le_card subset
    _ ≤ ports.card := Finset.card_image_le
    _ ≤ ∑ f ∈ R, f.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ R, 2 := by
      apply Finset.sum_le_sum
      intro f _
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = 2*R.card := by simp [Nat.mul_comm]

theorem lemma3_2 : Lemma3_2_ApexStmt.{u} := by
  classical
  intro V _ _ H d m i₀ P R _ bip cut size _ room
  obtain ⟨C⟩ := bip
  let A := orderFromFactors C R i₀ P cut
  have bound : (Finset.univ.filter (fun f : (apexGraph H R).edgeSet => none ∈ f.val)).card ≤ 2*m :=
    size ▸ spoke_count (H := H) R
  have spoke (e : (apexGraph H R).edgeSet) (he : none ∈ e.val) :
      (outNeighbors A.orientation e).card ≤ 2*m - 1 := (A.degree_spoke he).trans (Nat.sub_le_sub_right bound 1)
  refine ⟨A.orientation, A.kernel_perfect, ?_, spoke⟩
  intro e
  by_cases he : none ∈ e.val
  · have := spoke e he
    omega
  · exact A.degree_ordinary he

end FactorizedApex

end SchauzAbsence.KernelOnline
