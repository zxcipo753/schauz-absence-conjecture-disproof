module

public import SchauzAbsence.Exchange

@[expose] public section

namespace SchauzAbsence.Optimizer

open SpecGate
open scoped Classical BigOperators

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {S : SimpleGraph W}
    {d t : ℕ} {Z : Finset W} {m : W → ℕ}

noncomputable def price (Z : Finset W) (m : W → ℕ) (t : ℕ) (T : Finset S.edgeSet) :=
  ∑ z ∈ Z, (m z + edgeDegree T z - 2*t)

theorem compare (bip : S.IsBipartite) (centers : ∀ y ∉ Z, S.degree y = d)
    (degrees : ∀ z ∈ Z, S.degree z + 2*m z = d) (ht : 1 ≤ t) (td : t ≤ d) :
    ∃ P : Finset S.edgeSet, (∀ v, edgeDegree P v ≤ t) ∧
      (∀ v, edgeDegree Pᶜ v ≤ d-t) ∧ ∀ y ∉ Z, edgeDegree P y = t := by
  obtain ⟨P,near⟩ := Rounding.proportional (by omega) td S bip
  have deg (v : W) : S.degree v ≤ d := by
    by_cases hv : v ∈ Z
    · have := degrees v hv
      omega
    · exact (centers v hv).le
  have upper (v : W) : edgeDegree P v ≤ t :=
    Transition.ceiling (near v).1 ((Nat.mul_le_mul_left t (deg v)).trans_eq (Nat.mul_comm t d))
  have rest (v : W) : edgeDegree Pᶜ v ≤ d-t := by
    have eq := congrArg (fun x => d*x) (Split.split_count P v)
    rw [Nat.mul_add] at eq
    have a : d*edgeDegree Pᶜ v < (d-t)*S.degree v+d := by
      have := (near v).2
      rw [Nat.sub_mul]
      omega
    exact Transition.ceiling a ((Nat.mul_le_mul_left (d-t) (deg v)).trans_eq (Nat.mul_comm _ _))
  refine ⟨P,upper,rest,?_⟩
  intro y hy
  have := (Split.split_count P y).trans (centers y hy)
  have := upper y
  have := rest y
  omega

theorem saturate (bip : S.IsBipartite) (Z : Finset W) (m : W → ℕ)
    (P : Finset S.edgeSet) (upper : ∀ v, edgeDegree P v ≤ t)
    (full : ∀ y ∉ Z, edgeDegree P y = t) :
    ∃ T : Finset S.edgeSet, (∀ v, edgeDegree T v ≤ t) ∧ (∀ y ∉ Z, edgeDegree T y = t) ∧
      price Z m t T ≤ repairFormula S Z m t := by
  classical
  let a := ∑ z ∈ Z, (m z-2*t)
  let Wt := maxWeight S Z m t
  let feasible := Finset.univ.filter (BMatching (S := S) Z m t)
  have empty : (∅ : Finset S.edgeSet) ∈ feasible :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => by simp [edgeDegree]⟩
  obtain ⟨M,hM,opt⟩ := Finset.exists_mem_eq_sup feasible ⟨_,empty⟩ (incidenceWeight Z)
  change Wt = incidenceWeight Z M at opt
  have legal : BMatching Z m t M := (Finset.mem_filter.mp hM).2
  have start : price Z m t M = a := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    have le := legal z
    rw [portCapacity,ite_eq_left hz] at le
    omega
  let sets := Finset.univ.filter (fun T : Finset S.edgeSet =>
    (∀ v, edgeDegree T v ≤ t) ∧ price Z m t T + Wt ≤ a + incidenceWeight Z T)
  have h : M ∈ sets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,by rw [start,opt]⟩
    intro v
    have le := legal v
    unfold portCapacity at le
    split at le <;> omega
  obtain ⟨T,hT,best⟩ := Finset.exists_max_image sets (incidenceWeight Z) ⟨M,h⟩
  obtain ⟨good,cost⟩ := (Finset.mem_filter.mp hT).2
  have done (x : W) (hx : x ∉ Z) : edgeDegree T x = t := by
    by_contra neq
    have short : edgeDegree T x < edgeDegree P x := by rw [full x hx]; exact lt_of_le_of_ne (good x) neq
    obtain ⟨C⟩ := bip
    let side (v : W) := C v = C x
    have cross (e : S.edgeSet) (_ : e ∈ T ∪ P) (v w : W) (eq : e.val = s(v,w)) :
        side v ↔ ¬side w := by
      have hv := e.property
      rw [eq] at hv
      have two : ∀ i j k : Fin 2, i ≠ j → (i = k ↔ ¬j = k) := by decide
      exact two _ _ _ (C.valid (S.mem_edgeSet.mp hv))
    obtain ⟨U,_,y,_,gain,last,fixed⟩ := Exchange.move side T P cross x rfl short
    have ok (v : W) : edgeDegree U v ≤ t := by
      have := good v
      have := upper v
      by_cases vx : v = x
      · subst v
        omega
      by_cases vy : v = y
      · subst v
        rcases last with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      rw [fixed v vx vy]
      exact good v
    have inc : incidenceWeight Z T < incidenceWeight Z U := by
      refine Finset.sum_lt_sum ?_ ⟨x,Finset.mem_compl.mpr hx,by omega⟩
      intro v hv
      by_cases vx : v = x
      · subst v
        omega
      by_cases vy : v = y
      · subst v
        have := full y (Finset.mem_compl.mp hv)
        have := good y
        rcases last with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      exact (fixed v vx vy).ge
    have charge : price Z m t U ≤ price Z m t T + 1 := by
      have step (z : W) (hz : z ∈ Z) : m z + edgeDegree U z - 2*t ≤
          m z + edgeDegree T z - 2*t + (if z = y then 1 else 0) := by
        have zx : z ≠ x := fun eq => hx (eq ▸ hz)
        by_cases zy : z = y
        · subst z
          rw [ite_eq_left rfl]
          rcases last with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
        rw [fixed z zx zy,ite_eq_right zy,Nat.add_zero]
      have bound := Finset.sum_le_sum (s := Z) step
      rw [Finset.sum_add_distrib] at bound
      refine bound.trans (Nat.add_le_add le_rfl ?_)
      simp only [Finset.sum_ite_eq']
      split <;> omega
    exact inc.not_ge (best U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,by omega⟩))
  have w : incidenceWeight Z T = t*Zᶜ.card := by
    calc
      _ = ∑ _y ∈ Zᶜ, t := Finset.sum_congr rfl (fun y hy => done y (Finset.mem_compl.mp hy))
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  rw [w] at cost
  refine ⟨T,good,done,?_⟩
  change price Z m t T ≤ a + t*Zᶜ.card - Wt
  omega

def link (Z : Finset W) (e : S.edgeSet) := ∃ z ∈ Z, z ∈ e.val

omit [Fintype W] in
theorem extract (Z : Finset W) (T : Finset S.edgeSet) :
    ∃ R L : Finset S.edgeSet, (∀ e ∈ R, ¬link Z e) ∧ (∀ e ∈ L, link Z e) ∧
      (∀ v, edgeDegree R v + edgeDegree L v = edgeDegree T v) ∧
      ∀ z ∈ Z, edgeDegree L z = edgeDegree T z := by
  let L := T.filter (link Z)
  let R := T.filter (fun e => ¬link Z e)
  refine ⟨R,L,fun _ h => (Finset.mem_filter.mp h).2,fun _ h => (Finset.mem_filter.mp h).2,?_,?_⟩
  · intro v
    have split (p : S.edgeSet → Prop) [DecidablePred p] :
        (T.filter p).filter (fun e => v ∈ e.val) = (T.filter (fun e => v ∈ e.val)).filter p := by
      ext
      simp [and_right_comm]
    unfold edgeDegree R L
    rw [split,split,Nat.add_comm,Finset.card_filter_add_card_filter_not]
  · intro z hz
    unfold edgeDegree
    congr 1
    ext e
    simp only [L,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,⟨z,hz,h.2⟩⟩,h.2⟩⟩

theorem fill (indep : ∀ z ∈ Z, ∀ w ∈ Z, ¬S.Adj z w)
    (degrees : ∀ z ∈ Z, S.degree z + 2*m z = d)
    (R L P : Finset S.edgeSet) (links : ∀ e ∈ L, link Z e) (other : ∀ e ∈ P, link Z e)
    (low : ∀ v, edgeDegree L v ≤ t) (high : ∀ v, edgeDegree P v ≤ t)
    (center : ∀ y ∉ Z, t ≤ edgeDegree R y + edgeDegree L y)
    (apex : ∀ z ∈ Z, S.degree z ≤ d-t + edgeDegree P z) :
    ∃ U : Finset S.edgeSet, (∀ e ∈ U, link Z e) ∧ (∀ v, edgeDegree U v ≤ t) ∧
      (∀ y ∉ Z, t ≤ edgeDegree R y + edgeDegree U y) ∧
      (∀ z ∈ Z, S.degree z ≤ d-t + edgeDegree U z) ∧ price Z m t U ≤ price Z m t L := by
  classical
  let sets := Finset.univ.filter (fun U : Finset S.edgeSet =>
    (∀ e ∈ U, link Z e) ∧ (∀ v, edgeDegree U v ≤ t) ∧
    (∀ y ∉ Z, t ≤ edgeDegree R y + edgeDegree U y) ∧ price Z m t U ≤ price Z m t L)
  let gap (T : Finset S.edgeSet) (z : W) := S.degree z - (d-t + edgeDegree T z)
  let loss (T : Finset S.edgeSet) := ∑ z ∈ Z, gap T z
  have h : L ∈ sets := Finset.mem_filter.mpr ⟨Finset.mem_univ _,links,low,center,le_rfl⟩
  obtain ⟨T,hT,best⟩ := Finset.exists_min_image sets loss ⟨L,h⟩
  obtain ⟨inside,ok,full,cost⟩ := (Finset.mem_filter.mp hT).2
  refine ⟨T,inside,ok,full,?_,cost⟩
  intro x hx
  by_contra! bad
  have short : edgeDegree T x < edgeDegree P x := by have := apex x hx; omega
  have cross (e : S.edgeSet) (he : e ∈ T ∪ P) (v w : W) (eq : e.val = s(v,w)) :
      v ∈ Z ↔ ¬w ∈ Z := by
    have hl : link Z e := (Finset.mem_union.mp he).elim (inside e) (other e)
    obtain ⟨z,hz,mem⟩ := hl
    have hv := e.property
    rw [eq] at mem hv
    have no := fun a b => indep v a w b (S.mem_edgeSet.mp hv)
    rcases Sym2.mem_iff.mp mem with rfl | rfl <;> tauto
  obtain ⟨U,sub,y,_,gain,last,fixed⟩ := Exchange.move (fun v => v ∈ Z) T P cross x hx short
  have bound (v : W) : edgeDegree U v ≤ t := by
    have := ok v
    have := high v
    by_cases vx : v = x
    · subst v
      omega
    by_cases vy : v = y
    · subst v
      rcases last with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
    rw [fixed v vx vy]
    exact ok v
  have fewer (v : W) (hv : v ∈ Z) (ne : v ≠ x) :
      edgeDegree U v ≤ edgeDegree T v ∧ gap U v ≤ gap T v := by
    by_cases vy : v = y
    · subst v
      obtain ⟨_,a,b⟩ := last.resolve_right (fun k => k.1 hv)
      have := apex y hv
      unfold gap
      omega
    unfold gap
    rw [fixed v ne vy]
    exact ⟨le_rfl,le_rfl⟩
  have legal : U ∈ sets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e he =>
      (Finset.mem_union.mp (sub he)).elim (inside e) (other e),bound,?_,?_⟩
    · intro v hv
      have vx : v ≠ x := fun eq => hv (eq.symm ▸ hx)
      have := full v hv
      by_cases vy : v = y
      · subst v
        obtain ⟨_,a,_⟩ := last.resolve_left (fun k => hv k.1)
        omega
      rwa [fixed v vx vy]
    · refine le_trans ?_ cost
      apply Finset.sum_le_sum
      intro v hv
      by_cases vx : v = x
      · subst v
        have := degrees x hx
        have := bound x
        omega
      have := (fewer v hv vx).1
      omega
  have strict : gap U x < gap T x := by unfold gap; omega
  refine (best U legal).not_gt (Finset.sum_lt_sum ?_ ⟨x,hx,strict⟩)
  intro v hv
  by_cases vx : v = x
  · exact vx ▸ strict.le
  exact (fewer v hv vx).2

omit [Fintype W] in
theorem union_count {R L : Finset S.edgeSet} (dis : Disjoint R L) (v : W) :
    edgeDegree (R ∪ L) v = edgeDegree R v + edgeDegree L v := by
  unfold edgeDegree
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)]

theorem special_selection : SpecialSelectionStmt.{u} := by
  classical
  intro V _ _ G A n k r bip indep cen deg hr rk
  obtain ⟨P,upper,rest,allP⟩ := compare bip cen deg hr rk
  obtain ⟨T,cap,full,cost⟩ := saturate bip A n P upper allP
  obtain ⟨R,L,inner,links,splitT,top⟩ := extract A T
  obtain ⟨_,B,_,other,splitP,high⟩ := extract A P
  have leL (v : V) : edgeDegree L v ≤ r := by have := splitT v; have := cap v; omega
  have leB (v : V) : edgeDegree B v ≤ r := by have := splitP v; have := upper v; omega
  have atY (v : V) (hv : v ∉ A) : r ≤ edgeDegree R v + edgeDegree L v := by
    rw [splitT,full v hv]
  have atZ (v : V) (hv : v ∈ A) : G.degree v ≤ k-r + edgeDegree B v := by
    rw [high v hv,← Split.split_count P v]
    have := rest v
    omega
  obtain ⟨U,linkU,capU,met,ended,charge⟩ := fill indep deg R L B links other leL leB atY atZ
  have dis : Disjoint R U := Finset.disjoint_left.mpr (fun e a b => inner e a (linkU e b))
  refine ⟨R,U,fun e h v hv a => inner e h ⟨v,a,hv⟩,linkU,?_,?_⟩
  · intro v
    have := splitT v
    have := cap v
    refine ⟨by omega,capU v,?_⟩
    have eq := Split.split_count (R ∪ U) v
    rw [union_count dis] at eq
    by_cases hv : v ∈ A
    · have := ended v hv
      omega
    · have := met v hv
      have := cen v hv
      omega
  · have eq : price A n r L = price A n r T :=
      Finset.sum_congr rfl (fun z hz => by rw [top z hz])
    exact charge.trans (eq.le.trans cost)

end SchauzAbsence.Optimizer
