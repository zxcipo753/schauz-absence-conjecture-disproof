module

public import SchauzAbsence.GirthLobes
public import SchauzAbsence.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.EditDistance

open SchauzAbsence.SpecGate
open scoped BigOperators Classical

universe u

/-- Partition a color class according to whether it was available before the edits.
A blocked edge certifies a changed vertex inside the chosen subgraph. -/
theorem lemma5_1 : Lemma5_1_EditsStmt.{u} := by
  classical
  intro V _ _ G F q f₀ M Φ capacity
  let S := subEdges F
  let free (e : G.edgeSet) := ∀ v ∈ e.val, f₀ v ≠ Φ.eColor e
  let A := S.filter free
  let B := S.filter (fun e => ¬free e)
  let X := Finset.univ.filter (fun v => v ∈ F.verts ∧ Φ.vColor v ≠ f₀ v)
  have split : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not (s := S) free
  have free_bound : A.card ≤ ∑ c, M c := by
    calc
      A.card = ∑ c : Fin q, (A.filter (fun e => Φ.eColor e = c)).card :=
        Finset.card_eq_sum_card_fiberwise (s := A) (f := Φ.eColor) (t := Finset.univ)
          (fun e _ => Finset.mem_univ (Φ.eColor e))
      _ ≤ ∑ c, M c := by
        apply Finset.sum_le_sum
        intro c _
        apply capacity c
        · intro e he
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        · intro e he v hv
          obtain ⟨hA, hcol⟩ := Finset.mem_filter.mp he
          exact hcol ▸ (Finset.mem_filter.mp hA).2 v hv
        · intro e he f hf hef touch
          exact Φ.edges e f hef touch
            ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
  have witness (e : B) : ∃ v, v ∈ e.val.val ∧ f₀ v = Φ.eColor e.val := by
    have h : ¬free e.val := (Finset.mem_filter.mp e.property).2
    by_contra! hn
    exact h hn
  let charge (e : B) := Classical.choose (witness e)
  have hits (e : B) : charge e ∈ e.val.val ∧ f₀ (charge e) = Φ.eColor e.val :=
    Classical.choose_spec (witness e)
  have used (e : B) : charge e ∈ X := by
    have hs : e.val ∈ S := (Finset.mem_filter.mp e.property).1
    have hf : e.val.val ∈ F.edgeSet := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      SimpleGraph.Subgraph.mem_verts_of_mem_edge hf (hits e).1, ?_⟩
    exact fun eq => Φ.incidence e.val (charge e) (hits e).1 (eq.trans (hits e).2)
  have distinct : Function.Injective charge := by
    intro e f eq
    apply Subtype.ext
    by_contra nef
    have hf : charge e ∈ f.val.val := eq ▸ (hits f).1
    have colors : Φ.eColor e.val = Φ.eColor f.val :=
      (hits e).2.symm.trans ((congrArg f₀ eq).trans (hits f).2)
    exact Φ.edges e.val f.val nef ⟨charge e, (hits e).1, hf⟩ colors
  have changed_bound : B.card ≤ X.card := by
    simpa using (Finset.card_le_card_of_injOn (s := B.attach) (t := X) charge
      (fun e _ => used e) distinct.injOn)
  refine ⟨?_, ?_⟩
  · change S.card ≤ (∑ c, M c) + X.card
    omega
  · apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩

/-- Consequence in terms of the total number of vertex edits. -/
theorem capacity_bound {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : G.Subgraph) {q : ℕ} (f₀ : V → Fin q) (M : Fin q → ℕ) (Φ : TotalColoring G q)
    (bounds : ∀ c, CapacityBound F f₀ c (M c)) :
    (subEdges F).card ≤ (∑ c, M c) + editCount Φ f₀ := by
  obtain ⟨inside, total⟩ := lemma5_1 G F q f₀ M Φ bounds
  exact inside.trans (Nat.add_le_add_left total _)

/-- A local description of a total coloring by ordered endpoints. The star
condition is injectivity on the neighbors of each vertex. -/
structure LocalColors {V : Type*} (G : SimpleGraph V) (q : ℕ) where
  vertex : V → ℕ
  edge : ∀ (x y : V), G.Adj x y → ℕ
  symmetric : ∀ (x y : V) (h : G.Adj x y), edge y x h.symm = edge x y h
  boundedV : ∀ x, vertex x < q
  boundedE : ∀ (x y : V) (h : G.Adj x y), edge x y h < q
  adjacent : ∀ x y, G.Adj x y → vertex x ≠ vertex y
  incident : ∀ (x y : V) (h : G.Adj x y), vertex x ≠ edge x y h
  star : ∀ (x y v : V) (h : G.Adj x y) (k : G.Adj x v), edge x y h = edge x v k → y = v

def LocalColors.total {V : Type*} {G : SimpleGraph V} {q : ℕ} (C : LocalColors G q) : TotalColoring G q where
  vColor x := ⟨C.vertex x,C.boundedV x⟩
  eColor := SimpleGraph.EdgeLabeling.mk (fun x y h => (⟨C.edge x y h,C.boundedE x y h⟩ : Fin q))
    (fun x y h => Fin.ext (C.symmetric x y h))
  vertices h eq := C.adjacent _ _ h (congrArg Fin.val eq)
  incidence := by
    rintro ⟨e,he⟩ x hx eq
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact C.incident x y (G.mem_edgeSet.mp he) (congrArg Fin.val eq)
  edges := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ ne ⟨x,hx,hy⟩ eq
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hy
    have same := C.star x y v (G.mem_edgeSet.mp he) (G.mem_edgeSet.mp hf) (congrArg Fin.val eq)
    exact ne (Subtype.ext (congrArg (s(x,·)) same))

namespace Spokes

/-- Positions 0 and 3 receive the exceptional names 1 and 0.
The other positions run through the fresh names, skipping the bridge name. -/
def color (reserve n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 3 then 0 else
    let v := if n < 3 then n+2 else n+1
    if reserve ≤ v then v+1 else v

theorem injective (r : ℕ) : Function.Injective (color r) := by
  intro x y h
  unfold color at h
  dsimp only at h
  split_ifs at h <;> omega

theorem high {r n : ℕ} (h₁ : n ≠ 0) (h₂ : n ≠ 3) : 3 ≤ color r n := by
  unfold color
  dsimp only
  split_ifs <;> omega

theorem bound {r n d : ℕ} (hn : n < d) (hd : 4 ≤ d) : color r n < d+2 := by
  unfold color
  dsimp only
  split_ifs <;> omega

theorem skips {r n : ℕ} (hr : 3 ≤ r) : color r n ≠ r := by
  unfold color
  dsimp only
  split_ifs <;> omega

end Spokes

namespace LobeColor

open GirthLobes

variable {X : Type*} [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d m : ℕ}

variable (P : OneFactorization H d) (i₀ : Fin d) (a b : X) (C : H.Coloring (Fin 2)) (r : ℕ)

def blue (j : Fin m) := Spokes.color r (2*j.val)
def red (j : Fin m) := Spokes.color r (2*j.val+1)
def broken (j : Fin m) := if j.val = 1 then blue r j else red r j

private theorem blue_high {j : Fin m} (hj : j.val ≠ 0) : 3 ≤ blue r j :=
  Spokes.high (by omega) (by omega)
theorem red_high {j : Fin m} (hj : j.val ≠ 1) : 3 ≤ red r j :=
  Spokes.high (by omega) (by omega)
private theorem br_high (j : Fin m) : 3 ≤ broken r j := by
  unfold broken
  split
  · apply blue_high; omega
  · apply red_high; assumption

theorem br_bound (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) : broken r j < d+2 := by
  unfold broken
  split <;> apply Spokes.bound <;> have := j.isLt <;> omega

noncomputable def label (e : H.edgeSet) : Fin d :=
  Classical.choose (P.partition e.val (mem_games.mpr e.property))

private theorem label_mem (e : H.edgeSet) : e.val ∈ P.factor (label P e) :=
  (Classical.choose_spec (P.partition e.val (mem_games.mpr e.property))).1

private theorem labels_proper : IsProperEdgeColoring H d (label P) := by
  intro e f ne meet eq
  have hf : f.val ∈ P.factor (label P e) := by rw [eq]; exact label_mem P f
  exact (P.matching _).2.2 _ (label_mem P e) _ hf (fun h => ne (Subtype.ext h)) meet

def base (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) (i : Fin d) : ℕ :=
  let q : Fin d := ⟨broken r j-2,by have := br_bound r room hm j; omega⟩
  2 + ((Equiv.swap i₀ q) i).val

private theorem base_zero (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) :
    base i₀ r room hm j i₀ = broken r j := by
  simp only [base, Equiv.swap_apply_left]
  have := br_high r j
  omega

private theorem base_inj (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) :
    Function.Injective (base i₀ r room hm j) := by
  intro u v eq
  unfold base at eq
  exact (Equiv.swap _ _).injective (Fin.ext (Nat.add_left_cancel eq))

private theorem base_lo (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) (i : Fin d) :
    2 ≤ base i₀ r room hm j i := Nat.le_add_right _ _

theorem base_hi (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) (i : Fin d) :
    base i₀ r room hm j i < d+2 := by
  unfold base
  have h (x : Fin d) : 2 + x.val < d+2 := by omega
  apply h

variable (room : 2*m ≤ d) (hm : 2 ≤ m)

noncomputable def mainColor (j : Fin m) (e : H.edgeSet) :=
  base i₀ r room hm j (label P e)

noncomputable def oldEdge (j : Fin m) (e : H.edgeSet) : ℕ :=
  if 2 ≤ j.val ∧ a ∈ e.val ∧ mainColor P i₀ r room hm j e = blue r j then 0
  else mainColor P i₀ r room hm j e

def pinned (j : Fin m) (x : X) :=
  if 2 ≤ j.val ∧ x = a then red r j else (C x).val

private theorem no_broken (deleted : s(a,b) ∈ P.factor i₀) {e : H.edgeSet}
    (other : e.val ≠ s(a,b)) (port : a ∈ e.val ∨ b ∈ e.val) (j : Fin m) :
    mainColor P i₀ r room hm j e ≠ broken r j := by
  intro eq
  have lbl : label P e = i₀ := base_inj i₀ r room hm j (eq.trans (base_zero i₀ r room hm j).symm)
  have mem : e.val ∈ P.factor i₀ := lbl ▸ label_mem P e
  apply (P.matching i₀).2.2 _ mem _ deleted other
  exact port.elim (fun h => ⟨a,h,Sym2.mem_mk_left _ _⟩) (fun h => ⟨b,h,Sym2.mem_mk_right _ _⟩)

theorem old_proper (j : Fin m) {e f : H.edgeSet} (ne : e ≠ f) (meet : Meet e.val f.val) :
    oldEdge P i₀ a r room hm j e ≠ oldEdge P i₀ a r room hm j f := by
  have hl := labels_proper P e f ne meet
  have diff : mainColor P i₀ r room hm j e ≠ mainColor P i₀ r room hm j f :=
    fun eq => hl (base_inj i₀ r room hm j eq)
  have loe := base_lo i₀ r room hm j (label P e)
  have lof := base_lo i₀ r room hm j (label P f)
  change 2 ≤ mainColor P i₀ r room hm j e at loe
  change 2 ≤ mainColor P i₀ r room hm j f at lof
  unfold oldEdge
  split_ifs with he hf <;> grind

omit [Fintype X] in
theorem pin_adj (j : Fin m) {x y : X} (adj : H.Adj x y) :
    pinned a C r j x ≠ pinned a C r j y := by
  have diff : (C x).val ≠ (C y).val := fun h => C.valid adj (Fin.ext h)
  have ne := adj.ne
  have hx := (C x).isLt
  have hy := (C y).isLt
  unfold pinned
  split_ifs with h k
  · exact False.elim (ne (h.2.trans k.2.symm))
  · have := red_high r (j := j) (by omega)
    omega
  · have := red_high r (j := j) (by omega)
    omega
  · exact diff

theorem old_incident (deleted : s(a,b) ∈ P.factor i₀) (ca : C a = 0)
    (j : Fin m) {x y : X} (adj : H.Adj x y) (survives : s(x,y) ≠ s(a,b)) :
    pinned a C r j x ≠ oldEdge P i₀ a r room hm j ⟨s(x,y),H.mem_edgeSet.mpr adj⟩ := by
  let e : H.edgeSet := ⟨s(x,y),H.mem_edgeSet.mpr adj⟩
  have hc := (C x).isLt
  have lo : 2 ≤ mainColor P i₀ r room hm j e := base_lo _ _ _ _ _ _
  change pinned a C r j x ≠ oldEdge P i₀ a r room hm j e
  by_cases h : 2 ≤ j.val ∧ x = a
  · obtain ⟨hj, hx⟩ := h
    subst x
    have hr := red_high r (j := j) (by omega)
    have nb := no_broken P i₀ a b r room hm deleted (e := e) survives (.inl (Sym2.mem_mk_left _ _)) j
    simp only [broken, ite_eq_right (show j.val ≠ 1 by omega)] at nb
    rw [pinned, ite_eq_left ⟨hj, rfl⟩, oldEdge]
    split <;> omega
  · rw [pinned,ite_eq_right h,oldEdge]
    split
    · rename_i exc
      rcases Sym2.mem_iff.mp exc.2.1 with eq | eq
      · exact False.elim (h ⟨exc.1,eq.symm⟩)
      · have notZero : C x ≠ 0 := by simpa [← eq,ca] using C.valid adj
        exact fun z => notZero (Fin.ext z)
    · omega

private theorem ordinary_vs_spoke (deleted : s(a,b) ∈ P.factor i₀) (j : Fin m)
    (e : H.edgeSet) (survives : e.val ≠ s(a,b)) :
    (a ∈ e.val → oldEdge P i₀ a r room hm j e ≠ blue r j) ∧
    (b ∈ e.val → oldEdge P i₀ a r room hm j e ≠ red r j) := by
  have lo : 2 ≤ mainColor P i₀ r room hm j e := base_lo _ _ _ _ _ _
  constructor
  · intro atA
    by_cases first : j.val = 0
    · have early : ¬2 ≤ j.val := by omega
      simpa [oldEdge, early, blue, Spokes.color, first] using (show mainColor P i₀ r room hm j e ≠ 1 by omega)
    by_cases second : j.val = 1
    · have n := no_broken P i₀ a b r room hm deleted survives (.inl atA) j
      simpa [oldEdge,broken,second] using n
    · have high := blue_high r first
      have late : 2 ≤ j.val := by omega
      simp only [oldEdge,late,atA,true_and]
      split <;> omega
  · intro atB
    by_cases second : j.val = 1
    · have early : ¬2 ≤ j.val := by omega
      simpa [oldEdge, early, red, Spokes.color, second] using (show mainColor P i₀ r room hm j e ≠ 0 by omega)
    · have high := red_high r second
      have n := no_broken P i₀ a b r room hm deleted survives (.inr atB) j
      simp only [broken,ite_eq_right second] at n
      unfold oldEdge
      split <;> omega

def portIndex (j : Fin m) (x : X) : ℕ := 2*j.val + if x = a then 0 else 1

def port (j : Fin m) (x : X) : ℕ := Spokes.color r (portIndex a j x)

omit [Fintype X] in
private theorem port_a (j : Fin m) : port a r j a = blue r j := by simp [port,portIndex,blue]

omit [Fintype X] in
private theorem port_b (hne : a ≠ b) (j : Fin m) : port a r j b = red r j := by
  simp [port,portIndex,red,hne.symm]

omit [Fintype X] in
theorem port_distinct (hne : a ≠ b) {j k : Fin m} {x y : X}
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (eq : port a r j x = port a r k y) :
    (j,x) = (k,y) := by
  have h := Spokes.injective r eq
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> (
    subst x; subst y
    simp only [portIndex, ite_true, ite_eq_right hne.symm] at h
    first | omega | (have e : j = k := Fin.ext (by omega); simp [e]))

omit [Fintype X] in
theorem port_checks (hne : a ≠ b) (ca : C a = 0) (cb : C b = 1) (j : Fin m) (x : X)
    (hx : x = a ∨ x = b) : 2 ≠ port a r j x ∧ pinned a C r j x ≠ port a r j x := by
  have diff : red r j ≠ blue r j := fun eq => by
    have := Spokes.injective r eq
    omega
  rcases hx with hx | hx
  · subst x
    rw [port_a]
    by_cases h₀ : j.val = 0
    · simp [blue,Spokes.color,pinned,h₀,ca]
    · have high := blue_high r h₀
      simp only [pinned,and_true,ca,Fin.val_zero]
      split <;> omega
  · subst x
    rw [port_b a b r hne]
    by_cases h₁ : j.val = 1
    · simp [red,Spokes.color,pinned,h₁,cb]
    · have high := red_high r h₁
      simp only [pinned, hne.symm, and_false, ite_false, cb]
      change 2 ≠ red r j ∧ 1 ≠ red r j
      omega

noncomputable def edgeName : ∀ u v, (lobe H m a b).Adj u v → ℕ
  | none, none, h => h.elim
  | none, some (j,x), _ | some (j,x), none, _ => port a r j x
  | some (j,x), some (_,y), h =>
      oldEdge P i₀ a r room hm j ⟨s(x,y),H.mem_edgeSet.mpr h.1.2⟩

def vertexName : Option (Fin m × X) → ℕ
  | none => 2
  | some (j,x) => pinned a C r j x

omit [Fintype X] in
theorem name_bounded (room : 2*m ≤ d) (hm : 2 ≤ m) (j : Fin m) (x : X) : port a r j x < d+2 := by
  refine Spokes.bound ?_ (by omega)
  have hj := j.isLt
  unfold portIndex
  split <;> omega

theorem old_spoke (deleted : s(a,b) ∈ P.factor i₀) (hne : a ≠ b) (j : Fin m) {x y : X}
    (h : (lobe H m a b).Adj (some (j,x)) (some (j,y))) (hx : x = a ∨ x = b) :
    oldEdge P i₀ a r room hm j ⟨s(x,y),H.mem_edgeSet.mpr h.1.2⟩ ≠ port a r j x := by
  have survive : s(x,y) ≠ s(a,b) := fun eq => h.2 ((cut_iff j x y).mpr eq)
  have both := ordinary_vs_spoke P i₀ a b r room hm deleted j
    ⟨s(x,y),H.mem_edgeSet.mpr h.1.2⟩ survive
  rcases hx with hx | hx
  · subst x
    rw [port_a]
    exact both.1 (Sym2.mem_mk_left _ _)
  · subst x
    rw [port_b a b r hne]
    exact both.2 (Sym2.mem_mk_left _ _)

/-- A bridge may reserve any high name. No incident spoke receives that name. -/
noncomputable def coloring (deleted : s(a,b) ∈ P.factor i₀) (ca : C a = 0) (cb : C b = 1) :
    LocalColors (lobe H m a b) (d+2) := by
  have hne : a ≠ b := (H.mem_edgeSet.mp (mem_games.mp ((P.matching i₀).1 deleted))).ne
  refine {
    vertex := vertexName a C r
    edge := edgeName P i₀ a b r room hm
    symmetric := ?_
    boundedV := ?_
    boundedE := ?_
    adjacent := ?_
    incident := ?_
    star := ?_ }
  · intro u v h
    rcases u with _ | ⟨j,x⟩ <;> rcases v with _ | ⟨k,y⟩
    · exact h.elim
    · rfl
    · rfl
    · obtain rfl : j = k := h.1.1
      apply congrArg (oldEdge P i₀ a r room hm j)
      exact Subtype.ext (Sym2.eq_swap)
  · rintro (_ | ⟨j,x⟩)
    · change 2 < d+2
      omega
    · change pinned a C r j x < d+2
      unfold pinned
      split
      · refine Spokes.bound ?_ (by omega)
        have := j.isLt
        omega
      · have := (C x).isLt
        omega
  · rintro (_ | ⟨j,x⟩) (_ | ⟨k,y⟩) h
    · exact h.elim
    · exact name_bounded a r room hm k y
    · exact name_bounded a r room hm j x
    · change oldEdge P i₀ a r room hm j _ < d+2
      unfold oldEdge
      split
      · omega
      · exact base_hi _ _ _ _ _ _
  · rintro (_ | ⟨j,x⟩) (_ | ⟨k,y⟩) h
    · exact h.elim
    · change 2 ≠ pinned a C r k y
      have := (C y).isLt
      unfold pinned
      split
      · rename_i e
        have := red_high r (j := k) (by omega)
        omega
      · omega
    · change pinned a C r j x ≠ 2
      have := (C x).isLt
      unfold pinned
      split
      · rename_i e
        have := red_high r (j := j) (by omega)
        omega
      · omega
    · obtain rfl : j = k := h.1.1
      exact pin_adj a C r j h.1.2
  · rintro (_ | ⟨j,x⟩) (_ | ⟨k,y⟩) h
    · exact h.elim
    · exact (port_checks a b C r hne ca cb k y ((row_port k y).mp h)).1
    · exact (port_checks a b C r hne ca cb j x ((row_port j x).mp h.symm)).2
    · obtain rfl : j = k := h.1.1
      exact old_incident P i₀ a b C r room hm deleted ca j h.1.2
        (fun eq => h.2 ((cut_iff j x y).mpr eq))
  · rintro (_ | ⟨j,x⟩) (_ | ⟨k,y⟩) (_ | ⟨l,z⟩) h t eq
    · exact h.elim
    · exact h.elim
    · exact t.elim
    · exact congrArg some (port_distinct a b r hne ((row_port k y).mp h) ((row_port l z).mp t) eq)
    · rfl
    · obtain rfl : j = l := t.1.1
      exact False.elim (old_spoke P i₀ a b r room hm deleted hne j t ((row_port j x).mp h.symm) eq.symm)
    · obtain rfl : j = k := h.1.1
      exact False.elim (old_spoke P i₀ a b r room hm deleted hne j h ((row_port j x).mp t.symm) eq)
    · obtain rfl : j = k := h.1.1
      obtain rfl : j = l := t.1.1
      by_contra diff
      let e : H.edgeSet := ⟨s(x,y),H.mem_edgeSet.mpr h.1.2⟩
      let f : H.edgeSet := ⟨s(x,z),H.mem_edgeSet.mpr t.1.2⟩
      have ne : e ≠ f := by
        intro same
        have pair : s(x,y) = s(x,z) := congrArg Subtype.val same
        have yz : y = z := by rcases Sym2.eq_iff.mp pair with h | h <;> grind
        exact diff (congrArg (fun w => some (j,w)) yz)
      exact old_proper P i₀ a r room hm j ne ⟨x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ eq

theorem apex_free (deleted : s(a,b) ∈ P.factor i₀) (ca : C a = 0) (cb : C b = 1) (hr : 3 ≤ r)
    (v : Option (Fin m × X)) (h : (lobe H m a b).Adj none v) :
    (coloring P i₀ a b C r room hm deleted ca cb).edge none v h ≠ r := by
  rcases v with _ | ⟨j,x⟩
  · exact h.elim
  · exact Spokes.skips hr

def embed (hd : 3 ≤ d+2) := Fin.castLEEmb hd

theorem edits (deleted : s(a,b) ∈ P.factor i₀) (ca : C a = 0) (cb : C b = 1) :
    editCount (coloring P i₀ a b C r room hm deleted ca cb).total
      (embed (by omega) ∘ lobe_coloring C m a b) = m-2 := by
  classical
  let inc (i : Fin (m-2)) : Option (Fin m × X) := some (⟨i.val+2,by have := i.isLt; omega⟩,a)
  have inj : Function.Injective inc := by
    intro i j eq
    have pairs := Option.some.inj eq
    exact Fin.ext (Nat.add_right_cancel (congrArg (fun p : Fin m × X => p.1.val) pairs))
  unfold editCount
  have sets : (Finset.univ.filter fun v =>
      (coloring P i₀ a b C r room hm deleted ca cb).total.vColor v ≠
        (embed (by omega) ∘ lobe_coloring C m a b) v) = Finset.univ.image inc := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    rcases v with _ | ⟨j,x⟩
    · refine iff_of_false (fun h => h (Fin.ext rfl)) (by rintro ⟨i, hi⟩; cases hi)
    · change (⟨pinned a C r j x,_⟩ : Fin (d+2)) ≠ ⟨(C x).val,_⟩ ↔ _
      rw [Ne,Fin.ext_iff]
      change (pinned a C r j x ≠ (C x).val) ↔ _
      by_cases h : 2 ≤ j.val ∧ x = a
      · obtain ⟨late, hx⟩ := h
        subst x
        have high := red_high r (j := j) (by omega)
        have := (C a).isLt
        refine ⟨fun _ => ⟨⟨j.val-2,by have := j.isLt; omega⟩,?_⟩,fun _ => ?_⟩
        · apply congrArg some
          exact Prod.ext (Fin.ext (show j.val-2+2 = j.val by omega)) rfl
        · rw [pinned, ite_eq_left ⟨late,rfl⟩]
          omega
      · refine iff_of_false (fun ne => ne (ite_eq_right h)) ?_
        rintro ⟨i,eq⟩
        have hp := Option.some.inj eq
        apply h
        exact ⟨by have ix : i.val+2 = j.val := congrArg (fun p : Fin m × X => p.1.val) hp; omega,
          (congrArg Prod.snd hp).symm⟩
  rw [sets,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

end LobeColor

open GirthLobes

@[simp] theorem subEdges_top {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    subEdges (⊤ : G.Subgraph) = Finset.univ := by
  classical
  ext e
  simp [subEdges,SimpleGraph.Subgraph.edgeSet_top]

theorem colored_factor_edge {X : Type*} [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d : ℕ}
    (connected : H.Connected) (C : H.Coloring (Fin 2)) (P : OneFactorization H d) (i : Fin d) :
    ∃ a b, s(a,b) ∈ P.factor i ∧ C a = 0 ∧ C b = 1 := by
  let x := Classical.choice connected.nonempty
  obtain ⟨e,he,hx⟩ := P.covers i x
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  have hxy := C.valid (H.mem_edgeSet.mp (mem_games.mp ((P.matching i).1 he)))
  have names : ∀ l r : Fin 2, l ≠ r → (l = 0 ∧ r = 1) ∨ (l = 1 ∧ r = 0) := by decide
  rcases names _ _ hxy with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact ⟨x,y,he,hl,hr⟩
  · exact ⟨y,x,by simpa only [Sym2.eq_swap (a := y) (b := x)] using he,hr,hl⟩

theorem lobe_lower {X : Type*} [Fintype X] [DecidableEq X] {H : SimpleGraph X} {d m N : ℕ}
    {a b : X} (C : H.Coloring (Fin 2)) (facts : LobeProperties (lobe H m a b) none d m N)
    (hd : 3 ≤ d+2) (Φ : TotalColoring (lobe H m a b) (d+2)) :
    m-2 ≤ editCount Φ (LobeColor.embed hd ∘ lobe_coloring C m a b) := by
  classical
  let L := lobe H m a b
  let f := LobeColor.embed hd ∘ lobe_coloring C m a b
  let M (c : Fin (d+2)) := DenseFamily.weight 1 N 1 c.val
  have cap (c : Fin (d+2)) : CapacityBound (⊤ : L.Subgraph) f c (M c) := by
    intro T _ avail dis
    by_cases small : c.val < 2
    · have atApex (e : L.edgeSet) (he : e ∈ T) : none ∈ e.val := by
        by_contra hn
        obtain ⟨⟨x,hx,eqx⟩,⟨y,hy,eqy⟩⟩ := lobe_shores C e hn
        by_cases zero : c.val = 0
        · exact avail e he x hx (Fin.ext (eqx.trans zero.symm))
        · exact avail e he y hy (Fin.ext (eqy.trans (by omega)))
      have atMost : T.card ≤ 1 := Finset.card_le_one.mpr (by
        intro e he j hj
        by_contra ne
        exact dis _ he _ hj ne ⟨none,atApex _ he,atApex _ hj⟩)
      change T.card ≤ if c.val < 1 then 1 else if c.val < 2 * 1 then 1 else N
      split_ifs <;> omega
    · have h := DenseFamily.matching_size T dis
      rw [facts.order] at h
      change T.card ≤ if c.val < 1 then 1 else if c.val < 2 * 1 then 1 else N
      split_ifs <;> omega
  have count := capacity_bound (⊤ : L.Subgraph) f M Φ cap
  have sum : (∑ c, M c) = d*N+2 := by
    simpa [M,Nat.add_assoc] using DenseFamily.sum_weight d 1 N 1
  rw [subEdges_top,Finset.card_univ,facts.edges,sum] at count
  change d * N + m ≤ d * N + 2 + editCount Φ (LobeColor.embed hd ∘ lobe_coloring C m a b) at count
  omega

theorem theorem3a : Theorem3a_EvenPinsStmt := by
  classical
  intro d g even hd hg
  obtain ⟨n,H,conn,reg,⟨C⟩,girth,⟨P⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨a,b,he,ca,cb⟩ := colored_factor_edge conn C P i
  let m := d/2
  have half : 2*m = d := by obtain ⟨k,e⟩ := even; dsimp [m]; omega
  have hm : 2 ≤ m := by omega
  let L := lobe H m a b
  have facts := lobe_properties reg conn ⟨C⟩ P i he (m := m) (by omega) half.le
  have regL : IsRegular L d := by
    intro v
    cases v with
    | none => exact facts.apex_degree.trans half
    | some x => exact facts.old_degree _ (by simp)
  have adj := H.mem_edgeSet.mp (mem_games.mp ((P.matching i).1 he))
  let A := LobeColor.coloring P i a b C 3 half.le hm he ca cb
  refine ⟨Option (Fin m × Fin n),inferInstance,inferInstance,L,⟨_,facts.order⟩,
    facts.connected,regL,facts.chromatic,facts.classTwo,lobe_girth adj girth,
    lobe_coloring C m a b,LobeColor.embed (by omega),⟨A.total,?_⟩,?_⟩
  · exact LobeColor.edits P i a b C 3 half.le hm he ca cb
  · exact lobe_lower C facts (by omega)

namespace CenterPath

abbrev Vert (V : Type*) (d h : ℕ) := Fin h ⊕ (Leaves d h × V)

variable {V : Type*} {d h : ℕ} (L : SimpleGraph V) (z : V)

def copy (B : Leaves d h) : L →g treeOfLobes L z d h :=
  ⟨fun x => .inr (B,x),fun h => ⟨rfl,h⟩⟩

theorem copy_inj (B : Leaves d h) : Function.Injective (copy L z B) := by
  intro x y e
  exact congrArg Prod.snd (Sum.inr.inj e)

theorem connected (conn : L.Connected) (hh : 0 < h) : (treeOfLobes L z d h).Connected := by
  let p : SimpleGraph.pathGraph h →g treeOfLobes L z d h := ⟨Sum.inl,fun hf => hf⟩
  let a : Fin h := ⟨0,hh⟩
  refine DenseFamily.connected_of_reach (G := treeOfLobes L z d h) (.inl a) ?_
  rintro (i | ⟨B,x⟩)
  · exact (SimpleGraph.preconnected_pathGraph h a i).map p
  · have e : (treeOfLobes L z d h).Adj (.inl B.1) (.inr (B,z)) := ⟨rfl,rfl⟩
    exact ((SimpleGraph.preconnected_pathGraph h a B.1).map p).trans
      (e.reachable.trans ((conn z x).map (copy L z B)))

theorem degree_path (i : Fin h) : (SimpleGraph.pathGraph h).degree i = pathDegree h i.val := by
  classical
  let prev := Finset.univ.filter (fun j : Fin h => j.val+1 = i.val)
  let nexts := Finset.univ.filter (fun j : Fin h => i.val+1 = j.val)
  have mem_prev (j : Fin h) : j ∈ prev ↔ j.val+1 = i.val := by simp [prev]
  have mem_next (j : Fin h) : j ∈ nexts ↔ i.val+1 = j.val := by simp [nexts]
  have union : (SimpleGraph.pathGraph h).neighborFinset i = prev ∪ nexts := by
    apply Finset.ext
    intro j
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_union, mem_prev, mem_next]
    exact or_comm
  have dis : Disjoint prev nexts := by
    apply Finset.disjoint_left.mpr
    intro j a b
    have l := (mem_prev j).mp a
    have r := (mem_next j).mp b
    omega
  have left : prev.card = if 0 < i.val then 1 else 0 := by
    split
    · rename_i hi
      let j : Fin h := ⟨i.val-1,by have := i.isLt; omega⟩
      have e : prev = {j} := by
        apply Finset.ext
        intro t
        rw [mem_prev, Finset.mem_singleton, Fin.ext_iff]
        change t.val+1 = i.val ↔ t.val = i.val-1
        omega
      simp [e]
    · have e : prev = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have eq := (mem_prev t).mp ht
        omega
      simp [e]
  have right : nexts.card = if i.val+1 < h then 1 else 0 := by
    split
    · rename_i hi
      let j : Fin h := ⟨i.val+1,hi⟩
      have e : nexts = {j} := by
        apply Finset.ext
        intro t
        rw [mem_next, Finset.mem_singleton, Fin.ext_iff]
        exact eq_comm
      simp [e]
    · have e : nexts = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have eq := (mem_next t).mp ht
        have lt := t.isLt
        omega
      simp [e]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,union,Finset.card_union_of_disjoint dis,left,right]
  rfl

theorem regular [Fintype V] [DecidableEq V] (hd : 2 ≤ d) (atZ : L.degree z+1 = d)
    (elsewhere : ∀ x ≠ z, L.degree x = d) : IsRegular (treeOfLobes L z d h) d := by
  classical
  let G := treeOfLobes L z d h
  rintro (i | ⟨B,x⟩)
  · let c (j : Fin h) : Vert V d h := .inl j
    let b (l : Fin (d-pathDegree h i.val)) : Vert V d h := .inr (⟨i,l⟩,z)
    let A := ((SimpleGraph.pathGraph h).neighborFinset i).image c
    let B := Finset.univ.image b
    have union : G.neighborFinset (.inl i) = A ∪ B := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      rcases v with j | ⟨⟨j,l⟩,x⟩
      · simp [A,B,c,b,G,treeOfLobes]
      · by_cases e : i = j
        · subst j
          simp [A,B,c,b,G,treeOfLobes,eq_comm]
        · simp [A,B,c,b,G,treeOfLobes,e]
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      rintro v ha hb
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_,_,bad⟩ := Finset.mem_image.mp hb
      cases bad
    have ci : Function.Injective c := fun _ _ e => Sum.inl.inj e
    have bi : Function.Injective b := by
      intro l l' e
      exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst (Sum.inr.inj e))).2
    rw [← G.card_neighborFinset_eq_degree,union,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ ci,Finset.card_image_of_injective _ bi,
      Finset.card_univ,Fintype.card_fin,SimpleGraph.card_neighborFinset_eq_degree,degree_path]
    have : pathDegree h i.val ≤ 2 := by unfold pathDegree; split_ifs <;> omega
    omega
  · let b (y : V) : Vert V d h := .inr (B,y)
    let A := (L.neighborFinset x).image b
    have bi : Function.Injective b := copy_inj L z B
    have size : A.card = L.degree x :=
      (Finset.card_image_of_injective _ bi).trans (L.card_neighborFinset_eq_degree _)
    have fresh : (Sum.inl B.1 : Vert V d h) ∉ A := by simp [A,b]
    have eq : G.neighborFinset (.inr (B,x)) = if x=z then insert (.inl B.1) A else A := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      by_cases e : x = z
      · subst x
        rcases v with j | ⟨C,y⟩ <;> simp [G,treeOfLobes,A,b,eq_comm,and_comm]
      · rcases v with j | ⟨C,y⟩ <;> simp [G,treeOfLobes,A,b,e,Ne.symm e,eq_comm,and_comm]
    rw [← G.card_neighborFinset_eq_degree,eq]
    by_cases e : x = z
    · subst x
      simpa [size,Finset.card_insert_of_notMem fresh] using atZ
    · simpa [e,size] using elsewhere x e

private theorem bridge_by_cut {W : Type*} {G : SimpleGraph W} (x y : W) (A : W → Prop)
    (hx : A x) (hy : ¬A y)
    (only : ∀ u v, G.Adj u v → A u → ¬A v → s(u,v) = s(x,y)) : G.IsBridge s(x,y) := by
  rintro ⟨w⟩
  have keep {u v : W} (k : (G.deleteEdges {s(x,y)}).Adj u v) : A u → A v := by
    intro hu
    by_contra hv
    have e := SimpleGraph.deleteEdges_adj.mp k
    exact e.2 (only u v e.1 hu hv)
  have walk {u v : W} (p : (G.deleteEdges {s(x,y)}).Walk u v) (hu : A u) : A v := by
    induction p with
    | nil => exact hu
    | cons k _ ih => exact ih (keep k hu)
  exact hy (walk w hx)

def level : Vert V d h → ℕ
  | .inl i => i.val
  | .inr (B,_) => B.1.val

private theorem path_bridge {i j : Fin h} (suc : i.val+1 = j.val) :
    (treeOfLobes L z d h).IsBridge s(.inl i,.inl j) := by
  apply bridge_by_cut _ _ (fun v => level v ≤ i.val) (by exact le_rfl) (by change ¬j.val ≤ i.val; omega)
  rintro (a | ⟨B,x⟩) (b | ⟨C,y⟩) adj hu hv
  · have step := SimpleGraph.pathGraph_adj.mp adj
    change a.val ≤ i.val at hu
    change ¬b.val ≤ i.val at hv
    have ea : a = i := Fin.ext (by omega)
    have eb : b = j := Fin.ext (by omega)
    simp [ea,eb]
  · dsimp only [level] at hu hv
    have := congrArg Fin.val adj.1
    omega
  · dsimp only [level] at hu hv
    have := congrArg Fin.val adj.1
    omega
  · dsimp only [level] at hu hv
    have := congrArg (fun p : Leaves d h => p.1.val) adj.1
    omega

def within (B : Leaves d h) : Vert V d h → Prop
  | .inl _ => False
  | .inr (C,_) => C = B

private theorem leaf_bridge (B : Leaves d h) :
    (treeOfLobes L z d h).IsBridge s(.inr (B,z),.inl B.1) := by
  apply bridge_by_cut (G := treeOfLobes L z d h) (.inr (B,z)) (.inl B.1) (within B) rfl id
  rintro (i | ⟨C,x⟩) (j | ⟨D,y⟩) adj hu hv
  · exact False.elim hu
  · exact False.elim hu
  · change C = B at hu
    obtain rfl := hu
    obtain ⟨rfl,rfl⟩ := adj
    rfl
  · exact False.elim (hv (adj.1.symm.trans hu))

def core : SimpleGraph (Vert V d h) where
  Adj u v := match u,v with
    | .inr (B,x),.inr (C,y) => B=C ∧ L.Adj x y
    | _,_ => False
  symm.symm u v a := by
    rcases u with i | ⟨B,x⟩ <;> rcases v with j | ⟨C,y⟩
    · exact a
    · exact a
    · exact a
    · exact ⟨a.1.symm,a.2.symm⟩
  loopless.irrefl u a := by rcases u with i | ⟨B,x⟩; exact a; exact L.loopless.irrefl x a.2

theorem girth {g : ℕ} (hl : GirthGe L g) : GirthGe (treeOfLobes L z d h) g := by
  intro v w cycle
  let G := treeOfLobes L z d h
  let R := core (d := d) (h := h) L
  have good (e : Sym2 (Vert V d h)) (hw : e ∈ w.edges) : e ∈ R.edgeSet := by
    have he := w.edges_subset_edgeSet hw
    induction e using Sym2.ind with
    | _ u v =>
      change G.Adj u v at he
      rcases u with i | ⟨B,x⟩ <;> rcases v with j | ⟨C,y⟩
      · rcases SimpleGraph.pathGraph_adj.mp he with k | k
        · exact False.elim ((path_bridge L z k).notMem_edges_of_isCycle cycle hw)
        · exact False.elim ((path_bridge L z k).notMem_edges_of_isCycle cycle (Sym2.eq_swap ▸ hw))
      · obtain ⟨hi,hy⟩ := he
        subst i; subst y
        exact False.elim ((leaf_bridge L z C).notMem_edges_of_isCycle cycle (Sym2.eq_swap ▸ hw))
      · obtain ⟨hj,hx⟩ := he
        subst j; subst x
        exact False.elim ((leaf_bridge L z B).notMem_edges_of_isCycle cycle hw)
      · exact he
  let t := w.transfer R good
  have cyc : t.IsCycle := cycle.transfer _
  let proj : R →g L := ⟨fun v => v.elim (fun _ => z) Prod.snd,by
    rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) adj <;> first | exact adj.elim | exact adj.2⟩
  have liftAux {u v : Vert V d h} (p : R.Walk u v) (B : Leaves d h)
      (hu : u = .inr (B,proj u)) :
      (p.map proj).support.map (fun x => (Sum.inr (B,x) : Vert V d h)) = p.support ∧
      (p.map proj).edges.map (Sym2.map (fun x => (Sum.inr (B,x) : Vert V d h))) = p.edges := by
    induction p with
    | nil => simp [← hu]
    | @cons u v e adj tail ih =>
      have hv : v = .inr (B,proj v) := by
        rcases u with i | ⟨C,x⟩
        · cases hu
        · rcases v with j | ⟨D,y⟩
          · exact adj.elim
          · have cb := congrArg Prod.fst (Sum.inr.inj hu)
            exact congrArg (fun i => Sum.inr (i,y)) (adj.1.symm.trans cb)
      obtain ⟨l,r⟩ := ih hv
      constructor
      · simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.map_cons, l]
        exact congrArg (· :: _) hu.symm
      · simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.map_cons, r]
        change s(Sum.inr (B, proj u), Sum.inr (B, proj v)) :: tail.edges = s(u, v) :: tail.edges
        rw [← hu, ← hv]
  rcases v with i | ⟨B,x⟩
  · cases eq : t with
    | nil => have k := cyc.three_le_length; rw [eq] at k; simp at k
    | cons adj _ => cases adj
  · obtain ⟨l,r⟩ := liftAux t B rfl
    have tr := cyc.isTrail.edges_nodup
    have tl := cyc.support_nodup
    rw [← r] at tr
    rw [← l,← List.map_tail] at tl
    have len : (t.map proj).length = w.length := by simp [t]
    have c : (t.map proj).IsCycle := (SimpleGraph.Walk.isCycle_def _).mpr
      ⟨⟨tr.of_map _⟩,fun eq => by have := cycle.three_le_length; rw [eq] at len; simp at len; omega,tl.of_map _⟩
    simpa [len] using hl _ _ c

def pathName (i j : Fin h) := 2 + min i.val j.val % 2

def bridgeName (B : Leaves d h) :=
  (if pathDegree h B.1.val = 2 then 4 else 3) + B.2.val

theorem bridge_high (B : Leaves d h) : 3 ≤ bridgeName B := by unfold bridgeName; split <;> omega

theorem bridge_bound (hh : 2 ≤ h) (B : Leaves d h) : bridgeName B < d+2 := by
  have b := B.2.isLt
  have i := B.1.isLt
  unfold bridgeName pathDegree at *
  split_ifs at * <;> omega

theorem path_bridge_ne (even : Even h) {i j : Fin h} (adj : (SimpleGraph.pathGraph h).Adj i j)
    (B : Leaves d h) (same : i = B.1) : pathName i j ≠ bridgeName B := by
  obtain ⟨k,hk⟩ := even
  have step := SimpleGraph.pathGraph_adj.mp adj
  have hi := i.isLt
  have hj := j.isLt
  have e := congrArg Fin.val same
  unfold pathName bridgeName pathDegree
  rw [Nat.min_def]
  split_ifs <;> omega

def prescribed (f : L.Coloring (Fin 3)) (fz : f z = 2) :
    (treeOfLobes L z d h).Coloring (Fin 3) := SimpleGraph.Coloring.mk
  (fun v => v.elim (fun i => ⟨i.val%2,by omega⟩) (fun p => f p.2)) (by
    rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) h eq
    · have step := SimpleGraph.pathGraph_adj.mp h
      have := congrArg Fin.val eq
      change i.val % 2 = j.val % 2 at this
      omega
    · obtain ⟨_,hy⟩ := h
      have t := congrArg Fin.val eq
      change i.val%2 = (f y).val at t
      rw [hy, fz] at t
      omega
    · obtain ⟨_,hx⟩ := h
      have t := congrArg Fin.val eq
      change (f x).val = j.val%2 at t
      rw [hx, fz] at t
      omega
    · exact f.valid h.2 eq)

variable (A : Leaves d h → LocalColors L (d+2))

def assemblyEdge : ∀ u v, (treeOfLobes L z d h).Adj u v → ℕ
  | .inl i,.inl j,_ => pathName i j
  | .inl _,.inr (B,_),_ | .inr (B,_),.inl _,_ => bridgeName B
  | .inr (B,x),.inr (_,y),hh => (A B).edge x y hh.2

def assemble (even : Even h) (hh : 2 ≤ h) (hd : 3 ≤ d)
    (apex : ∀ B, (A B).vertex z = 2)
    (spare : ∀ B x (h : L.Adj z x), (A B).edge z x h ≠ bridgeName B) :
    LocalColors (treeOfLobes L z d h) (d+2) := by
  refine {
    vertex := fun v => v.elim (fun i => i.val%2) (fun p => (A p.1).vertex p.2)
    edge := assemblyEdge L z A
    symmetric := ?_
    boundedV := ?_
    boundedE := ?_
    adjacent := ?_
    incident := ?_
    star := ?_ }
  · rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) adj
    · exact congrArg (fun n => 2+n%2) (min_comm _ _)
    · rfl
    · rfl
    · obtain rfl : B=C := adj.1
      exact (A B).symmetric x y adj.2
  · rintro (i | ⟨B,x⟩)
    · change i.val%2 < d+2
      omega
    · exact (A B).boundedV x
  · rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) adj
    · change 2 + min i.val j.val % 2 < d+2
      omega
    · exact bridge_bound hh C
    · exact bridge_bound hh B
    · exact (A B).boundedE _ _ adj.2
  · rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) adj
    · have step := SimpleGraph.pathGraph_adj.mp adj
      change i.val%2 ≠ j.val%2
      omega
    · obtain ⟨_,hy⟩ := adj
      change i.val%2 ≠ (A C).vertex y
      rw [hy, apex]
      omega
    · obtain ⟨_,hx⟩ := adj
      change (A B).vertex x ≠ j.val%2
      rw [hx, apex]
      omega
    · obtain rfl : B=C := adj.1
      exact (A B).adjacent x y adj.2
  · rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) adj
    · change i.val%2 ≠ 2+ min i.val j.val %2
      omega
    · have h := bridge_high C
      change i.val%2 ≠ bridgeName C
      omega
    · obtain ⟨_,hx⟩ := adj
      change (A B).vertex x ≠ bridgeName B
      rw [hx, apex]
      have := bridge_high B
      omega
    · exact (A B).incident x y adj.2
  · rintro (i | ⟨B,x⟩) (j | ⟨C,y⟩) (l | ⟨D,w⟩) a b eq
    · have u := SimpleGraph.pathGraph_adj.mp a
      have v := SimpleGraph.pathGraph_adj.mp b
      change pathName i j = pathName i l at eq
      simp only [pathName,Nat.min_def] at eq
      apply congrArg Sum.inl
      apply Fin.ext
      split_ifs at eq <;> omega
    · exact False.elim (path_bridge_ne even a D b.1 eq)
    · exact False.elim (path_bridge_ne even b C a.1 eq.symm)
    · obtain ⟨cj,c⟩ := C
      obtain ⟨dj,e⟩ := D
      have h1 : i = cj := a.1
      have h2 : y = z := a.2
      have h3 : i = dj := b.1
      have h4 : w = z := b.2
      subst h1; subst h2; subst h3; subst h4
      have heq : bridgeName ⟨i, c⟩ = bridgeName ⟨i, e⟩ := eq
      have same : c = e := Fin.ext (Nat.add_left_cancel heq)
      subst same
      rfl
    · exact congrArg Sum.inl (a.1.trans b.1.symm)
    · obtain ⟨_,rfl⟩ := a
      obtain rfl : B=D := b.1
      exact False.elim (spare B w b.2 eq.symm)
    · obtain ⟨_,rfl⟩ := b
      obtain rfl : B=C := a.1
      exact False.elim (spare B y a.2 eq)
    · obtain rfl : B=C := a.1
      obtain rfl : B=D := b.1
      exact congrArg (fun y => Sum.inr (B,y)) ((A B).star _ _ _ a.2 b.2 eq)

end CenterPath

def restrictTotal {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (inj : Function.Injective f) {q : ℕ} (Φ : TotalColoring H q) : TotalColoring G q where
  vColor := Φ.vColor ∘ f
  eColor := Φ.eColor ∘ f.mapEdgeSet
  vertices h := Φ.vertices (f.map_rel h)
  incidence e x hx := Φ.incidence _ _ (Sym2.mem_map.mpr ⟨x,hx,rfl⟩)
  edges e k ne hk := by
    obtain ⟨v,hv,hw⟩ := hk
    exact Φ.edges _ _ (fun eq => ne (SimpleGraph.Hom.mapEdgeSet.injective f inj eq))
      ⟨f v,Sym2.mem_map.mpr ⟨v,hv,rfl⟩,Sym2.mem_map.mpr ⟨v,hw,rfl⟩⟩

theorem sum_tree_edits {V : Type*} [Fintype V] {d h q : ℕ} (L : SimpleGraph V) (z : V)
    (Φ : TotalColoring (treeOfLobes L z d h) q) (f : CenterPath.Vert V d h → Fin q) :
    editCount Φ f =
      (∑ i : Fin h, if Φ.vColor (.inl i) ≠ f (.inl i) then 1 else 0) +
      ∑ B : Leaves d h, editCount (restrictTotal (CenterPath.copy L z B)
        (CenterPath.copy_inj L z B) Φ) (f ∘ CenterPath.copy L z B) := by
  classical
  unfold editCount
  simp only [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem theorem3b : Theorem3b_OddPinsStmt := by
  classical
  intro m d g h parity hd hg even hh
  obtain ⟨n,H,conn,reg,⟨C⟩,girth,⟨P⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨a,b,he,ca,cb⟩ := colored_factor_edge conn C P i
  let V := Option (Fin m × Fin n)
  let L := lobe H m a b
  let G := treeOfLobes L none d h
  have room : 2*m ≤ d := by omega
  have hm : 2 ≤ m := by omega
  have facts := lobe_properties reg conn ⟨C⟩ P i he (m := m) (by omega) room
  have cn := CenterPath.connected (d := d) L none facts.connected (by omega : 0<h)
  have : Nonempty (CenterPath.Vert V d h) := cn.nonempty
  have rg : IsRegular G d := CenterPath.regular L none (by omega) (by rw [facts.apex_degree]; omega) facts.old_degree
  have mx : maxDegree G = d := SimpleGraph.IsRegularOfDegree.maxDegree_eq G rg
  have adj := H.mem_edgeSet.mp (mem_games.mp ((P.matching i).1 he))
  let f := lobe_coloring C m a b
  let F := CenterPath.prescribed (d := d) (h := h) L none f rfl
  let ι : Fin 3 ↪ Fin (d+2) := LobeColor.embed (by omega)
  have num := number_lobes (by omega : 2 ≤ d) hh
  let B₀ : Leaves d h := ⟨⟨0,by omega⟩,⟨0,by simp [pathDegree,show 1 < h by omega]; omega⟩⟩
  let j := CenterPath.copy L none B₀
  have chrom : ChromaticNumberEq G 3 :=
    ⟨⟨F⟩, fun r hr ⟨f'⟩ => facts.chromatic.2 r hr ⟨f'.comp j⟩⟩
  have upper := Vizing.edgeColoring G
  have attainable : HasEdgeColoring G (chromaticIndex G) :=
    Nat.sInf_mem (s := {q | HasEdgeColoring G q}) ⟨_,upper⟩
  have subcol : HasEdgeColoring L (chromaticIndex G) := by
    obtain ⟨c,hc⟩ := attainable
    refine ⟨c ∘ j.mapEdgeSet,?_⟩
    intro e t ne meet
    obtain ⟨v,hv,hw⟩ := meet
    exact hc _ _ (fun eq => ne (SimpleGraph.Hom.mapEdgeSet.injective j (CenterPath.copy_inj _ _ _) eq))
      ⟨j v,Sym2.mem_map.mpr ⟨v,hv,rfl⟩,Sym2.mem_map.mpr ⟨v,hw,rfl⟩⟩
  have lower := Nat.sInf_le (s := {q | HasEdgeColoring L q}) subcol
  have busy : d ≤ maxDegree L := by
    let x : V := some (⟨0,by omega⟩,a)
    exact (facts.old_degree x (by simp [x])).symm ▸ L.degree_le_maxDegree x
  have cls : IsClassTwo G := by
    have up := Vizing.appendixA G
    have cl : chromaticIndex L = maxDegree L + 1 := facts.classTwo
    change chromaticIndex L ≤ chromaticIndex G at lower
    change chromaticIndex G = maxDegree G+1
    omega
  let A (B : Leaves d h) := LobeColor.coloring P i a b C (CenterPath.bridgeName B) room hm he ca cb
  let W := CenterPath.assemble L none A even hh (by omega) (fun _ => rfl)
    (fun B => LobeColor.apex_free P i a b C _ room hm he ca cb (CenterPath.bridge_high B))
  refine ⟨CenterPath.Vert V d h,inferInstance,inferInstance,G,cn,rg,chrom,cls,
    CenterPath.girth L none (lobe_girth adj girth),F,ι,⟨W.total,?_⟩,?_⟩
  · rw [sum_tree_edits L none]
    have center (j : Fin h) : W.total.vColor (.inl j) = ι (F (.inl j)) := rfl
    have each (B : Leaves d h) : editCount (restrictTotal (CenterPath.copy L none B)
        (CenterPath.copy_inj L none B) W.total) ((ι ∘ F) ∘ CenterPath.copy L none B) = m-2 := by
      change editCount (A B).total (ι ∘ f) = m-2
      exact LobeColor.edits P i a b C _ room hm he ca cb
    simp [Function.comp_apply,center,each,num,Nat.mul_comm]
  · intro Φ
    rw [sum_tree_edits L none]
    have each (B : Leaves d h) : m-2 ≤ editCount (restrictTotal (CenterPath.copy L none B)
        (CenterPath.copy_inj L none B) Φ) ((ι ∘ F) ∘ CenterPath.copy L none B) :=
      lobe_lower C facts (by omega) _
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun B _ => each B)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,num] at sum
    rw [Nat.mul_comm (m-2)]
    omega

end SchauzAbsence.EditDistance
