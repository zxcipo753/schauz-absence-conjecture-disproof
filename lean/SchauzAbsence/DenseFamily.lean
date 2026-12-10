module

public import SchauzAbsence.KernelOnline
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Order.Sym2
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.DenseFamily

open SchauzAbsence.SpecGate SchauzAbsence.KernelOnline
open scoped BigOperators

abbrev W (d : ℕ) := Fin (2*d + 1)

def left {d : ℕ} (i : Fin d) : W d := ⟨i.val, by omega⟩
def right {d : ℕ} (i : Fin d) : W d := ⟨d + i.val, by omega⟩
def apex (d : ℕ) : W d := ⟨2*d, by omega⟩

private theorem vertices {d : ℕ} (v : W d) :
    (∃ i, v = left i) ∨ (∃ i, v = right i) ∨ v = apex d := by
  by_cases hl : v.val < d
  · exact .inl ⟨⟨v.val, hl⟩, Fin.ext rfl⟩
  by_cases hr : v.val < 2*d
  · exact .inr (.inl ⟨⟨v.val - d, by omega⟩, Fin.ext (by dsimp [right]; omega)⟩)
  · exact .inr (.inr (Fin.ext (by have := v.isLt; dsimp [apex]; omega)))

@[simp] theorem left_inj {d : ℕ} {i j : Fin d} : left i = left j ↔ i = j := by
  simp [left, Fin.ext_iff]
@[simp] theorem right_inj {d : ℕ} {i j : Fin d} : right i = right j ↔ i = j := by
  simp [right, Fin.ext_iff]
@[simp] theorem left_ne_right {d : ℕ} (i j : Fin d) : left i ≠ right j := by
  intro h
  have eq : i.val = d + j.val := congrArg Fin.val h
  have hi := i.isLt
  omega
@[simp] theorem left_ne_apex {d : ℕ} (i : Fin d) : left i ≠ apex d := by
  intro h
  have eq : i.val = 2*d := congrArg Fin.val h
  have hi := i.isLt
  omega
@[simp] theorem right_ne_apex {d : ℕ} (i : Fin d) : right i ≠ apex d := by
  intro h
  have eq : d + i.val = 2*d := congrArg Fin.val h
  have hi := i.isLt
  omega

private theorem left_injective {d : ℕ} : Function.Injective (@left d) := fun _ _ => left_inj.mp
private theorem right_injective {d : ℕ} : Function.Injective (@right d) := fun _ _ => right_inj.mp

private theorem adj_coords {d : ℕ} (u v : W d) :
    (denseGraph d).Adj u v ↔ u.val ≠ v.val ∧
      ((denseCross d u.val v.val ∨ (u.val = 2*d ∧ densePort d v.val)) ∨
       (denseCross d v.val u.val ∨ (v.val = 2*d ∧ densePort d u.val))) := by
  rw [denseGraph, SimpleGraph.fromRel_adj]
  exact and_congr_left' (not_congr Fin.ext_iff)

private theorem cross {d : ℕ} (i j : Fin d) :
    (denseGraph d).Adj (left i) (right j) ↔ i ≠ j ∨ d/2 ≤ i.val := by
  rw [adj_coords, show (i ≠ j) ↔ i.val ≠ j.val from not_congr Fin.ext_iff]
  dsimp only [denseCross, densePort, left, right]
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem left_spoke {d : ℕ} (i : Fin d) :
    (denseGraph d).Adj (left i) (apex d) ↔ i.val < d/2 := by
  rw [adj_coords]
  dsimp only [denseCross, densePort, left, apex]
  have hi := i.isLt
  omega

private theorem right_spoke {d : ℕ} (i : Fin d) :
    (denseGraph d).Adj (right i) (apex d) ↔ i.val < d/2 := by
  rw [adj_coords]
  dsimp only [denseCross, densePort, right, apex]
  have hi := i.isLt
  omega

private theorem ll {d : ℕ} (i j : Fin d) : ¬(denseGraph d).Adj (left i) (left j) := by
  rw [adj_coords]
  dsimp only [denseCross, densePort, left]
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem rr {d : ℕ} (i j : Fin d) : ¬(denseGraph d).Adj (right i) (right j) := by
  rw [adj_coords]
  dsimp only [denseCross, densePort, right]
  have hi := i.isLt
  have hj := j.isLt
  omega

def ports (d : ℕ) : Finset (Fin d) := Finset.univ.filter fun i => i.val < d/2

private theorem card_ports (d : ℕ) : (ports d).card = d/2 := by
  let inc : Fin (d/2) → Fin d := fun i => ⟨i.val, by omega⟩
  have inj : Function.Injective inc := fun _ _ eq => Fin.ext (congrArg (fun i : Fin d => i.val) eq)
  have h : ports d = Finset.univ.image inc := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_image.mpr ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  rw [h, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

private theorem apex_neighbors (d : ℕ) :
    (denseGraph d).neighborFinset (apex d) = (ports d).image left ∪ (ports d).image right := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rcases vertices v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · simp [left_spoke, ports, eq_comm (a := right _) (b := left _)]
  · simp [right_spoke, ports]
  · simp

private theorem shore_degree {d : ℕ} (i : Fin d) :
    (denseGraph d).degree (left i) = d ∧ (denseGraph d).degree (right i) = d := by
  let L := Finset.univ.image (@left d)
  let R := Finset.univ.image (@right d)
  let N (T : Finset (W d)) (w : W d) :=
    if i.val < d/2 then insert (apex d) (T.erase w) else T
  have li (j : Fin d) : left j ∈ L := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have ri (j : Fin d) : right j ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have zl : apex d ∉ L := by simp [L]
  have zr : apex d ∉ R := by simp [R]
  have left_out (j : Fin d) : left j ∉ R := by
    intro h
    obtain ⟨k, _, eq⟩ := Finset.mem_image.mp h
    exact left_ne_right j k eq.symm
  have right_out (j : Fin d) : right j ∉ L := by
    intro h
    obtain ⟨k, _, eq⟩ := Finset.mem_image.mp h
    exact left_ne_right k j eq
  have at_apex (T : Finset (W d)) (w : W d) (hz : apex d ∉ T) :
      apex d ∈ N T w ↔ i.val < d/2 := by
    unfold N
    split
    · rename_i hp
      exact iff_of_true (Finset.mem_insert_self _ _) hp
    · rename_i hp
      exact iff_of_false hz hp
  have off_apex (T : Finset (W d)) (w v : W d) (hz : v ≠ apex d) :
      v ∈ N T w ↔ v ∈ T ∧ (v ≠ w ∨ d/2 ≤ i.val) := by
    unfold N
    split
    · rename_i hp
      rw [Finset.mem_insert, Finset.mem_erase]
      have hn := Nat.not_le_of_gt hp
      tauto
    · rename_i hp
      exact ⟨fun h => ⟨h, Or.inr (Nat.le_of_not_gt hp)⟩, And.left⟩
  have leftN : (denseGraph d).neighborFinset (left i) = N R (right i) := by
    apply Finset.ext
    intro v
    rw [SimpleGraph.mem_neighborFinset]
    rcases vertices v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
    · rw [off_apex _ _ _ (left_ne_apex j)]
      exact iff_of_false (ll i j) (fun h => left_out j h.1)
    · rw [cross, off_apex _ _ _ (right_ne_apex j), and_iff_right (ri j)]
      exact or_congr (not_congr (right_inj.trans eq_comm)).symm Iff.rfl
    · exact (left_spoke i).trans (at_apex R (right i) zr).symm
  have rightN : (denseGraph d).neighborFinset (right i) = N L (left i) := by
    apply Finset.ext
    intro v
    rw [SimpleGraph.mem_neighborFinset]
    rcases vertices v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
    · rw [SimpleGraph.adj_comm, cross, off_apex _ _ _ (left_ne_apex j), and_iff_right (li j)]
      by_cases h : j = i
      · subst j
        simp
      · exact iff_of_true (Or.inl h) (Or.inl (fun eq => h (left_inj.mp eq)))
    · rw [off_apex _ _ _ (right_ne_apex j)]
      exact iff_of_false (rr i j) (fun h => right_out j h.1)
    · exact (right_spoke i).trans (at_apex L (left i) zl).symm
  have lc : L.card = d := by simp [L, Finset.card_image_of_injective _ left_injective]
  have rc : R.card = d := by simp [R, Finset.card_image_of_injective _ right_injective]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    leftN, rightN]
  by_cases h : i.val < d/2
  · simp [N, h, zl, zr, Finset.card_erase_of_mem (li i), Finset.card_erase_of_mem (ri i), lc, rc]
    omega
  · simp [N, h, lc, rc]

theorem regular {d : ℕ} (hd : Even d) : IsRegular (denseGraph d) d := by
  intro v
  rcases vertices v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · exact (shore_degree i).1
  · exact (shore_degree i).2
  · have dis : Disjoint ((ports d).image left) ((ports d).image right) := by
      apply Finset.disjoint_left.mpr
      rintro v hv hv'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv'
      exact left_ne_right i j hj.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, apex_neighbors, Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ left_injective, Finset.card_image_of_injective _ right_injective,
      card_ports]
    obtain ⟨k, hk⟩ := hd
    omega

private theorem edge_count {d : ℕ} (hd : Even d) :
    Fintype.card (denseGraph d).edgeSet = d*d + d/2 := by
  have h := (denseGraph d).sum_degrees_eq_twice_card_edges
  simp_rw [regular hd] at h
  rw [SimpleGraph.edgeFinset_card] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  obtain ⟨k, hk⟩ := hd
  have half : 2*(d/2) = d := by omega
  nlinarith

/-- A matching uses two different vertices per game. -/
theorem matching_size {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : Finset G.edgeSet) (pairwise : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) :
    2*T.card ≤ Fintype.card V := by
  classical
  let ends (e : G.edgeSet) := e.val.toFinset
  have dis : (T : Set G.edgeSet).PairwiseDisjoint ends := by
    intro e he f hf nef
    apply Finset.disjoint_left.mpr
    intro v hve hvf
    exact pairwise e he f hf nef ⟨v, Sym2.mem_toFinset.mp hve, Sym2.mem_toFinset.mp hvf⟩
  have card (e : G.edgeSet) : (ends e).card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  calc
    2*T.card = ∑ e ∈ T, (ends e).card := by simp [card, Nat.mul_comm]
    _ = (T.biUnion ends).card := (Finset.card_biUnion dis).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- A color class is a matching, even when its edges are restricted to a subfamily. -/
theorem color_matching {V : Type*} {G : SimpleGraph V} {q : ℕ} {φ : G.edgeSet → Fin q}
    (proper : IsProperEdgeColoring G q φ) (T : Finset G.edgeSet) (c : Fin q) :
    ∀ e ∈ T.filter (fun e => φ e = c), ∀ f ∈ T.filter (fun f => φ f = c),
      e ≠ f → ¬Meet e.val f.val := by
  intro e he f hf ne meet
  exact proper e f ne meet ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

/-- On at most (2N+1) vertices, each of the (q) color classes contains at most (N) edges. -/
theorem edge_count_le_palette_mul {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : Finset G.edgeSet) {q N : ℕ} (φ : G.edgeSet → Fin q) (proper : IsProperEdgeColoring G q φ)
    (order : Fintype.card V ≤ 2*N+1) : S.card ≤ q*N := by
  let F (c : Fin q) := S.filter fun e => φ e = c
  have bound (c : Fin q) : (F c).card ≤ N := by
    have h : 2*(F c).card ≤ Fintype.card V := matching_size (F c) (color_matching proper S c)
    omega
  calc
    S.card = ∑ c, (F c).card := Finset.card_eq_sum_card_fiberwise
      (s := S) (f := φ) (t := Finset.univ) (fun e _ => Finset.mem_univ (φ e))
    _ ≤ ∑ _c : Fin q, N := Finset.sum_le_sum fun c _ => bound c
    _ = q*N := by simp

/-- Residues on the cross edges are differences in the cyclic group Fin d. -/
theorem ordinary_cross {d : ℕ} (e : (denseGraph d).edgeSet) (he : apex d ∉ e.val) :
    ∃ i j : Fin d, e.val = s(left i, right j) ∧ (i ≠ j ∨ d/2 ≤ i.val) := by
  rcases e with ⟨e, h⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (denseGraph d).Adj u v at h
    rcases vertices u with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
      rcases vertices v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
    · exact False.elim (ll _ _ h)
    · exact ⟨i, j, rfl, (cross i j).mp h⟩
    · exact False.elim (he (Sym2.mem_mk_right _ _))
    · exact ⟨j, i, Sym2.eq_swap, (cross j i).mp h.symm⟩
    · exact False.elim (rr _ _ h)
    · exact False.elim (he (Sym2.mem_mk_right _ _))
    all_goals exact False.elim (he (Sym2.mem_mk_left _ _))

noncomputable def denseOrder {d : ℕ} (hd : 0 < d) : ApexOrder (denseGraph d) d := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  let idx (v : W d) : Fin d := ⟨v.val % d, Nat.mod_lt _ hd⟩
  have il (i : Fin d) : idx (left i) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have ir (i : Fin d) : idx (right i) = i := by
    apply Fin.ext
    change (d + i.val) % d = i.val
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
  have sorted (i j : Fin d) : (s(left i, right j)).inf = left i ∧ (s(left i, right j)).sup = right j := by
    have h : left i ≤ right j := by change i.val ≤ d + j.val; omega
    exact ⟨(Sym2.inf_mk _ _).trans (inf_eq_left.mpr h), (Sym2.sup_mk _ _).trans (sup_eq_right.mpr h)⟩
  let res (e : (denseGraph d).edgeSet) := idx e.val.sup - idx e.val.inf
  have residue {e : (denseGraph d).edgeSet} {i j : Fin d} (h : e.val = s(left i, right j)) :
      res e = j - i := by
    change idx e.val.sup - idx e.val.inf = j - i
    rw [h, (sorted i j).2, (sorted i j).1, ir, il]
  refine {
    z := apex d
    left := fun e => e.val.inf
    right := fun e => e.val.sup
    res := res
    ends := ?_
    shores := ?_
    factor := ?_
    broken := ?_ }
  · intro e _
    exact (Sym2.sortEquiv.symm_apply_apply e.val).symm
  · intro e f he hf
    obtain ⟨i, j, eq, _⟩ := ordinary_cross e he
    obtain ⟨k, l, eq', _⟩ := ordinary_cross f hf
    rw [eq, eq', (sorted i j).1, (sorted k l).2]
    exact left_ne_right i l
  · intro e f he hf same eq
    obtain ⟨i, j, ee, _⟩ := ordinary_cross e he
    obtain ⟨k, l, ef, _⟩ := ordinary_cross f hf
    change e.val.inf = f.val.inf ∨ e.val.sup = f.val.sup at same
    rw [ee, ef, (sorted i j).1, (sorted k l).1, (sorted i j).2, (sorted k l).2,
      left_inj, right_inj] at same
    rw [residue ee, residue ef] at eq
    apply Subtype.ext
    rw [ee, ef]
    rcases same with rfl | rfl
    · have h : j = l := sub_left_inj.mp eq
      rw [h]
    · have h : i = k := sub_right_inj.mp eq
      rw [h]
  · intro e p he hz hp eq
    obtain ⟨i, j, ee, kept⟩ := ordinary_cross e he
    change e.val.inf ∈ p.val at hp
    rw [ee, (sorted i j).1] at hp
    rw [residue ee] at eq
    have diag : j = i := sub_eq_zero.mp (Fin.ext eq : j - i = 0)
    have pp : p.val = s(left i, apex d) := Sym2.eq_of_ne_mem (left_ne_apex i) hp hz
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have adj := p.property
    rw [pp] at adj
    have port := (left_spoke i).mp adj
    rcases kept with h | h
    · exact h diag.symm
    · omega

theorem online_upper {d : ℕ} (hd : Even d) (hpos : 0 < d) (t : ℕ) :
    OnlineCompletable (denseGraph d) (fun _ => t) (d + 2*t + 1) := by
  classical
  let G := denseGraph d
  let A := denseOrder hpos
  have count (S : Finset G.edgeSet) (mem : ∀ e : G.edgeSet, e ∈ S ↔ apex d ∈ e.val) :
      S.card = d := by
    have eq : S.image Subtype.val = G.incidenceFinset (apex d) := by
      ext e
      simp only [Finset.mem_image, SimpleGraph.mem_incidenceFinset]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f.property, (mem f).mp hf⟩
      · rintro ⟨hg, hv⟩
        exact ⟨⟨e,hg⟩, (mem ⟨e,hg⟩).mpr hv, rfl⟩
    rw [← Finset.card_image_of_injective S Subtype.val_injective, eq,
      SimpleGraph.card_incidenceFinset_eq_degree]
    exact regular hd _
  apply rounds_completable G A.orientation d t A.kernel_perfect
  intro e
  by_cases he : apex d ∈ e.val
  · have ht := A.degree_spoke (e := e) he
    refine ht.trans ((Nat.sub_le _ 1).trans (le_of_eq (count _ ?_)))
    intro f
    simp [A, denseOrder]
  · exact A.degree_ordinary he

def absentBlock (t j : ℕ) : Finset ℕ := Finset.Ico (j*t) (j*t + t)

@[simp] theorem card_absentBlock (t j : ℕ) : (absentBlock t j).card = t := by
  simp [absentBlock]

def blockAssignment {V : Type*} (kind : V → ℕ) (t : ℕ) (proper : Bool) : AbsenceAssignment V :=
  fun v => absentBlock t (if kind v = 2 ∧ proper = false then 0 else kind v)

def weight (t N s i : ℕ) : ℕ := if i < t then s else if i < 2*t then 1 else N

theorem sum_weight (d t N s : ℕ) :
    (∑ c : Fin (d + 2*t), weight t N s c.val) = d*N + t + t*s := by
  let w := weight t N s
  rw [Fin.sum_univ_eq_sum_range]
  change (∑ i ∈ Finset.range (d + 2*t), w i) = _
  rw [show d + 2*t = (t+t)+d by omega, Finset.sum_range_add w (t+t) d, Finset.sum_range_add w t t]
  have h₁ : (∑ i ∈ Finset.range t, w i) = t*s := by
    calc
      _ = ∑ _i ∈ Finset.range t, s := Finset.sum_congr rfl
        (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
      _ = _ := by simp
  have h₂ : (∑ i ∈ Finset.range t, w (t+i)) = t := by
    calc
      _ = ∑ _i ∈ Finset.range t, 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_range.mp hi
        simp [w, weight, show ¬ t+i < t by omega, show t+i < 2*t by omega]
      _ = _ := by simp
  have h₃ : (∑ i ∈ Finset.range d, w (t+t+i)) = d*N := by
    calc
      _ = ∑ _i ∈ Finset.range d, N := by
        apply Finset.sum_congr rfl
        intro i _
        simp [w, weight, show ¬ t+t+i < t by omega, show ¬ t+t+i < 2*t by omega]
      _ = _ := by simp
  omega

/-- Round capacities on an arbitrary odd lobe, inside any ambient graph.
The first two blocks force every eligible edge to meet the common apex. -/
theorem capacity_blocks {V : Type*} {G : SimpleGraph V} (S : Finset G.edgeSet)
    (kind : V → ℕ) (z : V) (hz : kind z = 2)
    (shores : ∀ e ∈ S, z ∉ e.val →
      (∃ x ∈ e.val, kind x = 0) ∧ (∃ y ∈ e.val, kind y = 1))
    (N d t : ℕ) (p : Bool)
    (capacity : ∀ T : Finset G.edgeSet, T ⊆ S →
      (∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) → T.card ≤ N)
    (schedule : HasAvoidingEdgeColoring G (blockAssignment kind t p) (d + 2*t)) :
    S.card ≤ d*N + t + t*(if p then 1 else 0) := by
  classical
  obtain ⟨φ, proper, avoids⟩ := schedule
  let s : ℕ := if p then 1 else 0
  let F (c : Fin (d+2*t)) := S.filter fun e => φ e = c
  have small (c : Fin (d+2*t)) (hc : c.val < 2*t) (e : G.edgeSet) (h : e ∈ F c) : z ∈ e.val := by
    by_contra hn
    obtain ⟨he, eq⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨x, hx, kx⟩, ⟨y, hy, ky⟩⟩ := shores e he hn
    by_cases first : c.val < t
    · apply avoids e x hx
      simpa [blockAssignment, absentBlock, eq, kx] using first
    · apply avoids e y hy
      simp [blockAssignment, absentBlock, eq, ky]
      omega
  have single (c : Fin (d+2*t)) (hc : c.val < 2*t) : (F c).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra ne
    exact color_matching proper S c e he f hf ne ⟨z, small c hc e he, small c hc f hf⟩
  have bound (c : Fin (d+2*t)) : (F c).card ≤ weight t N s c.val := by
    by_cases hi : c.val < t
    · rw [weight, ite_eq_left hi]
      cases p with
      | true => exact single c (by omega)
      | false =>
        have empty : F c = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          have eq := (Finset.mem_filter.mp he).2
          apply avoids e z (small c (by omega) e he)
          simpa [blockAssignment, absentBlock, eq, hz] using hi
        simp [s, empty]
    · by_cases hj : c.val < 2*t
      · simpa [weight, hi, hj] using single c hj
      · simpa [weight, hi, hj] using capacity (F c) (Finset.filter_subset _ _) (color_matching proper S c)
  calc
    S.card = ∑ c, (F c).card := Finset.card_eq_sum_card_fiberwise
      (s := S) (f := φ) (t := Finset.univ) (fun e _ => Finset.mem_univ (φ e))
    _ ≤ ∑ c, weight t N s c.val := Finset.sum_le_sum fun c _ => bound c
    _ = _ := sum_weight d t N s

def kind {d : ℕ} (v : W d) : ℕ := if v.val < d then 0 else if v.val < 2*d then 1 else 2

@[simp] theorem kind_left {d : ℕ} (i : Fin d) : kind (left i) = 0 := by simp [kind, left]
@[simp] theorem kind_right {d : ℕ} (i : Fin d) : kind (right i) = 1 := by
  simp [kind, right, show d + i.val < 2*d by omega]
@[simp] theorem kind_apex (d : ℕ) : kind (apex d) = 2 := by
  simp [kind, apex, show ¬2*d < d by omega]

private theorem kind_proper {d : ℕ} {u v : W d} (h : (denseGraph d).Adj u v) : kind u ≠ kind v := by
  rcases vertices u with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    rcases vertices v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;> simp_all [ll, rr]

private theorem block_proper {d : ℕ} (t : ℕ) :
    IsProperAbsence (denseGraph d) (blockAssignment kind t true) t := by
  refine ⟨fun v => by simp [blockAssignment], ?_⟩
  intro u v h
  have ne := kind_proper h
  apply Finset.disjoint_left.mpr
  intro j hu hv
  simp [blockAssignment, absentBlock] at hu hv
  rcases vertices u with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    rcases vertices v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl <;>
    simp_all <;> omega

theorem no_schedule {d t : ℕ} (hd : Even d) (p : Bool)
    (gap : t + t*(if p then 1 else 0) < d/2) :
    ¬HasAvoidingEdgeColoring (denseGraph d) (blockAssignment kind t p) (d + 2*t) := by
  classical
  intro h
  let G := denseGraph d
  have cap (T : Finset G.edgeSet) (_ : T ⊆ Finset.univ)
      (hm : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) : T.card ≤ d := by
    have le := matching_size T hm
    rw [Fintype.card_fin] at le
    omega
  have shore (e : G.edgeSet) (_ : e ∈ (Finset.univ : Finset G.edgeSet)) (he : apex d ∉ e.val) :
      (∃ x ∈ e.val, kind x = 0) ∧ (∃ y ∈ e.val, kind y = 1) := by
    obtain ⟨i,j,eq,_⟩ := ordinary_cross e he
    rw [eq]
    exact ⟨⟨left i, Sym2.mem_mk_left _ _, kind_left _⟩,
      ⟨right j, Sym2.mem_mk_right _ _, kind_right _⟩⟩
  have total := capacity_blocks Finset.univ kind (apex d) (kind_apex d) shore d d t p cap h
  rw [Finset.card_univ, edge_count hd] at total
  omega

/-- The eighteen games of the nine-vertex example exceed the six-round
capacity of the two announced absence classes. -/
theorem nine_no_six : ¬HasAvoidingEdgeColoring (denseGraph 4) (blockAssignment kind 1 false) 6 :=
  no_schedule (d := 4) (t := 1) (by decide) false (by decide)

private theorem class_two {d : ℕ} (hd : Even d) (pos : 0 < d) : IsClassTwo (denseGraph d) := by
  classical
  let G := denseGraph d
  have win := online_upper hd pos 0
  have sched := avoiding_of_online win (fun _ => ∅) (fun _ => by simp)
  obtain ⟨φ, hp, _⟩ := sched
  have exists_col : HasEdgeColoring G (d+1) := by simpa using (show HasEdgeColoring G (d+2*0+1) from ⟨φ,hp⟩)
  have up := Nat.sInf_le (s := {q | HasEdgeColoring G q}) exists_col
  let q := chromaticIndex G
  obtain ⟨ψ, ok⟩ : HasEdgeColoring G q := Nat.sInf_mem (s := {r | HasEdgeColoring G r}) ⟨_, exists_col⟩
  let S : Finset G.edgeSet := Finset.univ
  have num : S.card = d*d + d/2 := by simpa [S, G] using edge_count hd
  have cap : S.card ≤ q*d := edge_count_le_palette_mul S ψ ok (Fintype.card_fin _).le
  have low : d < q := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    obtain ⟨k, hk⟩ := hd
    omega
  have maximum : maxDegree G = d := SimpleGraph.IsRegularOfDegree.maxDegree_eq G (regular hd)
  change q = maxDegree G + 1
  change q ≤ d+1 at up
  omega

theorem indices {d t : ℕ} (hd : Even d) (large : 2*t < d) :
    chiAvoid t (denseGraph d) = d + 2*t + 1 ∧ chiOnline t (denseGraph d) = d + 2*t + 1 ∧
    (4*t < d → ProperAttainment (denseGraph d) t (d + 2*t + 1)) := by
  classical
  let G := denseGraph d
  let q := d+2*t
  have win := online_upper hd (by omega) t
  have up : chiOnline t G ≤ q+1 :=
    Nat.sInf_le (s := {r | OnlineCompletable G (fun _ => t) r}) win
  have allc (c : AbsenceAssignment (W d)) (hc : HasBound c t) :
      HasAvoidingEdgeColoring G c (q+1) := avoiding_of_online win c hc
  have opt : ∀ c : AbsenceAssignment (W d), HasBound c t → HasAvoidingEdgeColoring G c (chiAvoid t G) :=
    Nat.sInf_mem (s := {r | ∀ c : AbsenceAssignment (W d), HasBound c t → HasAvoidingEdgeColoring G c r})
      ⟨q+1, allc⟩
  obtain ⟨k, hk⟩ := hd
  have lower : q < chiAvoid t G := by
    by_contra! hlo
    apply no_schedule (d := d) (t := t) ⟨k,hk⟩ false (by change t + t*0 < d/2; omega)
    exact avoiding_mono hlo (opt _ (fun v => by simp [blockAssignment]))
  have cmp := offline_le_online t G
  refine ⟨by change chiAvoid t G = q+1; omega, by change chiOnline t G = q+1; omega, ?_⟩
  intro hh
  let c := blockAssignment (@kind d) t true
  have hc := block_proper (d := d) t
  refine ⟨c, hc, fun v => by simp [c, blockAssignment], allc c hc.1, ?_⟩
  intro r hr col
  apply no_schedule (d := d) (t := t) ⟨k,hk⟩ true (by change t + t*1 < d/2; omega)
  exact avoiding_mono (by omega) col

theorem nine :
    maxDegree (denseGraph 4) = 4 ∧ chiAvoid 1 (denseGraph 4) = 7 ∧
    chiOnline 1 (denseGraph 4) = 7 ∧ chiAvoid 1 (denseGraph 4) ≠ maxDegree (denseGraph 4) + 2*1 := by
  have hr : maxDegree (denseGraph 4) = 4 :=
    SimpleGraph.IsRegularOfDegree.maxDegree_eq (denseGraph 4) (regular (by decide : Even 4))
  obtain ⟨ha, ho, _⟩ := indices (d := 4) (t := 1) (by decide) (by decide)
  exact ⟨hr, ha, ho, by omega⟩

private theorem second {α : Type*} [DecidableEq α] (T : Finset α) (i : α) (h : 2 ≤ T.card) :
    ∃ j ∈ T, j ≠ i := by
  obtain ⟨j, hj, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i}) (t := T) (by rw [Finset.card_singleton]; omega)
  exact ⟨j, hj, by simpa using hn⟩

private theorem third {α : Type*} [DecidableEq α] (T : Finset α) (i j : α) (h : 3 ≤ T.card) :
    ∃ k ∈ T, k ≠ i ∧ k ≠ j := by
  have two : ({i,j} : Finset α).card ≤ 2 := by by_cases eq : i = j <;> simp [eq]
  obtain ⟨k, hk, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i,j}) (t := T) (by omega)
  exact ⟨k, hk, by simpa using hn⟩

/-- A vertex reaching every vertex witnesses connectedness. -/
theorem connected_of_reach {V : Type*} {G : SimpleGraph V} (base : V)
    (reach : ∀ v, G.Reachable base v) : G.Connected where
  preconnected := fun u v => (reach u).symm.trans (reach v)
  nonempty := ⟨base⟩

theorem connectivity {d : ℕ} (hd : Even d) (large : 4 ≤ d) : IsKVertexConnected (denseGraph d) d := by
  classical
  refine ⟨by rw [Fintype.card_fin]; omega, ?_⟩
  intro S small
  let A := Finset.univ.filter (fun i : Fin d => left i ∉ S)
  let B := Finset.univ.filter (fun i : Fin d => right i ∉ S)
  let X := Aᶜ.image left
  let Y := Bᶜ.image right
  have memA (i : Fin d) : i ∈ A ↔ left i ∉ S := by simp [A]
  have memB (i : Fin d) : i ∈ B ↔ right i ∉ S := by simp [B]
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hw
    exact left_ne_right _ _ eq.symm
  have subset : X ∪ Y ⊆ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simpa [A] using hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simpa [B] using hi
  have cx : X.card = d-A.card := by
    change (Aᶜ.image left).card = _
    rw [Finset.card_image_of_injective _ left_injective, Finset.card_compl, Fintype.card_fin]
  have cy : Y.card = d-B.card := by
    change (Bᶜ.image right).card = _
    rw [Finset.card_image_of_injective _ right_injective, Finset.card_compl, Fintype.card_fin]
  have xy : (X ∪ Y).card = d-A.card + (d-B.card) := by rw [Finset.card_union_of_disjoint dis, cx, cy]
  have ca : A.card ≤ d := by simpa using Finset.card_le_univ A
  have cb : B.card ≤ d := by simpa using Finset.card_le_univ B
  have total := Finset.card_le_card subset
  have nz : apex d ∉ X ∪ Y := by simp [X,Y]
  have more (hz : apex d ∈ S) : d+2 ≤ A.card+B.card := by
    have h := Finset.card_le_card (Finset.insert_subset hz subset)
    rw [Finset.card_insert_of_notMem nz, xy] at h
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let H := (denseGraph d).induce {v | v ∉ S}
  let l (i : Fin d) (h : i ∈ A) : {v : W d // v ∉ S} := ⟨left i, (memA _).mp h⟩
  let r (i : Fin d) (h : i ∈ B) : {v : W d // v ∉ S} := ⟨right i, (memB _).mp h⟩
  have direct {i j : Fin d} (hi : i ∈ A) (hj : j ∈ B) (h : i ≠ j ∨ d/2 ≤ i.val) :
      H.Reachable (l i hi) (r j hj) :=
    (show H.Adj (l i hi) (r j hj) from (cross i j).mpr h).reachable
  have through {i k j : Fin d} (hi : i ∈ A) (hi' : i ∈ B) (hk : k ∈ A) (hj : j ∈ B)
      (ki : k ≠ i) (ji : j ≠ i) (kj : k ≠ j) :
      H.Reachable (l i hi) (r i hi') :=
    ((direct hi hj (.inl ji.symm)).trans (direct hk hj (.inl kj)).symm).trans (direct hk hi' (.inl ki))
  have across (i j : Fin d) (hi : i ∈ A) (hj : j ∈ B) : H.Reachable (l i hi) (r j hj) := by
    by_cases regularEdge : i ≠ j ∨ d/2 ≤ i.val
    · exact direct hi hj regularEdge
    push Not at regularEdge
    obtain ⟨rfl, port⟩ := regularEdge
    by_cases hz : apex d ∈ S
    · have total' := more hz
      by_cases hb : 3 ≤ B.card
      · obtain ⟨k, hk, ki⟩ := second A i (by omega)
        obtain ⟨j, hj', ji, jk⟩ := third B i k hb
        exact through hi hj hk hj' ki ji jk.symm
      · obtain ⟨j, hj', ji⟩ := second B i (by omega)
        obtain ⟨k, hk, ki, kj⟩ := third A i j (by omega)
        exact through hi hj hk hj' ki ji kj
    · let z : {v : W d // v ∉ S} := ⟨apex d, hz⟩
      have h₁ : H.Adj (l i hi) z := (left_spoke i).mpr port
      have h₂ : H.Adj (r i hj) z := (right_spoke i).mpr port
      exact h₁.reachable.trans h₂.symm.reachable
  have core (v : {v : W d // v ∉ S}) (hv : v.val ≠ apex d) : H.Reachable (l i₀ hi₀) v := by
    obtain ⟨v, outside⟩ := v
    rcases vertices v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | eq
    · exact (across i₀ j₀ hi₀ hj₀).trans (across i j₀ ((memA _).mpr outside) hj₀).symm
    · exact across i₀ i hi₀ ((memB _).mpr outside)
    · exact False.elim (hv eq)
  refine connected_of_reach (G := H) (l i₀ hi₀) (fun v => ?_)
  by_cases hv : v.val = apex d
  · have dn : ((denseGraph d).neighborFinset (apex d)).card = d := regular hd _
    obtain ⟨u, hu, hS⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S) (t := (denseGraph d).neighborFinset (apex d)) (by omega)
    have adj := ((denseGraph d).mem_neighborFinset _ _).mp hu
    have edge : H.Adj ⟨u, hS⟩ v := by
      change (denseGraph d).Adj u v.val
      rw [hv]
      exact adj.symm
    exact (core ⟨u,hS⟩ adj.ne.symm).trans edge.reachable
  · exact core v hv

theorem theorem1 : Theorem1_DenseStmt := by
  refine ⟨?_, nine⟩
  intro t d ht hd large
  obtain ⟨ha, ho, proper⟩ := indices hd large
  have cls := class_two hd (by omega)
  have maximum : maxDegree (denseGraph d) = d :=
    SimpleGraph.IsRegularOfDegree.maxDegree_eq (denseGraph d) (regular hd)
  have idx : chromaticIndex (denseGraph d) = d+1 := by simpa [IsClassTwo, maximum] using cls
  have ev := hd
  obtain ⟨k,hk⟩ := ev
  exact ⟨regular hd, connectivity hd (by omega), cls, ha, ho, by omega, proper⟩

end SchauzAbsence.DenseFamily
