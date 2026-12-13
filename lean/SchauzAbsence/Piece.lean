module

public import SchauzAbsence.SpokePlan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

@[expose] public section

namespace SchauzAbsence.Piece

open SpecGate SpokePlan Connector
open scoped Classical BigOperators

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {H : SimpleGraph X} {R : Finset (Sym2 X)}
    {t d n : ℕ} {P : Fin 3 → Finset ℕ} {used : Finset ℕ} {C : H.Coloring (Fin 2)}

structure Parts (H : SimpleGraph X) (R : Finset (Sym2 X)) (C : H.Coloring (Fin 2)) where
  idx : X → ↥R
  same : ∀ x y, H.Adj x y → idx x = idx y
  port : ∀ x, IsPort R x → x ∈ (idx x).val
  a : ↥R → X
  b : ↥R → X
  edge : ∀ i, i.val = s(a i,b i)
  left : ∀ i, C (a i) = 0
  right : ∀ i, C (b i) = 1

theorem components (F : OneFactorization H d) (j : Fin d) (sub : R ⊆ F.factor j)
    (reach : ∀ x, ∃ y, IsPort R y ∧ H.Reachable y x)
    (sep : ∀ e ∈ R, ∀ f ∈ R, ∀ x ∈ e, ∀ y ∈ f, H.Reachable x y → e = f)
    (C : H.Coloring (Fin 2)) : Nonempty (Parts H R C) := by
  classical
  have find (x : X) : ∃ i : ↥R, ∃ y ∈ i.val, H.Reachable y x := by
    obtain ⟨y,⟨e,he,hy⟩,p⟩ := reach x
    exact ⟨⟨e,he⟩,y,hy,p⟩
  choose idx y hit path using find
  have ends (i : ↥R) : ∃ a b : X, i.val = s(a,b) ∧ C a = 0 ∧ C b = 1 := by
    obtain ⟨e,he⟩ := i
    induction e using Sym2.ind with
    | _ a b =>
      have adj := H.mem_edgeSet.mp (mem_games.mp ((F.matching j).1 (sub he)))
      have two : ∀ x y : Fin 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (y = 0 ∧ x = 1) := by decide
      rcases two _ _ (C.valid adj) with h | h
      · exact ⟨a,b,rfl,h⟩
      · exact ⟨b,a,Sym2.eq_swap,h⟩
  choose a b edge l r using ends
  refine ⟨⟨idx,?_,?_,a,b,edge,l,r⟩⟩
  · intro x z adj
    exact Subtype.ext (sep _ (idx x).property _ (idx z).property _ (hit x) _ (hit z)
      ((path x).trans (adj.reachable.trans (path z).symm)))
  · rintro x ⟨e,he,hx⟩
    rw [sep _ (idx x).property _ he _ (hit x) _ hx (path x)]
    exact hx

structure Paint (H : SimpleGraph X) (R : Finset (Sym2 X)) (C : H.Coloring (Fin 2))
    (F : OneFactorization H d) (j : Fin d) (P : Fin 3 → Finset ℕ) (t : ℕ) (used : Finset ℕ)
    (n : ℕ) extends Parts H R C where
  blocks : RoundBlocks t (d+2*t) P
  cuts : R ⊆ F.factor j
  plan : Plan ↥R P (d+2*t) used n
  token : ℕ
  zero : token ∈ P 0
  base : ↥R → Fin d → ℕ
  inject : ∀ i, Function.Injective (base i)
  range : ∀ i k, base i k ∈ P 2 ∪ ordinary P (d+2*t)
  fixR : ∀ i, plan.right i ∉ P 0 → base i j = plan.right i
  fixL : ∀ i, plan.right i ∈ P 0 → plan.left i ∉ P 1 → base i j = plan.left i

theorem prepare (F : OneFactorization H d) (j : Fin d) (sub : R ⊆ F.factor j)
    (parts : Parts H R C) (B : RoundBlocks t (d+2*t) P) (ht : 1 ≤ t) (td : t ≤ d)
    (S : Plan ↥R P (d+2*t) used n) : Nonempty (Paint H R C F j P t used n) := by
  classical
  let U := P 2 ∪ ordinary P (d+2*t)
  have dis : Disjoint (P 2) (ordinary P (d+2*t)) :=
    Finset.disjoint_left.mpr fun _ h k => outside k _ h
  have eq : Fintype.card U = d := by
    rw [Fintype.card_coe,Finset.card_union_of_disjoint dis,B.size,size B]
    omega
  let g := Fintype.equivFinOfCardEq eq
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (P 0).card by rw [B.size]; omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (P 2).card by rw [B.size]; omega)
  let target (i : ↥R) := if S.right i ∈ P 0 then
    (if S.left i ∈ P 1 then b else S.left i) else S.right i
  have ok (i) : target i ∈ U := by
    unfold target
    split
    · split
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ ((Finset.mem_union.mp (Finset.mem_sdiff.mp (S.left_ok i)).1).resolve_left
          (by assumption))
    · exact Finset.mem_union_right _ ((Finset.mem_union.mp (Finset.mem_sdiff.mp (S.right_ok i)).1).resolve_left
        (by assumption))
  let f (i : ↥R) := (Equiv.swap j (g ⟨target i,ok i⟩)).trans g.symm
  have broken (i) : (f i j).val = target i := by simp [f]
  refine ⟨⟨parts,B,sub,S,a,ha,fun i k => (f i k).val,
    fun i => Subtype.val_injective.comp (f i).injective,fun i k => (f i k).property,?_,?_⟩⟩
  · intro i hi
    exact (broken i).trans (ite_eq_right hi)
  · intro i hi h
    rw [broken]
    unfold target
    rw [ite_eq_left hi,ite_eq_right h]

variable {F : OneFactorization H d} {j : Fin d} (A : Paint H R C F j P t used n)

namespace Paint

def costAt (x : X) := A.idx x ∈ A.plan.changes ∧ x = A.a (A.idx x)

noncomputable def bans (x : X) : Finset ℕ :=
  if A.costAt x then insert (A.plan.right (A.idx x)) ((P 0).erase A.token) else P (C x).castSucc

def spoke (x : X) := if x = A.a (A.idx x) then A.plan.left (A.idx x) else A.plan.right (A.idx x)

noncomputable def label (F : OneFactorization H d) (e : H.edgeSet) : Fin d :=
  Classical.choose (F.partition e.val (mem_games.mpr e.property))

theorem tag (F : OneFactorization H d) (e : H.edgeSet) : e.val ∈ F.factor (label F e) :=
  (Classical.choose_spec (F.partition e.val (mem_games.mpr e.property))).1

noncomputable def color (i : ↥R) (e : H.edgeSet) : ℕ :=
  if i ∈ A.plan.changes ∧ A.a i ∈ e.val ∧ A.base i (label F e) = A.plan.left i then A.token
  else A.base i (label F e)

include A in
theorem high {x : ℕ} (hx : x ∈ P 2 ∪ ordinary P (d+2*t)) :
    x < d+2*t ∧ ∀ i : Fin 2, x ∉ P i.castSucc := by
  rcases Finset.mem_union.mp hx with h | h
  · exact ⟨Finset.mem_range.mp (A.blocks.inside 2 h),fun i k => cast_ne _ (not_same A.blocks k h)⟩
  · exact ⟨Finset.mem_range.mp (Finset.mem_sdiff.mp h).1,fun i => outside h _⟩

theorem switched (i : ↥R) (h : i ∈ A.plan.changes) :
    A.plan.right i ∈ ordinary P (d+2*t) ∧ A.base i j = A.plan.right i := by
  have ne := ((A.plan.mark i).mp h).2
  exact ⟨(Finset.mem_union.mp (Finset.mem_sdiff.mp (A.plan.right_ok i)).1).resolve_left ne,A.fixR i ne⟩

theorem left_side (x : X) (h : A.costAt x) : C x = 0 :=
  (congrArg C h.2).trans (A.left _)

theorem modified (x : X) : (A.bans x).card = t ∧ A.bans x ⊆ Finset.range (d+2*t) ∧
    (A.costAt x → IsPort R x ∧ C x = 0 ∧ (P (C x).castSucc \ A.bans x).card = 1) ∧
    (¬A.costAt x → A.bans x = P (C x).castSucc) := by
  by_cases h : A.costAt x
  · have a := (A.switched _ h.1).1
    have no := outside a 0
    have side := A.left_side x h
    have ne : A.plan.right (A.idx x) ∉ (P 0).erase A.token :=
      fun k => no (Finset.mem_erase.mp k).2
    rw [bans,ite_eq_left h]
    refine ⟨?_,?_,fun _ => ⟨?_,side,?_⟩,fun hn => False.elim (hn h)⟩
    · rw [Finset.card_insert_of_notMem ne,Finset.card_erase_add_one A.zero,A.blocks.size]
    · exact Finset.insert_subset (Finset.mem_sdiff.mp a).1
        ((Finset.erase_subset _ _).trans (A.blocks.inside 0))
    · refine ⟨_,(A.idx x).property,?_⟩
      rw [A.edge]
      exact Sym2.mem_iff.mpr (.inl h.2)
    · rw [side]
      change (P 0 \ insert _ ((P 0).erase A.token)).card = 1
      have eq : P 0 \ insert (A.plan.right (A.idx x)) ((P 0).erase A.token) = {A.token} := by
        ext r
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
        have := A.zero
        grind
      rw [eq,Finset.card_singleton]
  · rw [bans,ite_eq_right h]
    exact ⟨A.blocks.size _,A.blocks.inside _,fun a => False.elim (h a),fun _ => rfl⟩

theorem ban_cases {x : X} {r : ℕ} (h : r ∈ A.bans x) :
    r ∈ P (C x).castSucc ∧ (A.costAt x → r ≠ A.token) ∨
      A.costAt x ∧ r = A.plan.right (A.idx x) ∧ r ∈ ordinary P (d+2*t) := by
  unfold bans at h
  split at h
  · rename_i a
    rcases Finset.mem_insert.mp h with eq | k
    · subst r
      exact .inr ⟨a,rfl,(A.switched _ a.1).1⟩
    · left
      rw [A.left_side x a]
      exact ⟨(Finset.mem_erase.mp k).2,fun _ => (Finset.mem_erase.mp k).1⟩
  · rename_i a
    exact .inl ⟨h,fun k => False.elim (a k)⟩

theorem apart {x y : X} (adj : H.Adj x y) : Disjoint (A.bans x) (A.bans y) := by
  apply Finset.disjoint_left.mpr
  intro r hx hy
  rcases A.ban_cases hx with ⟨a,_⟩ | ⟨a,_,ha⟩ <;> rcases A.ban_cases hy with ⟨b,_⟩ | ⟨b,_,hb⟩
  · exact C.valid adj (Fin.castSucc_injective _ (not_same A.blocks a b))
  · exact outside hb _ a
  · exact outside ha _ b
  · exact C.valid adj ((A.left_side _ a).trans (A.left_side _ b).symm)

theorem away (x : X) : Disjoint (A.bans x) (P 2) := by
  apply Finset.disjoint_left.mpr
  intro r h k
  rcases A.ban_cases h with ⟨a,_⟩ | ⟨_,_,a⟩
  · exact cast_ne _ (not_same A.blocks a k)
  · exact outside a _ k

theorem distinct (i : ↥R) (e f : H.edgeSet) (touch : Meet e.val f.val)
    (eq : A.color i e = A.color i f) : e = f := by
  have ne (g : H.edgeSet) : A.base i (label F g) ≠ A.token := by
    intro h
    exact (A.high (A.range i (label F g))).2 0 (h ▸ A.zero)
  have same : A.base i (label F e) = A.base i (label F f) := by
    unfold color at eq
    split_ifs at eq <;> grind
  have h := tag F f
  rw [← A.inject i same] at h
  by_contra diff
  exact (F.matching _).2.2 _ (tag F e) _ h (fun k => diff (Subtype.ext k)) touch

theorem unbroken {x : X} (port : IsPort R x) (e : H.edgeSet) (hx : x ∈ e.val)
    (survive : e.val ∉ R) : A.base (A.idx x) (label F e) ≠ A.base (A.idx x) j := by
  intro eq
  have h := tag F e
  rw [A.inject _ eq] at h
  exact (F.matching j).2.2 _ h _ (A.cuts (A.idx x).property)
    (fun k => survive (k ▸ (A.idx x).property)) ⟨x,hx,A.port x port⟩

theorem old_ok {x : X} (e : H.edgeSet) (hx : x ∈ e.val) (survive : e.val ∉ R) :
    A.color (A.idx x) e < d+2*t ∧ A.color (A.idx x) e ∉ A.bans x := by
  have high := A.high (A.range (A.idx x) (label F e))
  unfold color
  split
  · rename_i ex
    refine ⟨Finset.mem_range.mp (A.blocks.inside _ A.zero),?_⟩
    intro h
    rcases A.ban_cases h with ⟨h0,hn⟩ | ⟨_,_,hd⟩
    · have eq := not_same A.blocks h0 A.zero
      have same : x = A.a (A.idx x) := by
        by_contra ne
        have he := e.property
        rw [(Sym2.mem_and_mem_iff ne).mp ⟨hx,ex.2.1⟩] at he
        have side : C x = 0 := Fin.castSucc_injective _ eq
        exact C.valid (H.mem_edgeSet.mp he) (side.trans (A.left _).symm)
      exact hn ⟨ex.1,same⟩ rfl
    · exact outside hd _ A.zero
  · refine ⟨high.1,?_⟩
    intro h
    rcases A.ban_cases h with ⟨h0,_⟩ | ⟨hc,eq,_⟩
    · exact high.2 _ h0
    · exact A.unbroken ((A.modified x).2.2.1 hc).1 e hx survive
        (eq.trans (A.switched _ hc.1).2.symm)

theorem sides (x : X) (h : IsPort R x) :
    (x = A.a (A.idx x) ∧ C x = 0 ∧ A.spoke x = A.plan.left (A.idx x)) ∨
    (x = A.b (A.idx x) ∧ C x = 1 ∧ A.spoke x = A.plan.right (A.idx x)) := by
  have mem := A.port x h
  rw [A.edge,Sym2.mem_iff] at mem
  by_cases ha : x = A.a (A.idx x)
  · exact .inl ⟨ha,(congrArg C ha).trans (A.left _),ite_eq_left ha⟩
  have hb := mem.resolve_left ha
  exact .inr ⟨hb,(congrArg C hb).trans (A.right _),ite_eq_right ha⟩

theorem unique_spoke {x y : X} (h : IsPort R x) (k : IsPort R y) (eq : A.spoke x = A.spoke y) :
    x = y := by
  rcases A.sides x h with ⟨a,_,a'⟩ | ⟨a,_,a'⟩ <;>
    rcases A.sides y k with ⟨b,_,b'⟩ | ⟨b,_,b'⟩ <;> rw [a',b'] at eq
  · exact a.trans ((congrArg A.a (A.plan.left_inj eq)).trans b.symm)
  · exact False.elim (A.plan.cross _ _ eq)
  · exact False.elim (A.plan.cross _ _ eq.symm)
  · exact a.trans ((congrArg A.b (A.plan.right_inj eq)).trans b.symm)

theorem spoke_ok {x : X} (h : IsPort R x) :
    A.spoke x < d+2*t ∧ A.spoke x ∉ A.bans x ∧ A.spoke x ∉ P 2 ∧ A.spoke x ∉ used := by
  have basic {r : ℕ} {i : Fin 3} (hr : r ∈ (P i ∪ ordinary P (d+2*t)) \ used) :
      r < d+2*t ∧ (∀ l, l ≠ i → r ∉ P l) ∧ r ∉ used := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hr
    rcases Finset.mem_union.mp a with ha | ha
    · exact ⟨Finset.mem_range.mp (A.blocks.inside _ ha),fun _ ne h' => ne (not_same A.blocks h' ha),b⟩
    · exact ⟨Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1,fun _ _ => outside ha _,b⟩
  rcases A.sides x h with ⟨_,c,eq⟩ | ⟨_,c,eq⟩
  · rw [eq]
    obtain ⟨lo,no,free⟩ := basic (A.plan.left_ok (A.idx x))
    refine ⟨lo,?_,no 2 (by decide),free⟩
    intro bad
    rcases A.ban_cases bad with ⟨k,_⟩ | ⟨_,same,_⟩
    · rw [c] at k
      exact no 0 (by decide) k
    · exact A.plan.cross _ _ same
  · rw [eq]
    obtain ⟨lo,no,free⟩ := basic (A.plan.right_ok (A.idx x))
    refine ⟨lo,?_,no 2 (by decide),free⟩
    intro bad
    rcases A.ban_cases bad with ⟨k,_⟩ | ⟨k,_,_⟩
    · rw [c] at k
      exact no 1 (by decide) k
    · exact (by decide : (1 : Fin 2) ≠ 0) (c.symm.trans (A.left_side x k))

theorem separate_spoke {x : X} (port : IsPort R x) (e : H.edgeSet) (hx : x ∈ e.val)
    (survive : e.val ∉ R) : A.color (A.idx x) e ≠ A.spoke x := by
  have high := (A.high (A.range (A.idx x) (label F e))).2
  have ne := A.unbroken port e hx survive
  intro eq
  unfold color at eq
  split at eq
  · rename_i a
    rcases A.sides x port with ⟨_,_,s⟩ | ⟨_,_,s⟩
    · have h := (A.plan.mark _).mp a.1
      have hd := (Finset.mem_union.mp (Finset.mem_sdiff.mp (A.plan.left_ok (A.idx x))).1).resolve_left h.1
      exact outside hd 0 ((eq.trans s) ▸ A.zero)
    · exact outside (A.switched _ a.1).1 0 ((eq.trans s) ▸ A.zero)
  · rename_i a
    rcases A.sides x port with ⟨ha,_,s⟩ | ⟨_,_,s⟩
    · have l := eq.trans s
      have out : A.plan.left (A.idx x) ∉ P 1 := fun k => high 1 (l ▸ k)
      by_cases h : A.plan.right (A.idx x) ∈ P 0
      · exact ne (l.trans (A.fixL _ h out).symm)
      exact a ⟨(A.plan.mark _).mpr ⟨out,h⟩,ha ▸ hx,l⟩
    · have r := eq.trans s
      exact ne (r.trans (A.fixR _ (fun k => high 0 (r ▸ k))).symm)

noncomputable def missing : Option X → Finset ℕ
  | none => P 2
  | some x => A.bans x

noncomputable def name : ∀ u v, (apexGraph H R).Adj u v → ℕ
  | none,none,h => False.elim h
  | none,some x,_ | some x,none,_ => A.spoke x
  | some x,some y,h => A.color (A.idx x) ⟨s(x,y),H.mem_edgeSet.mpr h.1⟩

theorem symmetric (x y) (h : (apexGraph H R).Adj x y) : A.name y x h.symm = A.name x y h := by
  cases x <;> cases y
  · exact False.elim h
  · rfl
  · rfl
  · simp only [name,← A.same _ _ h.1]
    exact congrArg (A.color _) (Subtype.ext Sym2.eq_swap)

theorem star (x y z) (h : (apexGraph H R).Adj x y) (k : (apexGraph H R).Adj x z)
    (eq : A.name x y h = A.name x z k) : y = z := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim h
    | some y =>
      cases z with
      | none => exact False.elim k
      | some z => exact congrArg some (A.unique_spoke h k eq)
  | some x =>
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some z => exact False.elim (A.separate_spoke h ⟨s(x,z),H.mem_edgeSet.mpr k.1⟩
          (Sym2.mem_mk_left _ _) k.2 eq.symm)
    | some y =>
      cases z with
      | none => exact False.elim (A.separate_spoke k ⟨s(x,y),H.mem_edgeSet.mpr h.1⟩
          (Sym2.mem_mk_left _ _) h.2 eq)
      | some z =>
        have he := A.distinct (A.idx x) ⟨s(x,y),H.mem_edgeSet.mpr h.1⟩ ⟨s(x,z),H.mem_edgeSet.mpr k.1⟩
          ⟨x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ eq
        have pair : s(x,y) = s(x,z) := congrArg Subtype.val he
        apply congrArg some
        rcases Sym2.eq_iff.mp pair with h' | h' <;> grind

theorem valid (x y) (h : (apexGraph H R).Adj x y) :
    A.name x y h < d+2*t ∧ A.name x y h ∉ A.missing x ∧
    (x = none → A.name x y h ∉ used) ∧ Disjoint (A.missing x) (A.missing y) := by
  cases x <;> cases y
  · exact False.elim h
  · have a := A.spoke_ok h
    exact ⟨a.1,a.2.2.1,fun _ => a.2.2.2,(A.away _).symm⟩
  · have a := A.spoke_ok h
    exact ⟨a.1,a.2.1,by simp,A.away _⟩
  · rename_i x y
    have a := A.old_ok (x := x) ⟨s(x,y),H.mem_edgeSet.mpr h.1⟩ (Sym2.mem_mk_left _ _) h.2
    exact ⟨a.1,a.2,by simp,A.apart h.1⟩

theorem solution :
    ∃ f : (apexGraph H R).edgeSet → ℕ,
      (∀ e a, Meet e.val a.val → f e = f a → e = a) ∧
      (∀ e, ∀ v ∈ e.val, f e < d+2*t ∧ f e ∉ A.missing v ∧ (v = none → f e ∉ used)) := by
  let f := SimpleGraph.EdgeLabeling.mk A.name A.symmetric
  refine ⟨f,?_,?_⟩
  · rintro ⟨e,he⟩ ⟨a,ha⟩ ⟨x,hx,hy⟩ eq
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hy
    have h := A.star x y z ((apexGraph H R).mem_edgeSet.mp he) ((apexGraph H R).mem_edgeSet.mp ha) eq
    exact Subtype.ext (congrArg (s(x,·)) h)
  · rintro ⟨e,he⟩ x hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    have k := A.valid x y ((apexGraph H R).mem_edgeSet.mp he)
    exact ⟨k.1,k.2.1,k.2.2.1⟩

end Paint
end SchauzAbsence.Piece
