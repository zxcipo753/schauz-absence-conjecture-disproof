module

public import SchauzAbsence.Typical
public import SchauzAbsence.Threshold
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace SchauzAbsence.Fibers

open SpecGate
open scoped Classical BigOperators

section Projection
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Contract the steps that do not change the image. If each nonconstant
image edge has only one preimage along the walk, the result is a trail. -/
theorem project (p : V → W) {x y : V} (w : G.Walk x y) (tr : w.IsTrail)
    (good : ∀ a b, s(a,b) ∈ w.edges → p a ≠ p b → H.Adj (p a) (p b))
    (unique : ∀ a b c e, s(a,b) ∈ w.edges → s(c,e) ∈ w.edges → p a ≠ p b →
      p a = p c → p b = p e → s(a,b) = s(c,e)) :
    ∃ t : H.Walk (p x) (p y), t.IsTrail ∧ t.length ≤ w.length ∧
      (∀ u v, s(u,v) ∈ t.edges ↔ ∃ a b, s(a,b) ∈ w.edges ∧ p a ≠ p b ∧ p a = u ∧ p b = v) := by
  classical
  induction w with
  | nil => exact ⟨.nil,by simp⟩
  | @cons x y z h w ih =>
    obtain ⟨trail,fresh⟩ := (SimpleGraph.Walk.isTrail_cons h w).mp tr
    have sub (a b) (mem : s(a,b) ∈ w.edges) : s(a,b) ∈ (w.cons h).edges := by
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_of_mem _ mem
    have head : s(x,y) ∈ (w.cons h).edges := by simp
    obtain ⟨t,ht,len,edges⟩ := ih trail (fun a b k => good a b (sub _ _ k))
      (fun a b c e k l => unique a b c e (sub _ _ k) (sub _ _ l))
    have step (u v) :
        (∃ a b, s(a,b) ∈ (w.cons h).edges ∧ p a ≠ p b ∧ p a = u ∧ p b = v) ↔
        (p x ≠ p y ∧ s(u,v) = s(p x,p y)) ∨ s(u,v) ∈ t.edges := by
      rw [edges]
      constructor
      · rintro ⟨a,b,mem,ne,rfl,rfl⟩
        rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at mem
        rcases mem with ab | ab
        · left
          rcases Sym2.eq_iff.mp ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨ne,rfl⟩
          · exact ⟨Ne.symm ne,Sym2.eq_swap⟩
        exact .inr ⟨a,b,ab,ne,rfl,rfl⟩
      · rintro (⟨ne,eq⟩ | ⟨a,b,mem,ne,rfl,rfl⟩)
        · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨x,y,head,ne,rfl,rfl⟩
          · exact ⟨y,x,by rw [Sym2.eq_swap]; exact head,Ne.symm ne,rfl,rfl⟩
        exact ⟨a,b,sub _ _ mem,ne,rfl,rfl⟩
    by_cases eq : p x = p y
    · refine ⟨t.copy eq.symm rfl,?_,?_,?_⟩
      · exact ⟨by simpa using ht.edges_nodup⟩
      · simpa using len.trans (Nat.le_succ _)
      · intro u v
        rw [step]
        simp [eq]
    have adj := good x y head eq
    refine ⟨t.cons adj,(SimpleGraph.Walk.isTrail_cons _ _).mpr ⟨ht,?_⟩,by simpa using len,?_⟩
    · intro mem
      obtain ⟨a,b,k,_,ax,by'⟩ := (edges _ _).mp mem
      exact fresh ((unique x y a b head (sub _ _ k) eq ax.symm by'.symm) ▸ k)
    · intro u v
      rw [step]
      simp [eq]

theorem projected {g : ℕ} (hg : GirthGe H g) (p : V → W) {x : V} (w : G.Walk x x) (tr : w.IsTrail)
    (good : ∀ a b, s(a,b) ∈ w.edges → p a ≠ p b → H.Adj (p a) (p b))
    (unique : ∀ a b c e, s(a,b) ∈ w.edges → s(c,e) ∈ w.edges → p a ≠ p b →
      p a = p c → p b = p e → s(a,b) = s(c,e))
    (cross : ∃ a b, s(a,b) ∈ w.edges ∧ p a ≠ p b) : g ≤ w.length := by
  classical
  obtain ⟨t,trail,len,edges⟩ := project p w tr good unique
  obtain ⟨a,b,mem,ne⟩ := cross
  have hit := (edges (p a) (p b)).mpr ⟨a,b,mem,ne,rfl,rfl⟩
  have live : t ≠ .nil := by intro eq; rw [eq] at hit; simp at hit
  exact (hg _ _ (trail.isCycle_cycleBypass live)).trans (t.length_cycleBypass_le_length.trans len)

theorem constant {x y : V} (p : V → W) (w : G.Walk x y)
    (same : ∀ a b, s(a,b) ∈ w.edges → p a = p b) : ∀ a b, s(a,b) ∈ w.edges → p a = p x := by
  induction w with
  | nil => simp
  | @cons x y z adj w ih =>
    have h := same x y (by simp)
    rw [SimpleGraph.Walk.edges_cons] at same ⊢
    intro a b mem
    rcases List.mem_cons.mp mem with eq | k
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact h.symm
    exact (ih (fun _ _ l => same _ _ (List.mem_cons_of_mem _ l)) a b k).trans h.symm

end Projection

variable {Y X : Type*} {H : SimpleGraph Y} {B : SimpleGraph X} {D d g : ℕ}
    (φ : H.edgeSet → Fin D) (port : Fin D → X)

def cross (a b : Y × X) := ∃ h : H.Adj a.1 b.1,
  a.2 = port (φ ⟨s(a.1,b.1),H.mem_edgeSet.mpr h⟩) ∧
  b.2 = port (φ ⟨s(a.1,b.1),H.mem_edgeSet.mpr h⟩)

theorem reverse {a b : Y × X} (h : cross φ port a b) : cross φ port b a := by
  obtain ⟨h,p,q⟩ := h
  have eq : (⟨s(b.1,a.1),H.mem_edgeSet.mpr h.symm⟩ : H.edgeSet) =
      ⟨s(a.1,b.1),H.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
  exact ⟨h.symm,by rw [eq]; exact q,by rw [eq]; exact p⟩

def network (B : SimpleGraph X) : SimpleGraph (Y × X) where
  Adj a b := (a.1 = b.1 ∧ B.Adj a.2 b.2) ∨ cross φ port a b
  symm.symm _ _ h := h.imp (fun k => ⟨k.1.symm,k.2.symm⟩) (reverse φ port)
  loopless.irrefl _ h := h.elim (fun k => k.2.ne rfl) (fun ⟨k,_⟩ => k.ne rfl)

def copy (B : SimpleGraph X) (i : Y) : B →g network φ port B :=
  ⟨fun x => (i,x),fun h => .inl ⟨rfl,h⟩⟩

theorem connected (outer : H.Connected) (inner : B.Connected) : (network φ port B).Connected := by
  obtain ⟨y⟩ := outer.nonempty
  obtain ⟨x⟩ := inner.nonempty
  apply DenseFamily.connected_of_reach (y,x)
  rintro ⟨z,v⟩
  obtain ⟨w⟩ := outer y z
  induction w generalizing x with
  | nil => exact (inner x v).map (copy φ port B _)
  | @cons u a z h w ih =>
    let i := port (φ ⟨s(u,a),H.mem_edgeSet.mpr h⟩)
    have e : (network φ port B).Adj (u,i) (a,i) := .inr ⟨h,rfl,rfl⟩
    exact ((inner x i).map (copy φ port B u)).trans (e.reachable.trans (ih i))

theorem girth (outer : GirthGe H g) (inner : GirthGe B g) : GirthGe (network φ port B) g := by
  intro v w cw
  have adj (a b) (e : s(a,b) ∈ w.edges) := (network φ port B).mem_edgeSet.mp (w.edges_subset_edgeSet e)
  by_cases changeBase : ∃ a b, s(a,b) ∈ w.edges ∧ a.1 ≠ b.1
  · have step (a b : Y × X) (e : s(a,b) ∈ w.edges) (ne : a.1 ≠ b.1) : cross φ port a b :=
      (adj a b e).resolve_left (fun k => ne k.1)
    refine projected outer Prod.fst w cw.isTrail (fun a b e ne => (step a b e ne).choose) ?_ changeBase
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ ⟨e,u⟩ k l ne ac be
    change a = c at ac
    change b = e at be
    subst c
    subst e
    obtain ⟨_,hx,hy⟩ := step _ _ k ne
    obtain ⟨_,hz,hu⟩ := step _ _ l ne
    exact congrArg₂ (fun r s => s((a,r),(b,s))) (hx.trans hz.symm) (hy.trans hu.symm)
  push Not at changeBase
  have first := constant Prod.fst w changeBase
  have second (a b : Y × X) (e : s(a,b) ∈ w.edges) : B.Adj a.2 b.2 :=
    ((adj a b e).resolve_right (fun ⟨h,_⟩ => h.ne (changeBase a b e))).2
  refine projected inner Prod.snd w cw.isTrail (fun a b e _ => second a b e) ?_ ?_
  · intro a b c e k l _ ac be
    have ax : a = c := Prod.ext ((first _ _ k).trans (first _ _ l).symm) ac
    have by' : b = e := Prod.ext (((changeBase _ _ k).symm.trans ((first _ _ k).trans
      (first _ _ l).symm)).trans (changeBase _ _ l)) be
    rw [ax,by']
  · have ex : w.edges ≠ [] := by
      intro h
      have hc := cw.three_le_length
      have len := congrArg List.length h
      rw [SimpleGraph.Walk.length_edges,List.length_nil] at len
      omega
    have live : ∃ e, e ∈ w.edges := by
      cases eq : w.edges with
      | nil => exact False.elim (ex eq)
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨e,he⟩ := live
    induction e using Sym2.ind with
    | _ a b => exact ⟨a,b,he,(second a b he).ne⟩

theorem regular [Fintype X] [Fintype Y] (reg : IsRegular H D) (proper : IsProperEdgeColoring H D φ)
    (deg : ∀ x, B.degree x + (Finset.univ.filter fun j => port j = x).card = d) :
    IsRegular (network φ port B) d := by
  classical
  rintro ⟨y,x⟩
  let T := Finset.univ.filter (fun e : H.edgeSet => y ∈ e.val)
  have one : Set.InjOn φ (↑T) := by
    intro e he a ha eq
    by_contra ne
    exact proper e a ne ⟨y,(Finset.mem_filter.mp he).2,(Finset.mem_filter.mp ha).2⟩ eq
  have onto : T.image φ = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn one,Join.incidence_card,reg,Fintype.card_fin])
  have pick (j : Fin D) : ∃ z, ∃ h : H.Adj y z, φ ⟨s(y,z),H.mem_edgeSet.mpr h⟩ = j := by
    obtain ⟨⟨e,he⟩,mem,eq⟩ := Finset.mem_image.mp (show j ∈ T.image φ by rw [onto]; simp)
    have hs : y ∈ e := (Finset.mem_filter.mp mem).2
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hs
    exact ⟨z,H.mem_edgeSet.mp he,eq⟩
  choose z hz labels using pick
  have inj : Function.Injective z := by
    intro i j eq
    have e : (⟨s(y,z i),H.mem_edgeSet.mpr (hz i)⟩ : H.edgeSet) =
        ⟨s(y,z j),H.mem_edgeSet.mpr (hz j)⟩ := Subtype.ext (congrArg (s(y,·)) eq)
    exact (labels i).symm.trans ((congrArg φ e).trans (labels j))
  let A := (B.neighborFinset x).image (fun u => (y,u))
  let U := Finset.univ.filter (fun j => port j = x)
  let E := U.image (fun i => (z i,x))
  have eq : (network φ port B).neighborFinset (y,x) = A ∪ E := by
    ext ⟨w,v⟩
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_union]
    constructor
    · rintro (⟨eq',adj⟩ | ⟨h,p,r⟩)
      · exact .inl (Finset.mem_image.mpr ⟨v,(B.mem_neighborFinset _ _).mpr adj,Prod.ext eq' rfl⟩)
      · let j := φ ⟨s(y,w),H.mem_edgeSet.mpr h⟩
        have same := one (x₁ := ⟨s(y,z j),H.mem_edgeSet.mpr (hz j)⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩)
          (x₂ := ⟨s(y,w),H.mem_edgeSet.mpr h⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Sym2.mem_mk_left _ _⟩) (labels j)
        have pairs : s(y,z j) = s(y,w) := congrArg Subtype.val same
        have zw : z j = w := by rcases Sym2.eq_iff.mp pairs with a | a <;> grind
        exact .inr (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.symm⟩,
          Prod.ext zw (p.trans r.symm)⟩)
    · rintro (h | h)
      · obtain ⟨a,ha,eq'⟩ := Finset.mem_image.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
        exact .inl ⟨rfl,(B.mem_neighborFinset _ _).mp ha⟩
      · obtain ⟨i,hi,eq'⟩ := Finset.mem_image.mp h
        obtain ⟨hw,hv⟩ := Prod.mk.inj eq'
        subst w
        subst v
        have val := (Finset.mem_filter.mp hi).2
        have a : x = port (φ ⟨s(y,z i),H.mem_edgeSet.mpr (hz i)⟩) := by rw [labels,val]
        exact .inr ⟨hz i,a,a⟩
  have dis : Disjoint A E := by
    apply Finset.disjoint_left.mpr
    intro u h k
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp k
    exact (hz i).ne (congrArg Prod.fst he).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eq,Finset.card_union_of_disjoint dis]
  unfold A E
  rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
    Finset.card_image_of_injective _ (fun _ _ e => inj (congrArg Prod.fst e)),
    B.card_neighborFinset_eq_degree]
  exact deg x

end SchauzAbsence.Fibers
