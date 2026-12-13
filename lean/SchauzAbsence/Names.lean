module

public import SchauzAbsence.Fibers

@[expose] public section

namespace SchauzAbsence

open SpecGate
open scoped Classical

/-- Ordered incidence form of a total coloring. -/
structure Names {X : Type*} (G : SimpleGraph X) (q : ℕ) where
  v : X → Fin q
  e : ∀ x y, G.Adj x y → Fin q
  symm : ∀ x y (h : G.Adj x y), e y x h.symm = e x y h
  adj : ∀ x y, G.Adj x y → v x ≠ v y
  free : ∀ x y h, v x ≠ e x y h
  star : ∀ x y z h k, e x y h = e x z k → y = z

namespace Names

variable {X Y : Type*} {G : SimpleGraph X} {q : ℕ}

def ofTotal (Φ : TotalColoring G q) : Names G q where
  v := Φ.vColor
  e x y h := Φ.eColor ⟨s(x,y),G.mem_edgeSet.mpr h⟩
  symm _ _ _ := congrArg Φ.eColor (Subtype.ext Sym2.eq_swap)
  adj _ _ h := Φ.vertices h
  free x y h := Φ.incidence ⟨s(x,y),G.mem_edgeSet.mpr h⟩ x (Sym2.mem_mk_left _ _)
  star := by
    intro x y z h k eq
    by_contra no
    refine Φ.edges ⟨s(x,y),G.mem_edgeSet.mpr h⟩ ⟨s(x,z),G.mem_edgeSet.mpr k⟩ ?_
      ⟨x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ eq
    intro p
    have same : s(x,y) = s(x,z) := congrArg Subtype.val p
    rcases Sym2.eq_iff.mp same with a | a <;> grind

def total (A : Names G q) : TotalColoring G q where
  vColor := A.v
  eColor := SimpleGraph.EdgeLabeling.mk A.e A.symm
  vertices h := A.adj _ _ h
  incidence := by
    rintro ⟨e,he⟩ x hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact A.free x y (G.mem_edgeSet.mp he)
  edges := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ ne ⟨x,hx,hy⟩ eq
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hy
    exact ne (Subtype.ext (congrArg (s(x,·)) (A.star x y z (G.mem_edgeSet.mp he)
      (G.mem_edgeSet.mp hf) eq)))

def perm (A : Names G q) (σ : Equiv.Perm (Fin q)) : Names G q where
  v x := σ (A.v x)
  e x y h := σ (A.e x y h)
  symm x y h := congrArg σ (A.symm x y h)
  adj _ _ h eq := A.adj _ _ h (σ.injective eq)
  free _ _ h eq := A.free _ _ h (σ.injective eq)
  star _ _ _ h k eq := A.star _ _ _ h k (σ.injective eq)

def pull (A : Names G q) {B : SimpleGraph Y} (f : B →g G) (inj : Function.Injective f) :
    Names B q where
  v := A.v ∘ f
  e _ _ h := A.e _ _ (f.map_rel h)
  symm x y h := A.symm (f x) (f y) (f.map_rel h)
  adj _ _ h := A.adj _ _ (f.map_rel h)
  free _ _ h := A.free _ _ (f.map_rel h)
  star _ _ _ h k eq := inj (A.star _ _ _ (f.map_rel h) (f.map_rel k) eq)

def spare (A : Names G q) (x : X) (r : Fin q) :=
  A.v x ≠ r ∧ ∀ y h, A.e x y h ≠ r

theorem available [Fintype X] (A : Names G q) (x : X) (s : Finset (Fin q))
    (bound : G.degree x + 1 + s.card < q) : ∃ r ∉ s, A.spare x r := by
  classical
  let g (v : G.neighborFinset x) := A.e x v.val ((G.mem_neighborFinset _ _).mp v.property)
  let U := Finset.univ.image g
  have few : U.card ≤ G.degree x :=
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_coe,G.card_neighborFinset_eq_degree])
  have room : (s ∪ insert (A.v x) U).card < (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    have := Finset.card_union_le s (insert (A.v x) U)
    have := Finset.card_insert_le (A.v x) U
    omega
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  rw [Finset.mem_union,Finset.mem_insert,not_or,not_or] at hr
  refine ⟨r,hr.1,Ne.symm hr.2.1,?_⟩
  intro y h eq
  exact hr.2.2 (Finset.mem_image.mpr ⟨⟨y,(G.mem_neighborFinset _ _).mpr h⟩,Finset.mem_univ _,eq⟩)

end Names
end SchauzAbsence
