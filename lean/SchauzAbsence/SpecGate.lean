module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

@[expose] public section

namespace SchauzAbsence.SpecGate

open scoped BigOperators

universe u

variable {V : Type u}

abbrev maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.maxDegree

abbrev IsRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ v, G.degree v = d

def IsKVertexConnected [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce {v | v ∉ S}).Connected

def Meet (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

def IsProperEdgeColoring (G : SimpleGraph V) (q : ℕ) (φ : G.edgeSet → Fin q) : Prop :=
  ∀ e f, e ≠ f → Meet e.val f.val → φ e ≠ φ f

def HasEdgeColoring (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ φ, IsProperEdgeColoring G q φ

noncomputable def chromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {q | HasEdgeColoring G q}

def IsClassTwo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  chromaticIndex G = maxDegree G + 1

abbrev AbsenceAssignment (V : Type u) := V → Finset ℕ

def HasBound (c : AbsenceAssignment V) (t : ℕ) : Prop := ∀ v, (c v).card ≤ t

def IsProperAbsence (G : SimpleGraph V) (c : AbsenceAssignment V) (t : ℕ) : Prop :=
  HasBound c t ∧ ∀ u v, G.Adj u v → Disjoint (c u) (c v)

def HasAvoidingEdgeColoring (G : SimpleGraph V) (c : AbsenceAssignment V) (q : ℕ) : Prop :=
  ∃ φ, IsProperEdgeColoring G q φ ∧ ∀ (e : G.edgeSet) (v : V), v ∈ e.val → (φ e).val ∉ c v

noncomputable def chiAvoid (t : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {q | ∀ c : AbsenceAssignment V, HasBound c t → HasAvoidingEdgeColoring G c q}

def ProperAttainment (G : SimpleGraph V) (t q : ℕ) : Prop :=
  ∃ c : AbsenceAssignment V, IsProperAbsence G c t ∧ (∀ v, (c v).card = t) ∧
    HasAvoidingEdgeColoring G c q ∧ ∀ r < q, ¬HasAvoidingEdgeColoring G c r

/-- The edge finset with classical decidability of adjacency, shared by every game position. -/
noncomputable def games [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

@[simp] theorem mem_games [Fintype V] [DecidableEq V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ games G ↔ e ∈ G.edgeSet := by
  classical
  exact SimpleGraph.mem_edgeFinset

def IsMatchingIn [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (M : Finset (Sym2 V)) : Prop :=
  M ⊆ games G ∧ (∀ e ∈ M, ∀ v ∈ e, v ∉ U) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬Meet e f

abbrev deleteEdges (G : SimpleGraph V) (M : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (M : Set (Sym2 V))

def spend [DecidableEq V] (b : V → ℕ) (U : Finset V) (v : V) : ℕ :=
  if v ∈ U then b v - 1 else b v

def OnlineCompletable {V : Type u} [Fintype V] [DecidableEq V] :
    SimpleGraph V → (V → ℕ) → ℕ → Prop
  | G, _, 0 => games G = ∅
  | G, b, q + 1 => ∀ U : Finset V, (∀ v ∈ U, 0 < b v) →
      ∃ M, IsMatchingIn G U M ∧ OnlineCompletable (deleteEdges G M) (spend b U) q

theorem OnlineCompletable.zero {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b : V → ℕ} (done : games G = ∅) : OnlineCompletable G b 0 := done

theorem OnlineCompletable.succ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b : V → ℕ} {q : ℕ}
    (play : ∀ U : Finset V, (∀ v ∈ U, 0 < b v) →
      ∃ M, IsMatchingIn G U M ∧ OnlineCompletable (deleteEdges G M) (spend b U) q) :
    OnlineCompletable G b (q + 1) := play

noncomputable def chiOnline [Fintype V] [DecidableEq V] (t : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {q | OnlineCompletable G (fun _ => t) q}

structure LineDigraph (G : SimpleGraph V) where
  arc : G.edgeSet → G.edgeSet → Prop
  adjacent : ∀ {e f}, arc e f → G.lineGraph.Adj e f
  oriented : ∀ {e f}, G.lineGraph.Adj e f → arc e f ∨ arc f e
  asymmetric : ∀ {e f}, arc e f → ¬arc f e

def IsKernel {G : SimpleGraph V} (D : LineDigraph G) (S K : Finset G.edgeSet) : Prop :=
  K ⊆ S ∧ (∀ e ∈ K, ∀ f ∈ K, ¬D.arc e f) ∧
    ∀ e ∈ S, e ∉ K → ∃ f ∈ K, D.arc e f

def IsKernelPerfect {G : SimpleGraph V} (D : LineDigraph G) : Prop :=
  ∀ S, ∃ K, IsKernel D S K

noncomputable def outNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : LineDigraph G) (e : G.edgeSet) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (D.arc e)

def OutDegLe [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : LineDigraph G) (d : ℕ) : Prop :=
  ∀ e, (outNeighbors D e).card ≤ d

def GirthGe (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length

abbrev HasVertexColoring (G : SimpleGraph V) (k : ℕ) : Prop := Nonempty (G.Coloring (Fin k))

def ChromaticNumberEq (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasVertexColoring G k ∧ ∀ r < k, ¬HasVertexColoring G r

def IsUniquelyKColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ChromaticNumberEq G k ∧ ∀ f₁ f₂ : G.Coloring (Fin k),
    ∃ σ : Equiv.Perm (Fin k), ∀ v, f₂ v = σ (f₁ v)

structure TotalColoring (G : SimpleGraph V) (q : ℕ) where
  vColor : V → Fin q
  eColor : G.edgeSet → Fin q
  vertices : ∀ {x y}, G.Adj x y → vColor x ≠ vColor y
  edges : IsProperEdgeColoring G q eColor
  incidence : ∀ (e : G.edgeSet) (v : V), v ∈ e.val → vColor v ≠ eColor e

def editCount [Fintype V] {G : SimpleGraph V} {q : ℕ} (Φ : TotalColoring G q)
    (f₀ : V → Fin q) : ℕ :=
  (Finset.univ.filter (fun v => Φ.vColor v ≠ f₀ v)).card

def EditDistanceEq [Fintype V] (G : SimpleGraph V) (q : ℕ) (f₀ : V → Fin q) (d : ℕ) : Prop :=
  (∃ Φ : TotalColoring G q, editCount Φ f₀ = d) ∧
    ∀ Φ : TotalColoring G q, d ≤ editCount Φ f₀

def HasRestrictedTotalColoring [Fintype V] (G : SimpleGraph V) (q k : ℕ) : Prop :=
  ∃ Φ : TotalColoring G q, (Finset.univ.image Φ.vColor).card ≤ k

def MinRestrictedTotalPaletteEq [Fintype V] (G : SimpleGraph V) (k q : ℕ) : Prop :=
  HasRestrictedTotalColoring G q k ∧ ∀ r < q, ¬HasRestrictedTotalColoring G r k

structure OneFactorization [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) where
  factor : Fin d → Finset (Sym2 V)
  matching : ∀ i, IsMatchingIn G ∅ (factor i)
  covers : ∀ i (v : V), ∃ e ∈ factor i, v ∈ e
  partition : ∀ e ∈ games G, ∃! i, e ∈ factor i

def IsPort (R : Finset (Sym2 V)) (v : V) : Prop := ∃ e ∈ R, v ∈ e

/-- Subdivide each edge of R once and identify all the subdivision vertices. -/
def apexGraph (G : SimpleGraph V) (R : Finset (Sym2 V)) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | some v, none | none, some v => IsPort R v
    | some u, some v => G.Adj u v ∧ s(u, v) ∉ R
  symm.symm u v h := by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun h' => h.2 (Sym2.eq_swap ▸ h')⟩
  loopless.irrefl v := by
    cases v with
    | none => exact id
    | some v => exact fun h => G.loopless.irrefl v h.1

def denseCross (d x y : ℕ) : Prop :=
  x < d ∧ d ≤ y ∧ y < 2 * d ∧ (y ≠ d + x ∨ d / 2 ≤ x)

def densePort (d x : ℕ) : Prop := x < d / 2 ∨ (d ≤ x ∧ x < d + d / 2)

/-- The left shore starts at zero, the right shore at d, and the apex has index 2d. -/
def denseGraph (d : ℕ) : SimpleGraph (Fin (2 * d + 1)) :=
  SimpleGraph.fromRel fun x y => denseCross d x.val y.val ∨ (x.val = 2 * d ∧ densePort d y.val)

instance (d : ℕ) : DecidableRel (denseGraph d).Adj := by
  intro u v
  unfold denseGraph SimpleGraph.fromRel denseCross densePort
  infer_instance

/-- The three intervals and the deleted cross edges of the regular three-center family. -/
def intervalStart (d j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then d / 2 - d / 2 / 2 else d / 2

def inInterval (d j i : ℕ) : Prop :=
  intervalStart d j ≤ i ∧ i < intervalStart d j + d / 2

def cutPartner (d j i : ℕ) : ℕ :=
  if j = 1 then intervalStart d j + ((i - intervalStart d j + 1) % (d / 2)) else i

/-- Two shores and independently colored groups of subdivision centers. -/
abbrev CenterVertices (I J : Type*) := (Bool × I) ⊕ J

def centerGraph {I J K : Type*} (group : J → K) (active : J → I → Prop)
    (partner : J → I → I) : SimpleGraph (CenterVertices I J) where
  Adj
    | .inl (false,i),.inl (true,j) | .inl (true,j),.inl (false,i) =>
        ¬∃ c, active c i ∧ partner c i = j
    | .inl (_,_),.inl (_,_) => False
    | .inl (_,i),.inr c | .inr c,.inl (_,i) => active c i
    | .inr c,.inr b => group c ≠ group b
  symm.symm u v h := by
    rcases u with ⟨s,i⟩ | c <;> rcases v with ⟨t,j⟩ | b
    · cases s <;> cases t <;> exact h
    · cases s <;> exact h
    · cases t <;> exact h
    · exact Ne.symm h
  loopless.irrefl v := by
    rcases v with ⟨s,i⟩ | c
    · cases s <;> exact id
    · exact fun h => h rfl

def threeActive (d : ℕ) (c : Fin 3) (i : Fin d) := inInterval d c.val i.val

def threePartner (d : ℕ) (c : Fin 3) (i : Fin d) : Fin d :=
  if ok : cutPartner d c.val i.val < d then ⟨_,ok⟩ else i

def threeCoordinates (d : ℕ) : CenterVertices (Fin d) (Fin 3) ≃ Fin (2*d+3) where
  toFun
    | .inl (false,i) => ⟨i.val,by have := i.isLt; omega⟩
    | .inl (true,i) => ⟨d+i.val,by have := i.isLt; omega⟩
    | .inr c => ⟨2*d+c.val,by have := c.isLt; omega⟩
  invFun i := if hl : i.val < d then .inl (false,⟨_,hl⟩) else
    if hr : i.val < 2*d then .inl (true,⟨i.val-d,by omega⟩) else .inr ⟨i.val-2*d,by have := i.isLt; omega⟩
  left_inv := by
    rintro (⟨s,i⟩ | c)
    · cases s <;> simp [i.isLt,show ¬d+i.val<d by omega,show d+i.val<2*d by have := i.isLt; omega]
    · simp [show ¬2*d+c.val<d by omega,show ¬2*d+c.val<2*d by omega]
  right_inv i := by dsimp only; split_ifs <;> apply Fin.ext <;> dsimp <;> omega

def threeCenterGraph (d : ℕ) : SimpleGraph (Fin (2*d+3)) :=
  (centerGraph (fun _ : Fin 3 => ()) (threeActive d) (threePartner d)).comap (threeCoordinates d).symm

noncomputable def subEdges [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : G.Subgraph) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => e.val ∈ F.edgeSet

noncomputable def localEditCount [Fintype V] {G : SimpleGraph V} (F : G.Subgraph) {q : ℕ}
    (Φ : TotalColoring G q) (f₀ : V → Fin q) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => v ∈ F.verts ∧ Φ.vColor v ≠ f₀ v).card

def CapacityBound [Fintype V] [DecidableEq V] {G : SimpleGraph V} (F : G.Subgraph)
    {q : ℕ} (f₀ : V → Fin q) (c : Fin q) (m : ℕ) : Prop :=
  ∀ T : Finset G.edgeSet, T ⊆ subEdges F →
    (∀ e ∈ T, ∀ v ∈ e.val, f₀ v ≠ c) →
    (∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬Meet e.val f.val) → T.card ≤ m

def AppendixA_VizingStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    chromaticIndex G ≤ maxDegree G + 1

def OfflineLeOnlineStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (t : ℕ) (G : SimpleGraph V),
    chiAvoid t G ≤ chiOnline t G

def Lemma3_1_RoundsStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : LineDigraph G) (d t : ℕ), IsKernelPerfect D → OutDegLe D d →
      chiOnline t G ≤ d + 2 * t + 1

def Lemma3_2_ApexStmt : Prop := by
  classical
  exact ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (d m : ℕ)
    (i₀ : Fin d) (P : OneFactorization H d) (R : Finset (Sym2 V)),
    IsRegular H d → H.IsBipartite → R ⊆ P.factor i₀ → R.card = m → 1 ≤ 2*m → 2*m ≤ d →
      ∃ D : LineDigraph (apexGraph H R), IsKernelPerfect D ∧ OutDegLe D d ∧
        ∀ e : (apexGraph H R).edgeSet, none ∈ e.val → (outNeighbors D e).card ≤ 2*m - 1

def Theorem1_DenseStmt : Prop :=
  (∀ t d : ℕ, 1 ≤ t → Even d → 2*t < d →
    let G := denseGraph d
    IsRegular G d ∧ IsKVertexConnected G d ∧ IsClassTwo G ∧
    chiAvoid t G = d + 2*t + 1 ∧ chiOnline t G = d + 2*t + 1 ∧
    chromaticIndex G + 2*t = d + 2*t + 1 ∧ (4*t < d → ProperAttainment G t (d + 2*t + 1))) ∧
  (maxDegree (denseGraph 4) = 4 ∧ chiAvoid 1 (denseGraph 4) = 7 ∧
    chiOnline 1 (denseGraph 4) = 7 ∧ chiAvoid 1 (denseGraph 4) ≠ maxDegree (denseGraph 4) + 2*1)

def Lemma4_1_AlgebraStmt : Prop := by
  classical
  exact ∀ d g : ℕ, 2 ≤ d → 3 ≤ g → ∃ n : ℕ, ∃ H : SimpleGraph (Fin n),
    H.Connected ∧ IsRegular H d ∧ H.IsBipartite ∧ GirthGe H g ∧ Nonempty (OneFactorization H d)

def Theorem2_GirthStmt : Prop := by
  classical
  exact ∀ t d g : ℕ, 1 ≤ t → 2*t + 2 ≤ d → 3 ≤ g → ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI := fin
    letI := dec
    ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
    chiAvoid t G = d + 2*t + 1 ∧ chiOnline t G = d + 2*t + 1 ∧
    (4*t + 2 ≤ d → ProperAttainment G t (d + 2*t + 1))

def Lemma5_1_EditsStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : G.Subgraph)
    (q : ℕ) (f₀ : V → Fin q) (M : Fin q → ℕ) (Φ : TotalColoring G q),
    (∀ c, CapacityBound F f₀ c (M c)) →
    (subEdges F).card ≤ (∑ c, M c) + localEditCount F Φ f₀ ∧
    localEditCount F Φ f₀ ≤ editCount Φ f₀

def Theorem3a_EvenPinsStmt : Prop := by
  classical
  exact ∀ d g : ℕ, Even d → 4 ≤ d → 3 ≤ g → ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI := fin
    letI := dec
    ∃ G : SimpleGraph V, Odd (Fintype.card V) ∧ G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
    ∃ (f₀ : G.Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d + 2)),
      EditDistanceEq G (d + 2) (ι ∘ f₀) (d / 2 - 2)

def Theorem3b_OddPinsStmt : Prop := by
  classical
  exact ∀ m d g h : ℕ, d = 2*m + 1 → 7 ≤ d → 3 ≤ g → Even h → 2 ≤ h →
    ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
      letI := fin
      letI := dec
      ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
      ∃ (f₀ : G.Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d + 2)),
        EditDistanceEq G (d + 2) (ι ∘ f₀) ((m - 2) * ((d - 2)*h + 2))

def Theorem3c_UniqueStmt : Prop := by
  classical
  exact (∀ k D₀ : ℕ, 3 ≤ k → ∃ d ≥ D₀, ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    letI := fin
    letI := dec
    ∃ G : SimpleGraph V, G.Connected ∧ maxDegree G = d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
    ¬HasRestrictedTotalColoring G (d + 2) k ∧
    ∀ (f₀ : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d + 2)) (Φ : TotalColoring G (d + 2)),
      d ≤ 2 * editCount Φ (ι ∘ f₀) + 27*k) ∧
    (∀ d : ℕ, Even d → 12 ≤ d →
      let G := threeCenterGraph d
      G.Connected ∧ IsRegular G d ∧ IsUniquelyKColorable G 3 ∧ IsClassTwo G ∧
        MinRestrictedTotalPaletteEq G 3 (d + 3))

open scoped Classical

/-- Each H i is the disjoint union of the bipartite inputs at one apex.
The cut edges use one factor. Meeting each component suffices for connectivity. -/
structure Joined {W V Z : Type u} [Fintype W]
    (S : SimpleGraph W) (G : SimpleGraph V) (d : ℕ)
    (root : Z → W) (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i))) where
  conn : S.Connected
  bip : S.IsBipartite
  nonempty : Nonempty Z
  distinct : Function.Injective root
  independent : ∀ i j, ¬S.Adj (root i) (root j)
  centers : ∀ y, (∀ i, y ≠ root i) → S.degree y = d
  degrees : ∀ i, S.degree (root i) + 2*(R i).card = d
  positive : ∀ i, 1 ≤ (R i).card
  regular : ∀ i, IsRegular (H i) d
  shores : ∀ i, (H i).IsBipartite
  factors : ∀ i, OneFactorization (H i) d
  label : Z → Fin d
  cuts : ∀ i, R i ⊆ (factors i).factor (label i)
  reaches : ∀ i x, ∃ y, IsPort (R i) y ∧ (H i).Reachable y x
  core : S →g G
  embed : ∀ i, apexGraph (H i) (R i) →g G
  core_inj : Function.Injective core
  embed_inj : ∀ i, Function.Injective (embed i)
  separate : ∀ i j x y, embed i x = embed j y → i = j
  glue : ∀ i, embed i none = core (root i)
  fresh : ∀ i x y, embed i (some x) ≠ core y
  vertices : ∀ v, (∃ y, core y = v) ∨ ∃ i x, embed i (some x) = v
  edges : ∀ u v, G.Adj u v →
    (∃ x y, S.Adj x y ∧ core x = u ∧ core y = v) ∨
    ∃ i x y, (apexGraph (H i) (R i)).Adj x y ∧ embed i x = u ∧ embed i y = v

def Theorem2_FullStmt : Prop := by
  classical
  exact ∀ t d g : ℕ, 1 ≤ t → 2*t + 1 ≤ d → 3 ≤ g → ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
    let _ := fin
    let _ := dec
    ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧ GirthGe G g ∧
    chiAvoid t G = d + 2*t + 1 ∧ chiOnline t G = d + 2*t + 1 ∧
    (4*t + 1 ≤ d → ProperAttainment G t (d + 2*t + 1))

def Prop4_1_JoinStmt : Prop := by
  classical
  exact ∀ {W V Z : Type u} [Fintype W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i))),
    Joined S G d root X H R → IsRegular G d ∧ G.Connected ∧ ChromaticNumberEq G 3 ∧
      IsClassTwo G ∧ ∀ t : ℕ, chiOnline t G = d + 2*t + 1

def numVertexColors {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (Φ : TotalColoring G q) : ℕ := (Finset.univ.image Φ.vColor).card

noncomputable def totalDeficit {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℕ :=
  d * Fintype.card V - 2 * Fintype.card G.edgeSet

def Prop7_1_PaletteStmt : Prop := (∀ {I J K : Type u} [Fintype I] [Fintype J] (group : J → K)
      (active : J → I → Prop) (partner : J → I → I),
    let d := Fintype.card I
    let H := Fintype.card J
    let G := centerGraph group active partner
    let L := totalDeficit G d
    Odd H → ∀ Φ : TotalColoring G (d+2),
      (3*H+1)*numVertexColors Φ + L + 2*(H-1) ≥ d) ∧
  (∀ d : ℕ, Even d → 12 ≤ d → ∀ Φ : TotalColoring (threeCenterGraph d) (d+2),
    8*numVertexColors Φ + 4 ≥ d)

/-- The two placements of the outside edges are independent of one another. -/
structure Placed {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V)
    (P : SimpleGraph V) (b c : ℕ) : Prop where
  outside : ∀ x ∈ A, ∀ y ∈ B, ¬P.Adj x y
  full : ∀ v, v ∉ A ∪ B → P.degree v = b
  placement : ∃ C D : Finset V, C.card = c ∧ D.card = c ∧
    Disjoint A C ∧ Disjoint B D ∧ (A ∪ C) ∪ (B ∪ D) = Finset.univ ∧
    P.IsBipartiteWith (↑(A ∪ C)) (↑(B ∪ D))

structure SplitInput {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V)
    (Q P R : SimpleGraph V) (d b c : ℕ) : Prop where
  left : A.card = d
  right : B.card = d
  cross : Q.IsBipartiteWith (↑A) (↑B)
  first : Placed A B P b c
  second : Placed A B R b c
  disjoint : ∀ x y, P.Adj x y → ¬R.Adj x y
  regular : ∀ v, Q.degree v + P.degree v + R.degree v = 2*b

noncomputable def edgeDegree {V : Type*} [DecidableEq V] {Q : SimpleGraph V}
    (T : Finset Q.edgeSet) (v : V) : ℕ := (T.filter (fun e => v ∈ e.val)).card

/-- T joins the first prescribed part and its complement joins the second.
All edges of Q cross both prescribed placements. -/
def SplitCompletion {V : Type u} [Fintype V] [DecidableEq V] (Q P R : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ T : Finset Q.edgeSet, ∀ v, edgeDegree T v + P.degree v = b ∧
    edgeDegree Tᶜ v + R.degree v = b

/-- Add precisely the selected cross edges to a prescribed outside part. -/
def completedPart {V : Type*} (P : SimpleGraph V) {Q : SimpleGraph V} (T : Finset Q.edgeSet) :
    SimpleGraph V where
  Adj x y := P.Adj x y ∨ ∃ e ∈ T, e.val = s(x,y)
  symm.symm _ _ h := h.imp SimpleGraph.Adj.symm (fun ⟨e,he,eq⟩ => ⟨e,he,eq.trans Sym2.eq_swap⟩)
  loopless.irrefl x h := by
    rcases h with a | ⟨e,_,eq⟩
    · exact a.ne rfl
    have he := e.property
    rw [eq] at he
    exact (Q.mem_edgeSet.mp he).ne rfl

def Lemma7_1_SplitStmt : Prop := by
  classical
  exact ∀ {V : Type u} [Fintype V] [DecidableEq V] (A B : Finset V)
    (Q P R : SimpleGraph V) (d b c : ℕ), SplitInput A B Q P R d b c →
    (∀ v ∈ A ∪ B, d + 2*c ≤ 2*Q.degree v) →
      ∃ T : Finset Q.edgeSet,
        (∀ v, edgeDegree T v + P.degree v = b ∧ edgeDegree Tᶜ v + R.degree v = b) ∧
        IsRegular (completedPart P T) b ∧ (completedPart P T).IsBipartite ∧
        IsRegular (completedPart R Tᶜ) b ∧ (completedPart R Tᶜ).IsBipartite

/-- For positive c the block length is 2c-1. The successor form also
provides a nonempty cyclic index type in the definitions. -/
abbrev sharpM (c : ℕ) := 2*(c-1)+1
abbrev SharpVertex (c : ℕ) := CenterVertices (Bool × Fin (sharpM c)) (Bool × Fin c)

def sharpShore (c : ℕ) (s : Bool) : Finset (SharpVertex c) :=
  Finset.univ.image fun i => Sum.inl (s,i)

def sharpShift {c : ℕ} (x : Fin (c-1)) : Fin (sharpM c) := ⟨x.val,by unfold sharpM; omega⟩

def sharpQ (c : ℕ) : SimpleGraph (SharpVertex c) where
  Adj
    | .inl (s,i,x),.inl (t,j,y) => s ≠ t ∧ (i = j ∨ ∃ a : Fin (c-1), x+y = sharpShift (c := c) a)
    | _,_ => False
  symm.symm u v h := by
    rcases u with ⟨s,i,x⟩ | a <;> rcases v with ⟨t,j,y⟩ | b
    · exact ⟨Ne.symm h.1,h.2.imp Eq.symm (fun ⟨k,hk⟩ => ⟨k,(add_comm _ _).trans hk⟩)⟩
    · exact h
    · exact h
    · exact h
  loopless.irrefl u := by
    rcases u with ⟨s,i,x⟩ | a
    · exact fun h => h.1 rfl
    · exact id

def sharpSide (p i : Bool) : Bool := if p then !i else i

def sharpOutside (c : ℕ) (p : Bool) : SimpleGraph (SharpVertex c) where
  Adj
    | .inl (s,i,_),.inr (j,_) | .inr (j,_),.inl (s,i,_) => i = j ∧ s = sharpSide p i
    | _,_ => False
  symm.symm u v h := by
    rcases u with ⟨s,i,x⟩ | ⟨j,y⟩ <;> rcases v with ⟨t,k,w⟩ | ⟨l,z⟩ <;> exact h
  loopless.irrefl u := by
    rcases u with ⟨s,i,x⟩ | ⟨j,y⟩ <;> exact id

def Lemma7_1_SharpnessStmt : Prop := by
  classical
  exact ∀ c : ℕ, 1 ≤ c →
    let m := 2*c-1
    let d := 2*m
    let A := sharpShore c false
    let B := sharpShore c true
    let Q := sharpQ c
    let P := sharpOutside c false
    let R := sharpOutside c true
    SplitInput A B Q P R d m c ∧
      (∀ v ∈ A ∪ B, Q.degree v = d/2 + c - 1) ∧ ¬SplitCompletion Q P R m

noncomputable def groupLoss {J K : Type*} [Fintype J] [Fintype K] (group : J → K) : ℕ :=
  ∑ k, (Finset.univ.filter (fun j => group j = k)).card / 2

def groupKind {I J K : Type*} (group : J → K) : CenterVertices I J → Bool ⊕ K
  | .inl (s,_) => .inl s
  | .inr j => .inr (group j)

def Theorem6_LowerStmt : Prop := (∀ {I J K : Type u} [Fintype I] [Fintype J] [Fintype K]
      (group : J → K) (active : J → I → Prop) (partner : J → I → I),
    let d := Fintype.card I
    let H := Fintype.card J
    let G := centerGraph group active partner
    let L := totalDeficit G d
    let M := (d-L)/2 + groupLoss group - 2*H
    Odd H →
      (∀ (name : (Bool ⊕ K) ↪ Fin (d+2)) (Φ : TotalColoring G (d+2)),
        M ≤ editCount Φ (name ∘ groupKind group)) ∧
      (IsUniquelyKColorable G (Fintype.card K+2) →
        ∀ (f : G.Coloring (Fin (Fintype.card K+2))) (ι : Fin (Fintype.card K+2) ↪ Fin (d+2))
          (Φ : TotalColoring G (d+2)), M ≤ editCount Φ (ι ∘ f))) ∧
  (∀ d : ℕ, Even d → 12 ≤ d → ∀ (f : (threeCenterGraph d).Coloring (Fin 3))
    (ι : Fin 3 ↪ Fin (d+2)) (Φ : TotalColoring (threeCenterGraph d) (d+2)),
    d/2 - 5 ≤ editCount Φ (ι ∘ f))

def portCapacity {V : Type*} [DecidableEq V] (Z : Finset V) (m : V → ℕ) (t : ℕ) (v : V) : ℕ :=
  if v ∈ Z then min t (2*t-m v) else t

def BMatching {V : Type*} [DecidableEq V] {S : SimpleGraph V}
    (Z : Finset V) (m : V → ℕ) (t : ℕ) (T : Finset S.edgeSet) : Prop :=
  ∀ v, edgeDegree T v ≤ portCapacity Z m t v

noncomputable def incidenceWeight {V : Type*} [Fintype V] [DecidableEq V] {S : SimpleGraph V}
    (Z : Finset V) (T : Finset S.edgeSet) := ∑ y ∈ Zᶜ, edgeDegree T y

noncomputable def maxWeight {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) (Z : Finset V) (m : V → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (BMatching (S := S) Z m t)).sup (incidenceWeight Z)

noncomputable def repairFormula {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) (Z : Finset V) (m : V → ℕ) (t : ℕ) : ℕ :=
  (∑ z ∈ Z, (m z - 2*t)) + t*Zᶜ.card - maxWeight S Z m t

def deletionCost {V : Type*} [Fintype V] (c₀ c : AbsenceAssignment V) : ℕ :=
  ∑ v, (c₀ v \ c v).card

def ValidRepair {V : Type*} (G : SimpleGraph V) (t q : ℕ) (c : AbsenceAssignment V) : Prop :=
  IsProperAbsence G c t ∧ (∀ v, (c v).card = t ∧ c v ⊆ Finset.range q) ∧
    HasAvoidingEdgeColoring G c q

noncomputable def repairCost {V : Type*} [Fintype V] (G : SimpleGraph V) (t q : ℕ)
    (c₀ : AbsenceAssignment V) : ℕ :=
  sInf {n | ∃ c, ValidRepair G t q c ∧ deletionCost c₀ c = n}

def TransitionMatchingStmt : Prop := by
  classical
  exact ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    (Z : Finset V) (m : V → ℕ) (d t : ℕ), S.IsBipartite →
    (∀ y ∉ Z, S.degree y = d) → (∀ z ∈ Z, S.degree z + 2*m z = d) →
    1 ≤ t → t ≤ d → d ≤ 4*t →
      (∃ T : Finset S.edgeSet, BMatching Z m t T ∧
        (∀ y ∉ Z, edgeDegree T y = t) ∧ (∀ v, edgeDegree Tᶜ v ≤ d-t)) ∧
      maxWeight S Z m t = t*Zᶜ.card ∧ repairFormula S Z m t = 0

noncomputable def nearColorings {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) (r : ℝ) : Finset (G.Coloring (Fin q)) :=
  Finset.univ.filter fun f => ∃ Φ : TotalColoring G q, (editCount Φ f : ℝ) < r

def TypicalCountStmt : Prop := by
  classical
  exact ∀ {V I : Type u} [Fintype V] [Fintype I] (G : SimpleGraph V)
    (d B : ℕ) (f₀ : G.Coloring (Fin (d+2))) (A U : I → Finset V),
    (∀ v, G.degree v ≤ d) →
    (∀ i, A i ⊆ U i) → (∀ i, (U i).card ≤ B) →
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ U i) →
    (∀ i, ∀ Φ : TotalColoring G (d+2), ∃ x ∈ A i, Φ.vColor x ≠ f₀ x) →
    let r := (Fintype.card I : ℝ) / (4*((d+2 : ℕ) : ℝ)^B)
    let Ω := (Finset.univ : Finset (G.Coloring (Fin (d+2))))
    Ω.Nonempty ∧ (∀ Φ : TotalColoring G (d+2), Fintype.card I ≤ editCount Φ f₀) ∧
      ((nearColorings G (d+2) r).card : ℝ) ≤ Real.exp (-r) * (Ω.card : ℝ)

structure RoundBlocks (t q : ℕ) (P : Fin 3 → Finset ℕ) : Prop where
  size : ∀ i, (P i).card = t
  inside : ∀ i, P i ⊆ Finset.range q
  disjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j)

structure Canonical {W V Z : Type u} [Fintype W] {S : SimpleGraph W} {G : SimpleGraph V}
    {d : ℕ} {root : Z → W} {X : Z → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : ∀ i, SimpleGraph (X i)} {R : ∀ i, Finset (Sym2 (X i))}
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V) where
  side : S.Coloring (Fin 2)
  piece : ∀ i, (H i).Coloring (Fin 2)
  centers : ∀ y, (∀ i, y ≠ root i) → c₀ (J.core y) = P (side y).castSucc
  roots : ∀ i, c₀ (J.core (root i)) = P 2
  old : ∀ i x, c₀ (J.embed i (some x)) = P (piece i x).castSucc

def Theorem4_DeletionStmt : Prop := by
  classical
  exact ∀ {W V Z : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d t : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    1 ≤ t → t ≤ d → RoundBlocks t (d+2*t) P → Canonical J P c₀ →
    ∀ c : AbsenceAssignment V, HasAvoidingEdgeColoring G c (d+2*t) →
      repairFormula S (Finset.univ.image root)
        (Function.extend root (fun i => (R i).card) (fun _ => 0)) t ≤ deletionCost c₀ c

def SpecialSelectionStmt : Prop := by
  classical
  exact ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : SimpleGraph V)
    (Z : Finset V) (m : V → ℕ) (d t : ℕ), S.IsBipartite →
    (∀ z ∈ Z, ∀ w ∈ Z, ¬S.Adj z w) →
    (∀ y ∉ Z, S.degree y = d) → (∀ z ∈ Z, S.degree z + 2*m z = d) →
    1 ≤ t → t ≤ d →
    ∃ R L : Finset S.edgeSet, (∀ e ∈ R, ∀ v ∈ e.val, v ∉ Z) ∧
      (∀ e ∈ L, ∃ z ∈ Z, z ∈ e.val) ∧
      (∀ v, edgeDegree R v ≤ t ∧ edgeDegree L v ≤ t ∧ edgeDegree (R ∪ L)ᶜ v ≤ d-t) ∧
      (∑ z ∈ Z, (m z + edgeDegree L z - 2*t)) ≤ repairFormula S Z m t

def Theorem4_RepairStmt : Prop := by
  classical
  exact ∀ {W V Z : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d t : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    1 ≤ t → t ≤ d → RoundBlocks t (d+2*t) P → ∀ C : Canonical J P c₀,
    (∀ i, ∀ e ∈ R i, ∀ a ∈ R i, ∀ x ∈ e, ∀ y ∈ a, (H i).Reachable x y → e = a) →
    let ρ := repairFormula S (Finset.univ.image root)
      (Function.extend root (fun i => (R i).card) (fun _ => 0)) t
    repairCost G t (d+2*t) c₀ = ρ ∧
      (∃ c, ValidRepair G t (d+2*t) c ∧ deletionCost c₀ c = ρ ∧
        ∀ v, c v ≠ c₀ v → (c₀ v \ c v).card = 1 ∧
          ∃ i x, J.embed i (some x) = v ∧ IsPort (R i) x ∧ C.piece i x = 0) ∧
      ∀ c, HasAvoidingEdgeColoring G c (d+2*t) → ρ ≤ deletionCost c₀ c

def TransitionExample (d t g : ℕ) : Prop := by
  classical
  exact ∃ (W V Z : Type) (fw : Fintype W) (fv : Fintype V) (fz : Fintype Z)
      (dw : DecidableEq W) (dv : DecidableEq V),
    let _ := fw
    let _ := fv
    let _ := fz
    let _ := dw
    let _ := dv
    ∃ (S : SimpleGraph W) (G : SimpleGraph V) (root : Z → W) (X : Z → Type)
      (fx : ∀ i, Fintype (X i)) (dx : ∀ i, DecidableEq (X i)),
    let _ := fx
    let _ := dx
    ∃ (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
      (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    (∀ i, ∀ e ∈ R i, ∀ a ∈ R i, ∀ x ∈ e, ∀ y ∈ a, (H i).Reachable x y → e = a) ∧
      RoundBlocks t (d+2*t) P ∧ Nonempty (Canonical J P c₀) ∧ GirthGe G g ∧
      G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧ IsClassTwo G ∧
      1 ≤ repairCost G t (d+2*t) c₀ ∧ ¬HasAvoidingEdgeColoring G c₀ (d+2*t)

def Cor5_1_TransitionStmt : Prop := by
  classical
  exact (∀ {W V Z : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Z]
    (S : SimpleGraph W) (G : SimpleGraph V) (d t : ℕ) (root : Z → W)
    (X : Z → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (H : ∀ i, SimpleGraph (X i)) (R : ∀ i, Finset (Sym2 (X i)))
    (J : Joined S G d root X H R) (P : Fin 3 → Finset ℕ) (c₀ : AbsenceAssignment V),
    1 ≤ t → t ≤ d → RoundBlocks t (d+2*t) P → Canonical J P c₀ →
    (∀ i, ∀ e ∈ R i, ∀ a ∈ R i, ∀ x ∈ e, ∀ y ∈ a, (H i).Reachable x y → e = a) →
    d ≤ 4*t → repairCost G t (d+2*t) c₀ = 0 ∧ ValidRepair G t (d+2*t) c₀) ∧
    (∀ d t g : ℕ, 1 ≤ t → 4*t < d → 3 ≤ g → TransitionExample d t g)

def Theorem5_TypicalStmt : Prop := by
  classical
  exact ∀ d g : ℕ, 5 ≤ d → 3 ≤ g →
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ N₀ : ℕ,
      ∃ (V : Type) (fin : Fintype V) (dec : DecidableEq V),
      let _ := fin
      let _ := dec
      ∃ G : SimpleGraph V, G.Connected ∧ IsRegular G d ∧ ChromaticNumberEq G 3 ∧
        IsClassTwo G ∧ GirthGe G g ∧ N₀ ≤ Fintype.card V ∧
        ∃ (f₀ : G.Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d+2)) (δ : ℕ),
          let n := (Fintype.card V : ℝ)
          let Ω := (Finset.univ : Finset (G.Coloring (Fin (d+2))))
          EditDistanceEq G (d+2) (ι ∘ f₀) δ ∧ α*n ≤ δ ∧ Ω.Nonempty ∧
          ((nearColorings G (d+2) (α*n)).card : ℝ) ≤ Real.exp (-β*n) * (Ω.card : ℝ)

def Theorem6_ThreeStmt : Prop := ∀ d : ℕ, Even d → 12 ≤ d →
    ∀ (f₀ : (threeCenterGraph d).Coloring (Fin 3)) (ι : Fin 3 ↪ Fin (d+2)),
      EditDistanceEq (threeCenterGraph d) (d+2) (ι ∘ f₀) (d/2-5) ∧
      ∃ Φ : TotalColoring (threeCenterGraph d) (d+2), editCount Φ (ι ∘ f₀) = d/2-5 ∧
        ∀ v, Φ.vColor v ≠ ι (f₀ v) → ∃ i, (threeCoordinates d).symm v = .inl (false,i)

def fourth (p : ℕ) (i : Fin p) := if i.val+1=p ∧ Even p then 1 else 0
abbrev GroupCenter (p : ℕ) := Σ i : Fin p, Fin (3+fourth p i)
abbrev groupH (p : ℕ) := Fintype.card (GroupCenter p)
def groupS (p d : ℕ) := (d-groupH p-1)/2

def groupStripe {p : ℕ} (z : GroupCenter p) : Fin 3 :=
  if h : z.2.val < 3 then ⟨_,h⟩ else 1

def startAt (d : ℕ) (w : Fin 3) := w.val*(d/3)

def offsetAt (d : ℕ) (w : Fin 3) (i : Fin d) :=
  if startAt d w ≤ i.val then i.val - startAt d w else d - startAt d w + i.val

def groupActive (p d : ℕ) (z : GroupCenter p) (i : Fin d) :=
  offsetAt d (groupStripe z) i < groupS p d

def wrap (n r : ℕ) := if r < n then r else r-n

noncomputable def groupPartner (p d : ℕ) (z : GroupCenter p) (i : Fin d) : Fin d :=
  let x := (Fintype.equivFin (GroupCenter p) z).val
  let t := offsetAt d (groupStripe z) i
  let u := wrap (groupS p d) (t+x)
  let v := wrap d (startAt d (groupStripe z)+u)
  if h : v < d then ⟨v,h⟩ else i

noncomputable def groupedGraph (p d : ℕ) :=
  centerGraph (fun z : GroupCenter p => z.1) (groupActive p d) (groupPartner p d)

noncomputable def groupedDeficit (p : ℕ) :=
  ∑ j : Fin p, (3+fourth p j)*(4+fourth p j)

def Theorem6_GroupedLowerStmt : Prop := by
  classical
  exact ∀ k d : ℕ, 3 ≤ k → 6 ∣ d →
    let p := k-2
    let H := groupH p
    let L := groupedDeficit p
    let G := groupedGraph p d
    let M := (d-L)/2 + groupLoss (fun z : GroupCenter p => z.1) - 2*H
    12*(H+1) ≤ d →
    G.Connected ∧ maxDegree G = d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
    totalDeficit G d = L ∧
      ∀ (f₀ : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)) (Φ : TotalColoring G (d+2)),
        M ≤ editCount Φ (ι ∘ f₀)

def Theorem6_SharpStmt : Prop := by
  classical
  exact Theorem6_LowerStmt.{u} ∧ Theorem6_ThreeStmt ∧ Theorem6_GroupedLowerStmt ∧
    ∀ k d : ℕ, 3 ≤ k → 6 ∣ d →
      let p := k-2
      let H := groupH p
      let L := groupedDeficit p
      let G := groupedGraph p d
      let M := (d-L)/2 + groupLoss (fun z : GroupCenter p => z.1) - 2*H
      14*(H+1) ≤ d →
      G.Connected ∧ maxDegree G = d ∧ IsUniquelyKColorable G k ∧ IsClassTwo G ∧
      totalDeficit G d = L ∧
        ∀ (f₀ : G.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)),
          EditDistanceEq G (d+2) (ι ∘ f₀) M ∧
          ∃ Φ : TotalColoring G (d+2), editCount Φ (ι ∘ f₀) = M ∧
            ∀ v, Φ.vColor v ≠ ι (f₀ v) → ∃ i, v = .inl (false,i)

def AllResultsStmt : Prop :=
  AppendixA_VizingStmt.{u} ∧ OfflineLeOnlineStmt.{u} ∧ Lemma3_1_RoundsStmt.{u} ∧
  Lemma3_2_ApexStmt.{u} ∧ Theorem1_DenseStmt ∧ Lemma4_1_AlgebraStmt ∧
  Theorem2_GirthStmt ∧ Lemma5_1_EditsStmt.{u} ∧ Theorem3a_EvenPinsStmt ∧
  Theorem3b_OddPinsStmt ∧ Theorem3c_UniqueStmt ∧
  Theorem2_FullStmt ∧
  Prop4_1_JoinStmt.{u} ∧
  Prop7_1_PaletteStmt.{u} ∧
  Lemma7_1_SplitStmt.{u} ∧
  Lemma7_1_SharpnessStmt ∧
  Theorem6_LowerStmt.{u} ∧
  TransitionMatchingStmt.{u} ∧
  TypicalCountStmt.{u} ∧
  Theorem4_DeletionStmt.{u} ∧
  SpecialSelectionStmt.{u} ∧
  Theorem4_RepairStmt.{u} ∧
  Cor5_1_TransitionStmt.{u} ∧
  Theorem5_TypicalStmt ∧
  Theorem6_ThreeStmt ∧
  Theorem6_SharpStmt.{u} ∧
  Theorem6_GroupedLowerStmt

end SchauzAbsence.SpecGate
