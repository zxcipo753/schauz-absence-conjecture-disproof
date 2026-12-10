module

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

def AllResultsStmt : Prop :=
  AppendixA_VizingStmt.{u} ∧ OfflineLeOnlineStmt.{u} ∧ Lemma3_1_RoundsStmt.{u} ∧
  Lemma3_2_ApexStmt.{u} ∧ Theorem1_DenseStmt ∧ Lemma4_1_AlgebraStmt ∧
  Theorem2_GirthStmt ∧ Lemma5_1_EditsStmt.{u} ∧ Theorem3a_EvenPinsStmt ∧
  Theorem3b_OddPinsStmt ∧ Theorem3c_UniqueStmt

end SchauzAbsence.SpecGate
