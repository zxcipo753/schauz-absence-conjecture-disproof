module

public import SchauzAbsence.EditDistance

@[expose] public section

namespace SchauzAbsence.Assembly

open SpecGate KernelOnline
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- First take a kernel on the connector. Each local offer left out of the
second stage because of a conflict can charge the selected connector edge. -/
theorem priority {E I : Type*} [Fintype E] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (L : ∀ i, SimpleGraph (X i)) (f : ∀ i, L i →g G)
    (inj : ∀ i, Function.Injective (f i))
    (apart : ∀ i j x y, f i x = f j y → i = j)
    (base : E → G.edgeSet) (D : ∀ i, LineDigraph (L i))
    (perfect : ∀ i, IsKernelPerfect (D i))
    (cover : ∀ e : G.edgeSet, (∃ a, base a = e) ∨ ∃ i b, (f i).mapEdgeSet b = e)
    (d t : ℕ) (next : E → Finset E) (small : ∀ a, (next a).card ≤ d)
    (first : ∀ T : Finset E, ∃ K : Finset E, K ⊆ T ∧
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬Meet (base a).val (base b).val) ∧
      ∀ a ∈ T, a ∉ K → ∃ b ∈ K, b ∈ next a)
    (extra : ∀ i, (L i).edgeSet → Finset E)
    (conflict : ∀ i b a, Meet ((f i).mapEdgeSet b).val (base a).val → a ∈ extra i b)
    (room : ∀ i b, (outNeighbors (D i) b).card + (extra i b).card ≤ d) :
    OnlineCompletable G (fun _ => t) (d+2*t+1) := by
  classical
  let lift (i : I) := (f i).mapEdgeSet
  let Code := E ⊕ (Σ i, (L i).edgeSet)
  let game : Code → G.edgeSet
    | .inl a => base a
    | .inr ⟨i,b⟩ => lift i b
  let targets : Code → Finset G.edgeSet
    | .inl a => (next a).image base
    | .inr ⟨i,b⟩ => (outNeighbors (D i) b).image (lift i) ∪ (extra i b).image base
  have onto (e : G.edgeSet) : ∃ c : Code, game c = e := by
    rcases cover e with ⟨a,h⟩ | ⟨i,b,h⟩
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr ⟨i,b⟩,h⟩
  choose tag decode using onto
  refine charging_deadline G (fun e => targets (tag e)) d t ?_ ?_
  · intro S
    obtain ⟨A,sub,dis,absorb⟩ := first (Finset.univ.filter (fun a => base a ∈ S))
    let offers (i : I) := Finset.univ.filter (fun b : (L i).edgeSet =>
      lift i b ∈ S ∧ ∀ a ∈ A, ¬Meet (lift i b).val (base a).val)
    choose B kernel using (fun i => perfect i (offers i))
    let M := A.image base ∪ Finset.univ.biUnion (fun i => (B i).image (lift i))
    have mem (e : G.edgeSet) :
        e ∈ M ↔ (∃ a ∈ A, base a = e) ∨ ∃ i b, b ∈ B i ∧ lift i b = e := by
      simp only [M,Finset.mem_union,Finset.mem_image,Finset.mem_biUnion,Finset.mem_univ,true_and]
    have ok (i : I) {b : (L i).edgeSet} (hb : b ∈ B i) :
        lift i b ∈ S ∧ ∀ a ∈ A, ¬Meet (lift i b).val (base a).val :=
      (Finset.mem_filter.mp ((kernel i).1 hb)).2
    have top {a : E} (ha : a ∈ A) : base a ∈ M := (mem _).mpr (.inl ⟨a,ha,rfl⟩)
    have bottom (i : I) {b : (L i).edgeSet} (hb : b ∈ B i) : lift i b ∈ M :=
      (mem _).mpr (.inr ⟨i,b,hb,rfl⟩)
    refine ⟨M,?_,?_,?_⟩
    · intro e he
      rcases (mem e).mp he with ⟨a,h,rfl⟩ | ⟨i,b,h,rfl⟩
      · exact (Finset.mem_filter.mp (sub h)).2
      · exact (ok i h).1
    · intro e he g hg ne meet
      rcases (mem e).mp he with ⟨a,ha,rfl⟩ | ⟨i,b,hb,rfl⟩ <;>
        rcases (mem g).mp hg with ⟨a',ha',rfl⟩ | ⟨j,b',hb',rfl⟩
      · exact dis a ha a' ha' (fun eq => ne (congrArg base eq)) meet
      · obtain ⟨v,h,k⟩ := meet
        exact (ok j hb').2 a ha ⟨v,k,h⟩
      · exact (ok i hb).2 a' ha' meet
      · obtain ⟨v,h,k⟩ := meet
        obtain ⟨x,hx,ex⟩ := Sym2.mem_map.mp h
        obtain ⟨y,hy,ey⟩ := Sym2.mem_map.mp k
        have same := apart i j x y (ex.trans ey.symm)
        subst j
        have eq := inj i (ex.trans ey.symm)
        subst y
        have diff : b ≠ b' := fun h => ne (congrArg (lift i) h)
        have adj : (L i).lineGraph.Adj b b' :=
          SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨diff,x,hx,hy⟩
        rcases (D i).oriented adj with h | h
        · exact (kernel i).2.1 b hb b' hb' h
        · exact (kernel i).2.1 b' hb' b hb h
    · intro e he hn
      suffices step : ∀ c : Code, game c ∈ S → game c ∉ M → ∃ g ∈ M, g ∈ targets c by
        exact step (tag e) ((decode e).symm ▸ he) ((decode e).symm ▸ hn)
      rintro (a | ⟨i,b⟩) offered missed
      · obtain ⟨a',ha',h⟩ := absorb a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,offered⟩)
          (fun ha => missed (top ha))
        exact ⟨base a',top ha',Finset.mem_image_of_mem base h⟩
      · by_cases free : ∀ a ∈ A, ¬Meet (lift i b).val (base a).val
        · have hb : b ∈ offers i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,offered,free⟩
          obtain ⟨b',hb',arr⟩ := (kernel i).2.2 b hb (fun h => missed (bottom i h))
          exact ⟨lift i b',bottom i hb',Finset.mem_union_left _
            (Finset.mem_image_of_mem (lift i) ((mem_outNeighbors _ _ _).mpr arr))⟩
        · push Not at free
          obtain ⟨a,ha,h⟩ := free
          exact ⟨base a,top ha,Finset.mem_union_right _
            (Finset.mem_image_of_mem base (conflict i b a h))⟩
  · intro e
    rcases tag e with a | ⟨i,b⟩
    · exact Finset.card_image_le.trans (small a)
    · exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (room i b))

/-- The adversary may spend every remaining absence at either endpoint of
one unplayed game, using the two budgets on disjoint rounds. -/
theorem last_game {q : ℕ} {b : V → ℕ} (win : OnlineCompletable G b q)
    {x y : V} (adj : G.Adj x y) : b x + b y < q := by
  let c (v : V) := if v = x then Finset.range (b x) else
    if v = y then Finset.Ico (b x) (b x+b y) else ∅
  have legal (v : V) : (c v).card ≤ b v := by
    unfold c
    split_ifs with h k
    · simp [h]
    · simp [k]
    · simp
  obtain ⟨φ,_,avoid⟩ := avoiding_of_online win c legal
  let e : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr adj⟩
  have l := avoid e x (Sym2.mem_mk_left _ _)
  have r := avoid e y (Sym2.mem_mk_right _ _)
  simp [c,Ne.symm adj.ne] at l r
  have := (φ e).isLt
  omega

theorem early_rounds (t q : ℕ) (win : OnlineCompletable G (fun _ => t) q) :
    HasEdgeColoring G (q-2*t) := by
  induction q generalizing G with
  | zero =>
    obtain ⟨φ,h,_⟩ := avoiding_of_online win (fun _ => ∅) (fun _ => by simp)
    rw [Nat.zero_sub]
    exact ⟨φ,h⟩
  | succ q ih =>
    by_cases small : q+1 ≤ 2*t
    · have empty (e : G.edgeSet) : False := by
        obtain ⟨e,he⟩ := e
        induction e using Sym2.ind with
        | _ x y =>
          have h : t + t < q+1 := last_game win (G.mem_edgeSet.mp he)
          omega
      exact ⟨fun e => (empty e).elim,fun e => (empty e).elim⟩
    rw [show q+1-2*t = q-2*t+1 by omega]
    obtain ⟨M,legal,rest⟩ := win ∅ (fun v hv => False.elim (Finset.notMem_empty _ hv))
    have fixed : spend (fun _ : V => t) ∅ = fun _ => t := by ext; simp [spend]
    rw [fixed] at rest
    obtain ⟨φ,hφ⟩ := ih rest
    let after (e : G.edgeSet) (h : e.val ∉ M) : (deleteEdges G M).edgeSet :=
      ⟨e.val,by rw [deleteEdges,SimpleGraph.edgeSet_deleteEdges]; exact ⟨e.property,h⟩⟩
    let ψ (e : G.edgeSet) : Fin (q-2*t+1) :=
      if h : e.val ∈ M then Fin.last _ else (φ (after e h)).castSucc
    refine ⟨ψ,?_⟩
    intro e f ne meet eq
    by_cases he : e.val ∈ M <;> by_cases hf : f.val ∈ M
    · exact legal.2.2 _ he _ hf (fun h => ne (Subtype.ext h)) meet
    · simp only [ψ,dite_eq_left he,dite_eq_right hf] at eq
      exact (φ (after f hf)).castSucc_ne_last eq.symm
    · simp only [ψ,dite_eq_right he,dite_eq_left hf] at eq
      exact (φ (after e he)).castSucc_ne_last eq
    · simp only [ψ,dite_eq_right he,dite_eq_right hf] at eq
      exact hφ _ _ (fun h => ne (Subtype.ext (congrArg (Subtype.val : (deleteEdges G M).edgeSet → Sym2 V) h))) meet
        (Fin.castSucc_injective _ eq)

theorem lower_online (t : ℕ) (positive : 0 < chromaticIndex G) :
    chromaticIndex G + 2*t ≤ chiOnline t G := by
  have win : OnlineCompletable G (fun _ => t) (chiOnline t G) :=
    Nat.sInf_mem (s := {q | OnlineCompletable G (fun _ => t) q}) (feasible G t)
  have h := Nat.sInf_le (s := {r | HasEdgeColoring G r}) (early_rounds t _ win)
  change chromaticIndex G ≤ chiOnline t G - 2*t at h
  omega

theorem overfull_copy {X : Type*} [Fintype X] [DecidableEq X] {L : SimpleGraph X}
    (f : L →g G) (inj : Function.Injective f) {d N : ℕ}
    (order : Fintype.card X = 2*N+1) (edges : d*N < Fintype.card L.edgeSet)
    (reg : IsRegular G d) (nonempty : Nonempty V) : IsClassTwo G := by
  classical
  have mx : maxDegree G = d := SimpleGraph.IsRegularOfDegree.maxDegree_eq G reg
  have up := Vizing.appendixA G
  obtain ⟨φ,hφ⟩ : HasEdgeColoring G (chromaticIndex G) :=
    Nat.sInf_mem (s := {r | HasEdgeColoring G r}) ⟨_,Vizing.edgeColoring G⟩
  have proper : IsProperEdgeColoring L _ (φ ∘ f.mapEdgeSet) := by
    rintro e k ne ⟨v,a,b⟩
    exact hφ _ _ (fun h => ne (SimpleGraph.Hom.mapEdgeSet.injective f inj h))
      ⟨f v,Sym2.mem_map.mpr ⟨v,a,rfl⟩,Sym2.mem_map.mpr ⟨v,b,rfl⟩⟩
  have count := DenseFamily.edge_count_le_palette_mul Finset.univ _ proper order.le
  rw [Finset.card_univ] at count
  have low : d < chromaticIndex G := by
    by_contra! h
    exact edges.not_ge (count.trans (Nat.mul_le_mul_right N h))
  change chromaticIndex G = maxDegree G + 1
  omega

end SchauzAbsence.Assembly
