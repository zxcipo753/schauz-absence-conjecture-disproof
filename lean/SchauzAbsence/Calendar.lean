module

public import SchauzAbsence.CrossDates
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace SchauzAbsence.Calendar

open SpecGate Rows Slate Reservations CrossDates UniqueColorable.Centers
open scoped Classical BigOperators

variable {I J K R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype R]

noncomputable def rest (A : J → I → Prop) (P : R → J → Prop) (z : J) :=
  pop (A z) - (1 + pop (fun r => P r z))

structure Plan (S : System I J K) (R : Type) [Fintype R] (M b : ℕ) where
  γ : K ↪ R
  u : R → J → Prop
  v : R → J → Prop
  w : R → J → J → Prop
  sym : ∀ r i j, w r i j → w r j i
  center : ∀ i j, S.group i ≠ S.group j → ∃ r, w r i j
  idle : ∀ z, ¬u (γ (S.group z)) z ∧ ¬v (γ (S.group z)) z ∧ ∀ j, ¬w (γ (S.group z)) z j
  single : ∀ r z, (if u r z then 1 else 0) + (if v r z then 1 else 0) + pop (w r z) ≤ 1
  even : ∀ r, pop (u r) = pop (v r)
  side : J → Prop
  palette : Fintype.card R + 2*b = Fintype.card I
  small : M + Fintype.card J ≤ Fintype.card I
  centers : 3*Fintype.card J ≤ Fintype.card I
  dense : ∀ r, 2*(Fintype.card J + Fintype.card R) + pop (u r) ≤ Fintype.card I
  roomU : ∀ z, Fintype.card J + 1 + pop (fun r => u r z) ≤ pop (S.active z)
  roomV : ∀ z, Fintype.card J + 1 + pop (fun r => v r z) ≤ pop (S.active z)
  cap : ∀ z, rest S.active u z ≤ b ∧ rest S.active v z ≤ b
  balance : (∑ z, if side z then rest S.active u z else 0) + (M + Fintype.card J) =
    ∑ z, if ¬side z then rest S.active v z else 0
  space : Fintype.card I + 4*(pop side + 1) ≤ 4*b ∧
    Fintype.card I + 4*pop (fun z => ¬side z) ≤ 4*b

variable {S : System I J K} {M b : ℕ} (P : Plan S R M b)
    (A : Choices S.active P.u) (B : Choices S.active P.v)
    (T : Initial S.cross (A.occupied none) (B.occupied none) M)

abbrev Matches := Dates (fun i j => S.cross i j ∧ ¬T.e i j)
  (fun r => A.occupied (some r)) (fun r => B.occupied (some r))

theorem dates : Nonempty (Matches P A B T) := by
  have ub (i) : pop (fun z => S.active z i) ≤ Fintype.card J := Finset.card_le_univ _
  apply successive _ _ _ (Fintype.card J+1)
  · intro i
    have := (CrossDates.original S i).1
    have := ub i
    have := remain (S.cross i) (T.e i)
    have := atMostOne (T.row i)
    omega
  · intro j
    have := (CrossDates.original S j).2
    have := ub j
    have := remain (fun i => S.cross i j) (fun i => T.e i j)
    have := atMostOne (T.col j)
    omega
  · intro r
    rw [A.used,B.used,P.even]
  · intro r
    rw [A.used]
    have := P.dense r
    omega

variable (D : Matches P A B T)

def residual (i j) := (S.cross i j ∧ ¬T.e i j) ∧ ¬∃ r, D.e r i j

omit [Fintype R] in
theorem ticket_size {need : R → J → Prop} (U : Choices S.active need) (r i) :
    pop (fun z => U.ticket r z i) = if U.occupied r i then 1 else 0 :=
  (Rows.one (U.distinct r i)).trans (if_congr Iff.rfl rfl rfl)

theorem count {need : R → J → Prop} (U : Choices S.active need) (i : I)
    (Q E : I → Prop) (F : R → I → Prop)
    (degree : pop Q + pop (fun z => S.active z i) = Fintype.card I)
    (sub : ∀ j, E j → Q j)
    (later : ∀ r j, F r j → Q j ∧ ¬E j)
    (once : ∀ j r s, F r j → F s j → r = s)
    (single : ∀ r j k, F r j → F r k → j = k)
    (cover : ∀ r, (∃ j, F r j) ↔ ¬U.occupied (some r) i) :
    pop (fun j => (Q j ∧ ¬E j) ∧ ¬∃ r, F r j) + pop (fun z => U.leftOver z i) +
      (pop E + pop (fun z => U.ticket none z i)) + Fintype.card R = Fintype.card I := by
  have a : pop (fun j => Q j ∧ ¬E j) + pop E = pop Q := by
    rw [← Rows.join (p := fun j => Q j ∧ ¬E j) (q := E) (fun _ h k => h.2 k)]
    exact Rows.ext (fun j => by have := sub j; tauto)
  have c : pop (fun j => (Q j ∧ ¬E j) ∧ ¬∃ r, F r j) + pop (fun j => ∃ r, F r j) =
      pop (fun j => Q j ∧ ¬E j) := by
    rw [← Rows.join (p := fun j => (Q j ∧ ¬E j) ∧ ¬∃ r, F r j) (q := fun j => ∃ r, F r j) (fun _ h k => h.2 k)]
    apply Rows.ext
    intro j
    have : (∃ r, F r j) → Q j ∧ ¬E j := fun ⟨r,k⟩ => later r j k
    tauto
  have x : pop (fun j => ∃ r, F r j) = pop (fun r => ¬U.occupied (some r) i) :=
    (Rows.pair (M := fun j r => F r j) once single).trans (Rows.ext cover)
  have y := U.side i
  have z := Rows.compl (fun r => U.occupied (some r) i)
  have k : pop (fun r => U.occupied r i) =
      pop (fun j => U.ticket none j i) + pop (fun r => U.occupied (some r) i) := by
    rw [ticket_size,as_sum,Fintype.sum_option,as_sum]
  omega

def hit (i) := ∃ j, T.e i j

noncomputable def lossL (i) := pop (T.e i) + pop (fun j => A.ticket none j i)
noncomputable def lossR (j) := pop (fun i => T.e i j) + pop (fun z => B.ticket none z j)

theorem loss (i : I) : lossL P A B T i ≤ 1 ∧ lossR P A B T i ≤ 1 ∧
    (hit P A B T i → lossL P A B T i = 1) := by
  have f (j) (h : T.e i j) := (T.sub _ _ h).2.1
  have g (j) (h : T.e j i) := (T.sub _ _ h).2.2
  unfold lossL lossR hit
  rw [one (T.row i),one (T.col i),ticket_size,ticket_size]
  split_ifs <;> grind

theorem totalLoss : ∑ i, lossL P A B T i = M + Fintype.card J := by
  unfold lossL
  rw [Finset.sum_add_distrib]
  have x := collect T.e T.row
  rw [← commute] at x
  have y : (∑ i, pop (fun j => A.ticket none j i)) = Fintype.card J := by
    simp_rw [ticket_size]
    exact (as_sum (A.occupied none)).symm.trans A.first_used
  rw [← x,T.size,y]

theorem last :
    ∃ F : Bool × Fin b → Round I J, Covers F (residual P A B T D) A.leftOver B.leftOver ∧
      (∀ l i j, ¬(F l).w i j) ∧
      ∀ i, hit P A B T i → ∃ l, ∀ y, ¬roundEdge (F l) (.inl (false,i)) y := by
  classical
  have rows (i) : pop (residual P A B T D i) + pop (fun z => A.leftOver z i) + lossL P A B T i = 2*b := by
    have h : pop (residual P A B T D i) + pop (fun z => A.leftOver z i) + lossL P A B T i +
        Fintype.card R = Fintype.card I :=
      count A i (S.cross i) (T.e i) (fun r => D.e r i) (CrossDates.original S i).1
        (fun j k => (T.sub i j k).1) (fun r => D.sub r i)
        (fun j => D.once i j) (fun r => D.row r i) (fun r => D.left r i)
    have := P.palette
    omega
  have cols (j) : pop (fun i => residual P A B T D i j) + pop (fun z => B.leftOver z j) +
      lossR P A B T j = 2*b := by
    have h : pop (fun i => residual P A B T D i j) + pop (fun z => B.leftOver z j) +
        lossR P A B T j + Fintype.card R = Fintype.card I :=
      count B j (fun i => S.cross i j) (fun i => T.e i j) (fun r i => D.e r i j)
        (CrossDates.original S j).2 (fun i k => (T.sub i j k).1)
        (fun r i => D.sub r i j) (fun i => D.once i j) (fun r => D.col r j) (fun r => D.right r j)
    have := P.palette
    omega
  have restEq {need : R → J → Prop} (U : Choices S.active need) (z) :
      pop (U.leftOver z) = rest S.active need z := by
    have := U.count z
    unfold rest
    omega
  have cap (z) : pop (A.leftOver z) ≤ b ∧ pop (B.leftOver z) ≤ b := by
    rw [restEq,restEq]
    exact P.cap z
  have bal : (∑ z, if P.side z then pop (A.leftOver z) else 0) + (∑ i, lossL P A B T i) =
      ∑ z, if ¬P.side z then pop (B.leftOver z) else 0 := by
    simp_rw [restEq,totalLoss]
    exact P.balance
  obtain ⟨F,h,k⟩ := Slate.finish _ _ _ _ _ P.side rows cols cap bal (fun i => by
    have := loss P A B T i
    have := P.space
    omega)
  refine ⟨F,h,k,?_⟩
  intro i hi
  apply absent
  rw [h.exactLoad,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have := (loss P A B T i).2.2 hi
  have := rows i
  omega

noncomputable def early (r : R) : Round I J where
  q := D.e r
  u := A.ticket (some r)
  v := B.ticket (some r)
  w := P.w r
  sym := P.sym r
  a i := by
    rw [Rows.one (D.row r i), ticket_size]
    by_cases h : A.occupied (some r) i
    · simp [h, show ¬∃ a, D.e r i a from fun k => (D.left r i).mp k h]
    · simp [h, (D.left r i).mpr h]
  b j := by
    rw [Rows.one (D.col r j), ticket_size]
    by_cases h : B.occupied (some r) j
    · simp [h, show ¬∃ a, D.e r a j from fun k => (D.right r j).mp k h]
    · simp [h, (D.right r j).mpr h]
  c z := by
    rw [Rows.one (A.same _ z), Rows.one (B.same _ z)]
    have ha := A.request r z
    have hb := B.request r z
    have hs := P.single r z
    by_cases hu : P.u r z <;> by_cases hv : P.v r z <;> simp_all

noncomputable def first : Round I J where
  q := T.e
  u := fun _ _ => False
  v := B.ticket none
  w := fun _ _ => False
  sym := fun _ _ h => h
  a i := by
    have l := (loss P A B T i).1
    have h : pop (fun _ : J => False) = 0 := by simp [pop]
    rw [h,add_zero]
    exact (Nat.le_add_right _ _).trans l
  b j := (loss P A B T j).2.1
  c z := by
    have h : pop (fun _ : I => False) = 0 := by simp [pop]
    have k : pop (fun _ : J => False) = 0 := by simp [pop]
    rw [h,k,zero_add,add_zero]
    exact atMostOne (B.same _ _)

noncomputable def second : Round I J where
  q := fun _ _ => False
  u := A.ticket none
  v := fun _ _ => False
  w := fun _ _ => False
  sym := fun _ _ h => h
  a i := by
    have h : pop (fun _ : I => False) = 0 := by simp [pop]
    rw [h,zero_add]
    exact atMostOne (A.distinct _ _)
  b _ := by simp [pop]
  c z := by
    have h : pop (fun _ : I => False) = 0 := by simp [pop]
    have k : pop (fun _ : J => False) = 0 := by simp [pop]
    rw [h,k,add_zero,add_zero]
    exact atMostOne (A.same _ _)

abbrev Palette (R : Type) (b : ℕ) := Bool ⊕ (R ⊕ Bool × Fin b)

def pin (x : Bool ⊕ K) : Palette R b :=
  x.elim Sum.inl (fun k => .inr (.inl (P.γ k)))

theorem pin_inj : Function.Injective (pin P) := by
  rintro (a | a) (c | c) h <;> simp [pin] at h ⊢
  all_goals exact h

def base (v : CenterVertices I J) : Palette R b := pin P (groupKind S.group v)

noncomputable def schedule (F : Bool × Fin b → Round I J) : Palette R b → Round I J
  | .inl false => first P A B T
  | .inl true => second P A
  | .inr (.inl r) => early P A B T D r
  | .inr (.inr l) => F l

theorem full (F : Bool × Fin b → Round I J)
    (h : Covers F (residual P A B T D) A.leftOver B.leftOver) :
    ∀ x y, S.graph.Adj x y → ∃ l, roundEdge (schedule P A B T D F l) x y := by
  let L := schedule P A B T D F
  have q (i j) (adj : S.cross i j) : ∃ l, (L l).q i j := by
    by_cases a : T.e i j
    · exact ⟨.inl false,a⟩
    by_cases old : ∃ r, D.e r i j
    · obtain ⟨r,hr⟩ := old
      exact ⟨.inr (.inl r),hr⟩
    obtain ⟨l,k⟩ := h.q i j ⟨⟨adj,a⟩,old⟩
    exact ⟨.inr (.inr l),k⟩
  have u (z i) (adj : S.active z i) : ∃ l, (L l).u z i := by
    by_cases old : ∃ r, A.ticket r z i
    · obtain ⟨_ | r,k⟩ := old
      · exact ⟨.inl true,k⟩
      · exact ⟨.inr (.inl r),k⟩
    obtain ⟨l,k⟩ := h.u z i ⟨adj,old⟩
    exact ⟨.inr (.inr l),k⟩
  have v (z i) (adj : S.active z i) : ∃ l, (L l).v z i := by
    by_cases old : ∃ r, B.ticket r z i
    · obtain ⟨_ | r,k⟩ := old
      · exact ⟨.inl false,k⟩
      · exact ⟨.inr (.inl r),k⟩
    obtain ⟨l,k⟩ := h.v z i ⟨adj,old⟩
    exact ⟨.inr (.inr l),k⟩
  rintro (⟨s,i⟩ | z) (⟨t,j⟩ | w) adj
  · cases s <;> cases t
    · exact False.elim adj
    · exact q i j adj
    · exact q j i adj
    · exact False.elim adj
  · cases s
    · exact u w i adj
    · exact v w i adj
  · cases t
    · exact u z j adj
    · exact v z j adj
  · obtain ⟨r,hr⟩ := P.center z w adj
    exact ⟨.inr (.inl r),hr⟩

noncomputable def names (f : I → Bool × Fin b) : CenterVertices I J → Palette R b
  | .inl (false,i) => if hit P A B T i then .inr (.inr (f i)) else .inl false
  | .inl (true,_) => .inl true
  | .inr z => .inr (.inl (P.γ (S.group z)))

theorem proper (f : I → Bool × Fin b) (x y) (adj : S.graph.Adj x y) :
    names P A B T f x ≠ names P A B T f y := by
  rcases x with ⟨s,i⟩ | z <;> rcases y with ⟨t,j⟩ | w
  · cases s <;> cases t
    · exact False.elim adj
    · simp only [names]; split <;> simp
    · simp only [names]; split <;> simp
    · exact False.elim adj
  · cases s
    · simp only [names]; split <;> simp
    · simp [names]
  · cases t
    · simp only [names]; split <;> simp
    · simp [names]
  · exact fun h => adj (P.γ.injective (Sum.inl.inj (Sum.inr.inj h)))

theorem free (F : Bool × Fin b → Round I J) (f : I → Bool × Fin b)
    (spare : ∀ i, hit P A B T i → ∀ y, ¬roundEdge (F (f i)) (.inl (false,i)) y)
    (x y) : ¬roundEdge (schedule P A B T D F (names P A B T f x)) x y := by
  rcases x with ⟨s,i⟩ | z
  · cases s
    · rw [names]
      split
      · exact spare i (by assumption) _
      · rename_i no
        rcases y with ⟨t,j⟩ | w
        · cases t
          · exact id
          · exact fun h => no ⟨j,h⟩
        · exact id
    · rcases y with ⟨t,j⟩ | w
      · cases t <;> exact id
      · exact id
  · obtain ⟨u,v,w⟩ := P.idle z
    rcases y with ⟨s,i⟩ | a
    · cases s
      · exact fun h => u ((A.request _ _).mp ⟨i,h⟩)
      · exact fun h => v ((B.request _ _).mp ⟨i,h⟩)
    · exact w a

theorem realize {q : ℕ} {L : Type} (F : L → Round I J) (σ : L ↪ Fin q)
    (v : CenterVertices I J → L) (adj : ∀ x y, S.graph.Adj x y → v x ≠ v y)
    (cover : ∀ x y, S.graph.Adj x y → ∃ l, roundEdge (F l) x y)
    (safe : ∀ x y, ¬roundEdge (F (v x)) x y) :
    ∃ Φ : TotalColoring S.graph q, Φ.vColor = σ ∘ v := by
  classical
  let game (e : S.graph.edgeSet) (l : L) := ∀ x y, e.val = s(x,y) → roundEdge (F l) x y
  have assign (e) : ∃ l, game e l := by
    obtain ⟨a,ha⟩ := e
    induction a using Sym2.ind with
    | _ i j =>
      obtain ⟨l,hl⟩ := cover i j (S.graph.mem_edgeSet.mp ha)
      refine ⟨l,?_⟩
      intro x y eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hl
      · exact Slate.sym _ _ _ hl
  choose g hg using assign
  refine ⟨⟨σ ∘ v,σ ∘ g,fun h eq => adj _ _ h (σ.injective eq),?_,?_⟩,rfl⟩
  · rintro e a ne ⟨x,hx,hx'⟩ eq
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,hz⟩ := Sym2.mem_iff_exists.mp hx'
    have same : g e = g a := σ.injective eq
    have yz := Slate.single (F (g a)) x y z (same ▸ hg e x y hy) (hg a x z hz)
    exact ne (Subtype.ext (hy.trans ((congrArg (s(x,·)) yz).trans hz.symm)))
  · intro e x hx eq
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
    have same : v x = g e := σ.injective eq
    exact safe x y (same ▸ hg e x y hy)


include P in
theorem attain {k d : ℕ} (geom : Geometry S) (kcard : Fintype.card K + 2 = k)
    (size : Fintype.card I = d) (c : S.graph.Coloring (Fin k)) (ι : Fin k ↪ Fin (d+2)) :
    ∃ Φ : TotalColoring S.graph (d+2), editCount Φ (ι ∘ c) = M ∧
      ∀ v, Φ.vColor v ≠ ι (c v) → ∃ i, v = .inl (false,i) := by
  classical
  let _ : Nonempty I := ⟨geom.leftBase⟩
  obtain ⟨U⟩ := chooseSpokes S.active P.u P.roomU
  obtain ⟨V⟩ := chooseSpokes S.active P.v P.roomV
  obtain ⟨W⟩ := initial S _ _ M U.first_used V.first_used P.centers P.small
  obtain ⟨E⟩ := dates P U V W
  obtain ⟨F,hF,_,spare⟩ := last P U V W E
  have hb : 0 < b := by have := P.space.1; omega
  have each (i : I) : ∃ l, hit P U V W i → ∀ y, ¬roundEdge (F l) (.inl (false,i)) y := by
    by_cases a : hit P U V W i
    · obtain ⟨l,hl⟩ := spare i a
      exact ⟨l,fun _ => hl⟩
    exact ⟨(false,⟨0,hb⟩),fun k => False.elim (a k)⟩
  choose f hf using each
  have card : Fintype.card (Palette R b) = d+2 := by
    simp only [Palette,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin]
    have := P.palette
    omega
  let e := Fintype.equivFinOfCardEq card
  let name := (palette S geom kcard c).toEmbedding.trans ι
  obtain ⟨π,key⟩ := Equiv.Perm.exists_extending_pair (e ∘ pin P) name
    (e.injective.comp (pin_inj P)) name.injective
  let σ := (e.trans π).toEmbedding
  obtain ⟨Φ,eq⟩ := realize (S := S) (schedule P U V W E F) σ (names P U V W f)
    (proper P U V W f) (full P U V W E F hF) (free P U V W E F f hf)
  have target (x) : σ (base P x) = ι (c x) := by
    have kind : groupKind S.group x = S.kind x := by rcases x with ⟨s,i⟩ | j <;> rfl
    exact (key (groupKind S.group x)).trans (by
      rw [kind]; exact congrArg ι (rigid S geom kcard c x).symm)
  have edit (x) : Φ.vColor x ≠ ι (c x) ↔ ∃ i, hit P U V W i ∧ x = .inl (false,i) := by
    rw [eq,Function.comp_apply,← target]
    rw [σ.injective.ne_iff]
    rcases x with ⟨s,i⟩ | z
    · cases s
      · by_cases h : hit P U V W i <;> simp [names,h,base,pin,groupKind]
      · simp [names,base,pin,groupKind]
    · simp [names,base,pin,groupKind]
  refine ⟨Φ,?_,?_⟩
  · let left (i : I) : CenterVertices I J := .inl (false,i)
    have inj : Function.Injective left := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
    have set : Finset.univ.filter (fun x => Φ.vColor x ≠ (ι ∘ c) x) =
        (Finset.univ.filter (hit P U V W)).image left := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,Function.comp_apply,true_and,edit,left]
      exact exists_congr fun _ => and_congr_right (fun _ => eq_comm)
    rw [editCount,set,Finset.card_image_of_injective _ inj]
    exact W.size
  · intro v hv
    obtain ⟨i,_,hi⟩ := (edit v).mp hv
    exact ⟨i,hi⟩

end SchauzAbsence.Calendar
