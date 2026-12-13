module

public import SchauzAbsence.Obstruction

@[expose] public section

namespace SchauzAbsence.BlockColor

open SpecGate Obstruction Fibers
open scoped Classical BigOperators

variable {X Y : Type} [Fintype X] {H : SimpleGraph Y} {B : SimpleGraph X} {D d g : ℕ}
    (A : Block B D d g) (φ : H.edgeSet → Fin D) (C : H.Coloring (Fin 2))

def flip {q : ℕ} (a b : Fin q) (j : Fin 2) : Equiv.Perm (Fin q) :=
  if j = 0 then Equiv.refl _ else Equiv.swap a b

theorem flips {q : ℕ} {a b : Fin q} {i j : Fin 2} (ab : a ≠ b) (ne : i ≠ j) :
    flip a b i a ≠ flip a b j a := by
  have two : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) := by decide
  rcases two i j ne with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · simpa only [flip,ite_eq_left hi,ite_eq_right hj,Equiv.refl_apply,Equiv.swap_apply_left] using ab
  · simpa only [flip,ite_eq_right hi,ite_eq_left hj,Equiv.refl_apply,Equiv.swap_apply_left] using Ne.symm ab

def localNames (y : Y) :=
  A.total.perm (flip A.first A.second (C y))

theorem free (y : Y) (i : Fin D) : (localNames A C y).spare (A.port i) (A.slot i) := by
  let σ := flip A.first A.second (C y)
  have fix : σ (A.slot i) = A.slot i := by
    have h := (A.spare i).1
    rw [A.uniform] at h
    unfold σ flip
    split
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (A.unused i)
  exact ⟨fun e => (A.spare i).1 (σ.injective (e.trans fix.symm)),
    fun x h e => (A.spare i).2 x h (σ.injective (e.trans fix.symm))⟩

abbrev G := network φ A.port B

theorem inside {u v : Y × X} (h : (G A φ).Adj u v) (eq : u.1 = v.1) : B.Adj u.2 v.2 :=
  (h.resolve_right (fun ⟨a,_⟩ => a.ne eq)).2

theorem outside {u v : Y × X} (h : (G A φ).Adj u v) (ne : u.1 ≠ v.1) : cross φ A.port u v :=
  h.resolve_left (fun a => ne a.1)

noncomputable def color (u v : Y × X) (h : (G A φ).Adj u v) : Fin (d+2) :=
  if e : u.1 = v.1 then (localNames A C u.1).e u.2 v.2 (inside A φ h e)
  else A.slot (φ ⟨s(u.1,v.1),H.mem_edgeSet.mpr (outside A φ h e).choose⟩)

theorem internal {u v : Y × X} (h : (G A φ).Adj u v) (e : u.1 = v.1) :
    color A φ C u v h = (localNames A C u.1).e u.2 v.2 (inside A φ h e) := by
  rw [color,dite_eq_left e]

theorem external_color {u v : Y × X} (h : (G A φ).Adj u v) (a : H.Adj u.1 v.1) :
    color A φ C u v h = A.slot (φ ⟨s(u.1,v.1),H.mem_edgeSet.mpr a⟩) := by
  rw [color,dite_eq_right a.ne]

theorem mix {u v w : Y × X} (h : (G A φ).Adj u v) (k : (G A φ).Adj u w)
    (e : u.1 = v.1) (ne : u.1 ≠ w.1) : color A φ C u v h ≠ color A φ C u w k := by
  obtain ⟨a,x,_⟩ := outside A φ k ne
  rw [internal A φ C h e,external_color A φ C k a]
  have hf := free A C u.1 (φ ⟨s(u.1,w.1),H.mem_edgeSet.mpr a⟩)
  rw [← x] at hf
  exact hf.2 v.2 (inside A φ h e)

include C in
theorem total (proper : IsProperEdgeColoring H D φ) :
    Nonempty (TotalColoring (G A φ) (d+2)) := by
  classical
  refine ⟨Names.total {
    v := fun x => (localNames A C x.1).v x.2
    e := color A φ C
    symm := ?_, adj := ?_, free := ?_, star := ?_ }⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    by_cases eq : a = b
    · subst b
      rw [internal A φ C h.symm rfl,internal A φ C h rfl]
      exact (localNames A C a).symm x y (inside A φ h rfl)
    obtain ⟨u,_,_⟩ := outside A φ h eq
    rw [external_color A φ C h.symm u.symm,external_color A φ C h u]
    exact congrArg (A.slot ∘ φ) (Subtype.ext Sym2.eq_swap)
  · rintro ⟨a,x⟩ ⟨b,y⟩ (⟨e,h⟩ | ⟨h,l,r⟩)
    · change a = b at e
      subst b
      exact (localNames A C a).adj _ _ h
    · change flip A.first A.second (C a) (A.total.v x) ≠ flip A.first A.second (C b) (A.total.v y)
      change x = _ at l
      change y = _ at r
      rw [l,r,A.uniform]
      exact flips A.distinct (C.valid h)
  · intro u v h
    by_cases e : u.1 = v.1
    · rw [internal A φ C h e]
      exact (localNames A C u.1).free _ _ (inside A φ h e)
    obtain ⟨a,x,_⟩ := outside A φ h e
    rw [external_color A φ C h a,x]
    exact (free A C _ _).1
  · intro u v w h k eq
    by_cases a : u.1 = v.1 <;> by_cases b : u.1 = w.1
    · rw [internal A φ C h a,internal A φ C k b] at eq
      exact Prod.ext (a.symm.trans b) ((localNames A C u.1).star _ _ _ (inside A φ h a) (inside A φ k b) eq)
    · exact False.elim (mix A φ C h k a b eq)
    · exact False.elim (mix A φ C k h b a eq.symm)
    obtain ⟨l,left,right⟩ := outside A φ h a
    obtain ⟨r,left',right'⟩ := outside A φ k b
    rw [external_color A φ C h l,external_color A φ C k r] at eq
    have label := A.clash _ _ (left.symm.trans left') eq
    have pair : s(u.1,v.1) = s(u.1,w.1) := by
      by_contra diff
      exact proper _ _ (fun he => diff (congrArg Subtype.val he))
        ⟨u.1,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ label
    have fst : v.1 = w.1 := by rcases Sym2.eq_iff.mp pair with he | he <;> grind
    exact Prod.ext fst ((right.trans left.symm).trans (left'.trans right'.symm))

include C in
theorem three (hd : 5 ≤ d) :
    ∃ f : (G A φ).Coloring (Fin 3), ∀ y : Y, ∀ Φ : TotalColoring (G A φ) (d+2),
      ∃ x : X, Φ.vColor (y,x) ≠ Fin.castLEEmb (by omega : 3 ≤ d+2) (f (y,x)) := by
  obtain ⟨b,ne⟩ : ∃ b : Fin 3, A.common ≠ b := exists_ne _ |>.imp fun _ h => Ne.symm h
  let f (u : Y × X) := flip A.common b (C u.1) (A.c u.2)
  have adj {u v} (h : (G A φ).Adj u v) : f u ≠ f v := by
    unfold f
    rcases h with ⟨eq,k⟩ | ⟨k,l,r⟩
    · rw [← eq]
      exact fun bad => A.c.valid k ((flip _ _ _).injective bad)
    · rw [l,r,A.flat]
      exact flips ne (C.valid k)
  refine ⟨SimpleGraph.Coloring.mk f adj,?_⟩
  intro y Φ
  by_contra! fixed
  let ι := Fin.castLEEmb (by omega : 3 ≤ d+2)
  let σ := flip (ι A.common) (ι b) (C y)
  let T := (Names.ofTotal Φ).pull (Fibers.copy φ A.port B y) (fun _ _ e => congrArg Prod.snd e)
  refine A.obstruction (T.perm σ.symm) ?_
  intro x
  have same : Φ.vColor (y,x) = σ (ι (A.c x)) := by
    have eq : Φ.vColor (y,x) = ι (flip A.common b (C y) (A.c x)) := fixed x
    rw [eq]
    unfold σ flip
    split
    · rfl
    · simp [Equiv.swap_apply_def,ι.injective.eq_iff,apply_ite ι]
  change (σ.symm (Φ.vColor (y,x))).val = (ι (A.c x)).val
  rw [same,Equiv.symm_apply_apply]

end SchauzAbsence.BlockColor
