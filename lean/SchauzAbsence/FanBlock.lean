module

public import SchauzAbsence.Names

@[expose] public section

namespace SchauzAbsence.FanBlock

open SpecGate EditDistance
open scoped Classical BigOperators

variable {V : Type*} {q g : ℕ}

theorem rename_one [Fintype V] {B : SimpleGraph V} (A : Names B q)
    (z : V) (a b : Fin q) (ne : a ≠ b) (deg : B.degree z + 1 < q) :
    ∃ U : Names B q, U.v z = a ∧ U.spare z b := by
  classical
  let F := A.perm (Equiv.swap (A.v z) a)
  have first : F.v z = a := Equiv.swap_apply_left _ _
  obtain ⟨c,_,hc⟩ := F.available z ∅ (by simp [deg])
  let σ := Equiv.swap c b
  have fix : σ (F.v z) = a := by
    unfold σ
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 (by rw [first]; exact ne),first]
  refine ⟨F.perm σ,fix,?_,?_⟩
  · exact fun h => ne (fix.symm.trans h)
  · intro y h eq
    exact hc.2 _ h (σ.injective (eq.trans (Equiv.swap_apply_left c b).symm))

theorem rename_two [Fintype V] {B : SimpleGraph V} (A : Names B q)
    (z : V) (a b r : Fin q) (ab : a ≠ b) (ar : a ≠ r) (br : b ≠ r)
    (deg : B.degree z + 2 < q) : ∃ U : Names B q, U.v z = a ∧ U.spare z b ∧ U.spare z r := by
  classical
  obtain ⟨F,first,hb⟩ := rename_one A z a b ab (by omega)
  obtain ⟨c,off,hc⟩ := F.available z {b} (by rw [Finset.card_singleton]; omega)
  have cb : c ≠ b := fun e => off (Finset.mem_singleton.mpr e)
  let σ := Equiv.swap c r
  have fix : σ (F.v z) = a := by
    unfold σ
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 (by rw [first]; exact ar),first]
  have fixed : σ b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm cb) br
  refine ⟨F.perm σ,fix,⟨fun h => ab (fix.symm.trans h),?_⟩,fun h => ar (fix.symm.trans h),?_⟩
  · intro y h eq
    exact hb.2 _ h (σ.injective (eq.trans fixed.symm))
  · intro y h eq
    exact hc.2 _ h (σ.injective (eq.trans (Equiv.swap_apply_left c r).symm))

abbrev Vert (V : Type*) (r : ℕ) := Option (Fin r × V)

def fan (B : SimpleGraph V) (z : V) (r : ℕ) : SimpleGraph (Vert V r) where
  Adj
    | none,none => False
    | none,some (_,x) | some (_,x),none => x = z
    | some (i,x),some (j,y) => i = j ∧ B.Adj x y
  symm.symm u v h := by
    rcases u with _ | ⟨i,x⟩ <;> rcases v with _ | ⟨j,y⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl u := by
    rcases u with _ | ⟨i,x⟩
    · exact id
    · exact fun h => h.2.ne rfl

variable (B : SimpleGraph V) (z : V) {r : ℕ}

def copy (i : Fin r) : B →g fan B z r := ⟨fun x => some (i,x),fun h => ⟨rfl,h⟩⟩

theorem inj (i : Fin r) : Function.Injective (copy B z i) :=
  fun _ _ h => congrArg Prod.snd (Option.some.inj h)

theorem connected (h : B.Connected) : (fan B z r).Connected := by
  apply DenseFamily.connected_of_reach none
  rintro (_ | ⟨i,x⟩)
  · exact SimpleGraph.Reachable.refl _
  · have hi : (fan B z r).Adj none (some (i,z)) := rfl
    exact hi.reachable.trans ((h z x).map (copy B z i))

theorem girth (h : GirthGe B g) : GirthGe (fan B z r) g := by
  classical
  let σ := Fintype.equivFinOfCardEq (Boundary.leaf_count r)
  let f : Vert V r → CenterPath.Vert V r 1
    | none => .inl 0
    | some (i,x) => .inr (σ.symm i,x)
  let map : fan B z r →g Boundary.star B z r := ⟨f,by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) adj
    · exact False.elim adj
    · exact ⟨Subsingleton.elim _ _,adj⟩
    · exact ⟨Subsingleton.elim _ _,adj⟩
    · exact ⟨congrArg σ.symm adj.1,adj.2⟩⟩
  have injective : Function.Injective map := by
    change Function.Injective f
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) eq <;> simp [f] at eq ⊢
    exact eq
  intro x w cycle
  have ok : (w.map map).IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective injective).mpr cycle
  simpa using CenterPath.girth B z h _ _ ok

theorem top [Fintype V] (r : ℕ) : (fan B z r).degree none = r := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  trans (Finset.univ.image (fun i : Fin r => some (i,z))).card
  · congr 1
    ext x
    rcases x with _ | ⟨i,x⟩ <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [fan,eq_comm]
  · rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst (Option.some.inj e)),
      Finset.card_univ,Fintype.card_fin]

theorem child [Fintype V] (i : Fin r) (x : V) :
    (fan B z r).degree (some (i,x)) = B.degree x + (if x = z then 1 else 0) := by
  classical
  let U := (B.neighborFinset x).image (copy B z i)
  have card : U.card = B.degree x := (Finset.card_image_of_injective _ (inj B z i)).trans
    (B.card_neighborFinset_eq_degree x)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  trans (if x = z then insert none U else U).card
  · congr 1
    ext w
    rcases w with _ | ⟨j,y⟩
    · rw [SimpleGraph.mem_neighborFinset]
      by_cases hx : x = z
      · simp [U, fan, hx]
      · simp only [U, hx, ↓reduceIte, Finset.mem_image, SimpleGraph.mem_neighborFinset, fan]
        exact ⟨fun h => h.elim, fun ⟨_, _, ha⟩ => (Option.some_ne_none _ ha).elim⟩
    · rw [SimpleGraph.mem_neighborFinset]
      by_cases hx : x = z
      · simp only [U, hx, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
          SimpleGraph.mem_neighborFinset, reduceCtorEq, false_or, fan]
        constructor
        · rintro ⟨rfl, h⟩; exact ⟨y, h, rfl⟩
        · rintro ⟨a, h, ha⟩
          have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ha)
          subst h1 h2; exact ⟨rfl, h⟩
      · simp only [U, hx, ↓reduceIte, Finset.mem_image, SimpleGraph.mem_neighborFinset, fan]
        constructor
        · rintro ⟨rfl, h⟩; exact ⟨y, h, rfl⟩
        · rintro ⟨a, h, ha⟩
          have ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ha)
          subst h1 h2; exact ⟨rfl, h⟩
  · split
    · rw [Finset.card_insert_of_notMem (by simp [U,copy]),card]
    · rw [card,Nat.add_zero]

def colors (C : B.Coloring (Fin 3)) (a : Fin 3) (ne : a ≠ C z) (r : ℕ) :
    (fan B z r).Coloring (Fin 3) := SimpleGraph.Coloring.mk
  (fun w => w.elim a (fun p => C p.2)) (by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact False.elim h
    · change y = z at h
      subst y
      exact ne
    · change x = z at h
      subst x
      exact Ne.symm ne
    · exact C.valid h.2)

def edge (A : Fin r → Names B q) (f : Fin r → Fin q) :
    ∀ x y, (fan B z r).Adj x y → Fin q
  | none,none,h => False.elim h
  | some (i,_),none,_ | none,some (i,_),_ => f i
  | some (i,x),some (_,y),h => (A i).e x y h.2

def combine (A : Fin r → Names B q) (a : Fin q) (f : Fin r → Fin q)
    (injective : Function.Injective f) (ok : ∀ i, a ≠ f i)
    (ne : ∀ i, a ≠ (A i).v z) (free : ∀ i, (A i).spare z (f i)) :
    Names (fan B z r) q where
  v w := w.elim a (fun p => (A p.1).v p.2)
  e := edge B z A f
  symm := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact False.elim h
    · rfl
    · rfl
    · have same : i = j := h.1
      subst j
      exact (A i).symm x y h.2
  adj := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact False.elim h
    · change y = z at h
      subst y
      exact ne _
    · change x = z at h
      subst x
      exact Ne.symm (ne _)
    · have same : i = j := h.1
      subst j
      exact (A i).adj x y h.2
  free := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact False.elim h
    · exact ok _
    · change x = z at h
      subst x
      exact (free _).1
    · exact (A i).free _ _ h.2
  star := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) (_ | ⟨l,w⟩) h k eq
    · exact False.elim h
    · exact False.elim h
    · exact False.elim k
    · change y = z at h
      change w = z at k
      subst y
      subst w
      exact congrArg (fun j => some (j,z)) (injective eq)
    · rfl
    · change x = z at h
      subst x
      exact False.elim ((free i).2 _ k.2 eq.symm)
    · change x = z at k
      subst x
      exact False.elim ((free i).2 _ h.2 eq)
    · have ij : i = j := h.1
      have il : i = l := k.1
      subst j
      subst l
      exact congrArg (fun u => some (i,u)) ((A i).star x y w h.2 k.2 eq)

end SchauzAbsence.FanBlock
