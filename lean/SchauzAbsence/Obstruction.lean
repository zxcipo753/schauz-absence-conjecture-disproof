module

public import SchauzAbsence.FanBlock

@[expose] public section

namespace SchauzAbsence.Obstruction

open SpecGate GirthLobes FanBlock EditDistance
open scoped Classical BigOperators

structure Block {X : Type} [Fintype X] (B : SimpleGraph X) (D d g : ℕ) where
  base : 2 ≤ D
  port : Fin D → X
  degree : ∀ x, B.degree x + (Finset.univ.filter fun j => port j = x).card = d
  conn : B.Connected
  girth : GirthGe B g
  optimal : ∀ k, k < 3 → ¬HasVertexColoring B k
  overfull : ∀ {U : Type} [Fintype U] [DecidableEq U] {G : SimpleGraph U},
    ∀ f : B →g G, Function.Injective f → IsRegular G d → Nonempty U → IsClassTwo G
  c : B.Coloring (Fin 3)
  common : Fin 3
  flat : ∀ j, c (port j) = common
  obstruction : ∀ A : Names B (d+2), (∀ x, (A.v x).val = (c x).val) → False
  total : Names B (d+2)
  first : Fin (d+2)
  second : Fin (d+2)
  distinct : first ≠ second
  uniform : ∀ j, total.v (port j) = first
  slot : Fin D → Fin (d+2)
  spare : ∀ j, total.spare (port j) (slot j)
  unused : ∀ j, slot j ≠ second
  clash : ∀ i j, port i = port j → slot i = slot j → i = j

variable {X : Type} [Fintype X] [DecidableEq X] {L : SimpleGraph X}
    {d m N g : ℕ} {z : X} {C : L.Coloring (Fin 3)}

structure Rooted (L : SimpleGraph X) (z : X) (C : L.Coloring (Fin 3)) (d m N g : ℕ) where
  facts : LobeProperties L z d m N
  girth : GirthGe L g
  total : Names L (d+2)
  side : C z = 2
  shores : ∀ e : L.edgeSet, z ∉ e.val →
    (∃ x ∈ e.val, (C x).val = 0) ∧ (∃ y ∈ e.val, (C y).val = 1)
  enough : 2 ≤ m

variable (P : Rooted L z C d m N g)

include P in
theorem scarce (A : Names L (d+2)) (fixed : ∀ x, (A.v x).val = (C x).val)
    (r : Fin (d+2)) (hr : A.spare z r) : 3 ≤ r.val := by
  classical
  have avoid (e : L.edgeSet) (v : X) (hv : v ∈ e.val) :
      (A.total.eColor e).val ∉ DenseFamily.blockAssignment (fun x => (C x).val) 1 true v := by
    intro h
    have ne := A.total.incidence e v hv
    simp only [DenseFamily.blockAssignment,DenseFamily.absentBlock,Finset.mem_Ico] at h
    apply ne
    apply Fin.ext
    change (A.v v).val = _
    rw [fixed]
    simp at h
    omega
  by_contra! lo
  have less : r.val < 2 := by
    have ne : (A.v z).val ≠ r.val := fun h => hr.1 (Fin.ext h)
    rw [fixed,P.side] at ne
    change 2 ≠ r.val at ne
    omega
  obtain ⟨⟨e,he⟩,hz,eq⟩ := Boundary.saturated P.facts C P.side P.shores true
    (t := 1) P.enough A.total.eColor A.total.edges avoid r less (by simp)
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hz
  exact hr.2 y (L.mem_edgeSet.mp he) eq

def spoke {r : ℕ} (A : Names (fan L z r) (d+2)) (i : Fin r) :=
  A.e none (some (i,z)) rfl

omit [Fintype X] [DecidableEq X] in
theorem spoke_inj {r : ℕ} (A : Names (fan L z r) (d+2)) : Function.Injective (spoke A) := by
  intro i j eq
  exact congrArg Prod.fst (Option.some.inj (A.star none (some (i,z)) (some (j,z)) rfl rfl eq))

include P in
theorem forced {r : ℕ} (A : Names (fan L z r) (d+2))
    (fixed : ∀ i x, (A.v (some (i,x))).val = (C x).val) (i : Fin r) :
    3 ≤ (spoke A i).val := by
  let T := A.pull (copy L z i) (inj L z i)
  have free : T.spare z (spoke A i) := by
    have eq : spoke A i = A.e (some (i,z)) none rfl := (A.symm none (some (i,z)) rfl).symm
    rw [eq]
    refine ⟨A.free (some (i,z)) none rfl,?_⟩
    intro y h same
    have no := A.star (some (i,z)) (some (i,y)) none ⟨rfl,h⟩ rfl same
    contradiction
  exact scarce P T (fixed i) _ free

include P in
theorem even_block (hd : 5 ≤ d) (hdm : 2*m+2 = d) :
    Nonempty (Block (fan L z d) d d g) := by
  classical
  let f (i : Fin d) : Fin (d+2) := ⟨i.val+1,by omega⟩
  let a : Fin (d+2) := ⟨0,by omega⟩
  let b : Fin (d+2) := ⟨d+1,by omega⟩
  have ab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have af (i) : a ≠ f i := by intro e; have := congrArg Fin.val e; simp [a,f] at this
  have bf (i) : b ≠ f i := by
    intro e
    have h : d+1 = i.val+1 := congrArg Fin.val e
    omega
  have injf : Function.Injective f := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  choose U uv free other using fun i => rename_two P.total z b (f i) a (bf i)
    (Ne.symm ab) (Ne.symm (af i)) (by rw [P.facts.apex_degree]; omega)
  let A := combine L z U a f injf af (fun i => (uv i) ▸ ab) free
  let p (i : Fin d) := some (i,z)
  let c := colors L z C 0 (by rw [P.side]; decide) d
  let j : Fin d := ⟨0,by omega⟩
  refine ⟨{
    base := by omega
    port := p, degree := ?_, conn := connected L z P.facts.connected, girth := girth L z P.girth
    optimal := fun k hk ⟨F⟩ => P.facts.chromatic.2 k hk ⟨F.comp (copy L z j)⟩
    overfull := ?_, c := c, common := 2, flat := fun _ => P.side, obstruction := ?_
    total := A, first := b, second := ⟨1,by omega⟩, distinct := ?_, uniform := uv
    slot := fun _ => a, spare := ?_, unused := fun _ => by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    clash := fun _ _ h _ => congrArg Prod.fst (Option.some.inj h) }⟩
  · rintro (_ | ⟨i,x⟩)
    · rw [top]
      simp [p]
    rw [child]
    by_cases hx : x = z
    · subst x
      have hcard : ∀ (dec : DecidablePred (fun j => p j = some (i,z))),
          (@Finset.filter _ _ dec Finset.univ).card = 1 := fun _ => by
        rw [show @Finset.filter _ _ _ Finset.univ = {i} by ext; simp [p], Finset.card_singleton]
      rw [P.facts.apex_degree,ite_eq_left rfl,hcard]
      omega
    rw [P.facts.old_degree x hx,ite_eq_right hx]
    simp [p,Ne.symm hx]
  · intro V _ _ G emb inject reg live
    exact Assembly.overfull_copy (emb.comp (copy L z j)) (inject.comp (inj L z j))
      P.facts.order (by rw [P.facts.edges]; have := P.enough; omega) reg live
  · intro T fixed
    have sub : Finset.univ.image (fun i => (spoke T i).val) ⊆ Finset.Ico 3 (d+2) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ⟨forced P T (fun l x => fixed (some (l,x))) i,(spoke T i).isLt⟩
    have size := Finset.card_le_card sub
    have hinj : Function.Injective (fun i => (spoke T i).val) := Fin.val_injective.comp (spoke_inj T)
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_univ,Fintype.card_fin,Nat.card_Ico] at size
    omega
  · intro eq
    have e : d+1 = 1 := congrArg Fin.val eq
    omega
  · intro i
    refine ⟨(other i).1,?_⟩
    rintro (_ | ⟨l,y⟩) h
    · exact Ne.symm (af i)
    · exact (other i).2 y h.2

include P in
theorem private_link (hd : 5 ≤ d) (A : Names (fan L z (d-1)) (d+2))
    (fixed : ∀ i x, (A.v (some (i,x))).val = (C x).val) (r : Fin (d+2))
    (spare : A.spare none r) : r.val < 3 := by
  classical
  let T := Finset.univ.image (fun i => (spoke A i).val)
  have sub : T ⊆ Finset.Ico 3 (d+2) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ico.mpr ⟨forced P A fixed i,(spoke A i).isLt⟩
  have eq : T = Finset.Ico 3 (d+2) := by
    apply Finset.eq_of_subset_of_card_le sub
    unfold T
    have hinj : Function.Injective (fun i => (spoke A i).val) := Fin.val_injective.comp (spoke_inj A)
    rw [Nat.card_Ico,
      Finset.card_image_of_injective _ hinj,
      Finset.card_univ,Fintype.card_fin]
    omega
  by_contra! hi
  have mem : r.val ∈ T := eq ▸ Finset.mem_Ico.mpr ⟨hi,r.isLt⟩
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp mem
  exact spare.2 (some (i,z)) rfl (Fin.ext same)

include P in
theorem odd_block (hd : 5 ≤ d) (hdm : 2*m+1 = d) :
    Nonempty (Block (fan (fan L z (d-1)) none 2) (d-2) d g) := by
  classical
  let M := fan L z (d-1)
  let i₀ : Fin (d-1) := ⟨0,by omega⟩
  let f (i : Fin (d-1)) : Fin (d+2) := ⟨i.val+1,by omega⟩
  let a : Fin (d+2) := ⟨0,by omega⟩
  let b : Fin (d+2) := ⟨1,by omega⟩
  let high : Fin (d+2) := ⟨d+1,by omega⟩
  have af (i) : a ≠ f i := by intro e; have := congrArg Fin.val e; simp [a,f] at this
  have hf (i) : high ≠ f i := by
    intro e
    have h : d+1 = i.val+1 := congrArg Fin.val e
    omega
  have injf : Function.Injective f := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  choose U uv free using fun i => rename_one P.total z high (f i) (hf i)
    (by rw [P.facts.apex_degree]; omega)
  have ah : a ≠ high := by intro e; have := congrArg Fin.val e; simp [a,high] at this
  let T := combine L z U a f injf af (fun i => (uv i) ▸ ah) free
  let l (j : Fin 2) : Fin (d+2) := ⟨j.val+2,by omega⟩
  have bl (j) : b ≠ l j := by intro e; have h : 1 = j.val+2 := congrArg Fin.val e; omega
  have al (j) : a ≠ l j := by intro e; have h : 0 = j.val+2 := congrArg Fin.val e; omega
  choose W wv freeW using fun j => rename_one T none b (l j) (bl j) (by rw [top]; omega)
  have ab : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have injl : Function.Injective l := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  let A := combine M none W a l injl al (fun j => (wv j) ▸ ab) freeW
  let slot (i : Fin (d-2)) : Fin (d+2) := ⟨i.val+4,by omega⟩
  let c := colors L z C 0 (by rw [P.side]; decide) (d-1)
  let u := colors M none c 1 (by change (1 : Fin 3) ≠ 0; decide) 2
  let inc := (copy M none (0 : Fin 2)).comp (copy L z i₀)
  have injective : Function.Injective inc := (inj M none (0 : Fin 2)).comp (inj L z i₀)
  refine ⟨{
    base := by omega
    port := fun _ => none, degree := ?_
    conn := connected M none (connected L z P.facts.connected)
    girth := girth M none (girth L z P.girth)
    optimal := fun k hk ⟨F⟩ => P.facts.chromatic.2 k hk ⟨F.comp inc⟩
    overfull := ?_, c := u, common := 1, flat := fun _ => rfl, obstruction := ?_
    total := A, first := a, second := b, distinct := ab, uniform := fun _ => rfl
    slot := slot, spare := ?_, unused := ?_
    clash := fun _ _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)) }⟩
  · rintro (_ | ⟨i,_ | ⟨j,x⟩⟩)
    · rw [top]
      simp
      omega
    · rw [child,ite_eq_left rfl,top]
      simp
      omega
    · rw [child,child]
      by_cases eq : x = z
      · subst x
        rw [P.facts.apex_degree]
        simp
        omega
      simp [P.facts.old_degree _ eq,eq]
  · intro V _ _ G emb inject reg live
    exact Assembly.overfull_copy (emb.comp inc) (inject.comp injective)
      P.facts.order (by rw [P.facts.edges]; have := P.enough; omega) reg live
  · intro F fixed
    have force (j : Fin 2) : (spoke F j).val = 2 := by
      let Q := F.pull (copy M none j) (inj M none j)
      have spare : Q.spare none (spoke F j) := by
        have eq : spoke F j = F.e (some (j,none)) none rfl := (F.symm none (some (j,none)) rfl).symm
        rw [eq]
        refine ⟨F.free (some (j,none)) none rfl,?_⟩
        intro y h same
        have no := F.star (some (j,none)) (some (j,y)) none ⟨rfl,h⟩ rfl same
        contradiction
      have bound := private_link P hd Q (fun i x => fixed (some (j,some (i,x)))) _ spare
      have h₀ : 0 ≠ (spoke F j).val := by
        have eq : (Q.v none).val = 0 := fixed (some (j,none))
        exact fun h => spare.1 (Fin.ext (eq.trans h))
      have h₁ : 1 ≠ (spoke F j).val := by
        have eq : (F.v none).val = 1 := fixed none
        exact fun h => F.free none (some (j,none)) rfl (Fin.ext (eq.trans h))
      omega
    exact (by decide : (0 : Fin 2) ≠ 1) (spoke_inj F (Fin.ext ((force 0).trans (force 1).symm)))
  · intro i
    constructor
    · intro eq
      have h : 0 = i.val + 4 := congrArg Fin.val eq
      omega
    · rintro (_ | ⟨j,v⟩) h eq
      · exact False.elim h
      · have h' : j.val + 2 = i.val + 4 := congrArg Fin.val eq
        omega
  · intro i eq
    have h : i.val + 4 = 1 := congrArg Fin.val eq
    omega

theorem blocks (hd : 5 ≤ d) (hg : 3 ≤ g) :
    ∃ (V : Type) (fv : Fintype V), let _ := fv
      ∃ (B : SimpleGraph V) (D : ℕ), Nonempty (Block B D d g) := by
  classical
  obtain ⟨n,H,conn,reg,⟨K⟩,high,⟨F⟩⟩ := HighGirthBipartite.lemma4_1 d g (by omega) hg
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨a,b,he,ha,hb⟩ := colored_factor_edge conn K F j
  let k := (d-1)/2
  have big : 2 ≤ k := by unfold k; omega
  have le : 2*k ≤ d := by unfold k; omega
  let B := lobe H k a b
  let c := lobe_coloring K k a b
  let A := LobeColor.coloring F j a b K 3 le big he ha hb
  have adj := H.mem_edgeSet.mp (mem_games.mp ((F.matching j).1 he))
  let p : Rooted B none c d k (k*(F.factor j).card) g :=
    ⟨lobe_properties reg conn ⟨K⟩ F j he (by omega) le,lobe_girth adj high,
      Names.ofTotal A.total,rfl,lobe_shores K,big⟩
  by_cases even : 2*k+2 = d
  · exact ⟨_,inferInstance,_,_,even_block p hd even⟩
  exact ⟨_,inferInstance,_,_,odd_block p hd (by unfold k at even ⊢; omega)⟩

end SchauzAbsence.Obstruction
