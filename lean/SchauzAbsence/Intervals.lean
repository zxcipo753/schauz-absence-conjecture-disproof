module

public import SchauzAbsence.ThreeSharp

@[expose] public section

namespace SchauzAbsence.Intervals

open SpecGate Rows UniqueColorable UniqueColorable.Centers
open scoped Classical BigOperators

variable {p d : ℕ}

theorem number (hp : 0 < p) : groupH p = 3*p + if Even p then 1 else 0 :=
  Many.number hp

theorem odd (hp : 0 < p) : Odd (groupH p) := Many.number_odd hp

theorem start (d : ℕ) (w : Fin 3) (pos : 0 < d) : startAt d w < d := by
  fin_cases w <;> simp [startAt] <;> omega

theorem recover (i : Fin d) (w : Fin 3) :
    wrap d (startAt d w + offsetAt d w i) = i.val := by
  have := start d w (Nat.zero_lt_of_lt i.isLt)
  unfold wrap offsetAt
  split_ifs <;> omega

theorem put (w : Fin 3) (n : ℕ) (hn : n < d) : wrap d (startAt d w + n) < d := by
  have := start d w (by omega)
  unfold wrap
  split <;> omega

theorem offset (w : Fin 3) (n : ℕ) (hn : n < d) :
    offsetAt d w ⟨_,put w n hn⟩ = n := by
  have := start d w (by omega)
  unfold offsetAt
  dsimp only
  unfold wrap
  split_ifs <;> omega

theorem room (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) :
    groupH p < groupS p d ∧ groupS p d + groupH p < d ∧
    d/3 + groupH p < groupS p d := by
  have := number hp
  unfold groupS
  omega

theorem values (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d)
    (z : GroupCenter p) (i : Fin d) (hi : groupActive p d z i) :
    let x := (Fintype.equivFin (GroupCenter p) z).val
    let t := offsetAt d (groupStripe z) i
    let u := wrap (groupS p d) (t+x)
    offsetAt d (groupStripe z) (groupPartner p d z i) = u ∧ u < groupS p d ∧
      ((groupPartner p d z i).val = i.val+x ∨ (groupPartner p d z i).val+d = i.val+x ∨
       (groupPartner p d z i).val+groupS p d = i.val+x ∨
       (groupPartner p d z i).val+groupS p d = d+i.val+x) := by
  let x := (Fintype.equivFin (GroupCenter p) z).val
  let w := groupStripe z
  let t := offsetAt d w i
  let u := wrap (groupS p d) (t+x)
  have hx : x < groupH p := Fin.isLt _
  have ht : t < groupS p d := hi
  have := room hp hd
  have hu : u < groupS p d := by unfold u wrap; split <;> omega
  have hu' : u < d := by omega
  have out : groupPartner p d z i = ⟨_,put w u hu'⟩ := by
    unfold groupPartner
    dsimp only
    rw [dite_eq_left (put w u hu')]
  refine ⟨?_,hu,?_⟩
  · rw [out]
    exact offset w u hu'
  · rw [out]
    have eq := recover i w
    change wrap d (startAt d w + t) = i.val at eq
    change wrap d (startAt d w + u) = i.val+x ∨ wrap d (startAt d w + u)+d = i.val+x ∨
      wrap d (startAt d w + u)+groupS p d = i.val+x ∨ wrap d (startAt d w + u)+groupS p d = d+i.val+x
    have ws := start d w (by omega)
    unfold u
    unfold wrap at eq ⊢
    split_ifs at eq ⊢ <;> omega

noncomputable def system (p d : ℕ) (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) :
    System (Fin d) (GroupCenter p) (Fin p) where
  group := Sigma.fst
  active := groupActive p d
  partner := groupPartner p d
  permutes z := by
    apply Three.bij_on_finite
    · intro i hi
      change offsetAt d (groupStripe z) (groupPartner p d z i) < groupS p d
      rw [(values hp hd z i hi).1]
      exact (values hp hd z i hi).2.1
    · intro i hi j hj eq
      have a := (values hp hd z i hi).1
      rw [eq,(values hp hd z j hj).1] at a
      have b : offsetAt d (groupStripe z) i = offsetAt d (groupStripe z) j := by
        change offsetAt _ _ _ < groupS _ _ at hi hj
        unfold wrap at a
        split_ifs at a <;> omega
      exact Fin.ext ((recover i _).symm.trans ((congrArg (fun n => wrap d (startAt d (groupStripe z)+n)) b).trans
        (recover j _)))
  separate := by
    intro a b i ha hb eq
    have left := (values hp hd a i ha).2.2
    have right := (values hp hd b i hb).2.2
    rw [eq] at left
    have bounds := room hp hd
    have ac : (Fintype.equivFin (GroupCenter p) a).val < groupH p := Fin.isLt _
    have bc : (Fintype.equivFin (GroupCenter p) b).val < groupH p := Fin.isLt _
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    omega

theorem active_count (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) (z : GroupCenter p) :
    pop (groupActive p d z) = groupS p d := by
  classical
  have := room hp hd
  let f (i : Fin (groupS p d)) : Fin d := ⟨_,put (groupStripe z) i.val (by omega)⟩
  have val (i) : offsetAt d (groupStripe z) (f i) = i.val :=
    offset (groupStripe z) i.val (by have := i.isLt; omega)
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    rw [← val i,← val j,eq]
  have eq : Finset.univ.filter (groupActive p d z) = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,groupActive]
    constructor
    · intro h
      exact ⟨⟨_,h⟩,Fin.ext (recover i _)⟩
    · rintro ⟨j,rfl⟩
      rw [val]
      exact j.isLt
  rw [pop,eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

def atStripe (j : Fin p) (w : Fin 3) : GroupCenter p :=
  ⟨j,⟨w.val,by have := w.isLt; omega⟩⟩

theorem stripe (j : Fin p) (w : Fin 3) : groupStripe (atStripe j w) = w := by
  simp [atStripe,groupStripe,w.isLt]

theorem witness (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) (div : 6 ∣ d)
    (s t : Fin 3) :
    ∃ i j, (system p d hp hd).cross i j ∧
      offsetAt d s i < groupS p d ∧ offsetAt d s j < groupS p d ∧
      offsetAt d t i < groupS p d ∧ offsetAt d t j < groupS p d := by
  classical
  obtain ⟨k,hk⟩ := div
  have gap := (room hp hd).2.2
  have common : ∃ start : ℕ, ∀ l ≤ groupH p, ∃ i : Fin d, i.val = start+l ∧
      offsetAt d s i < groupS p d ∧ offsetAt d t i < groupS p d := by
    have startOK (w : Fin 3) : startAt d w + groupH p < d := by
      fin_cases w <;> simp only [startAt] <;> omega
    have good (a b : Fin 3) (ok : a.val = b.val ∨ a.val+1 = b.val ∨ (a.val = 2 ∧ b.val = 0))
        (l : ℕ) (hl : l ≤ groupH p) (i : Fin d) (eq : i.val = startAt d b+l) :
        offsetAt d a i < groupS p d ∧ offsetAt d b i < groupS p d := by
      have ha : offsetAt d a i = i.val - startAt d a ∧ startAt d a ≤ i.val ∨
          offsetAt d a i = d - startAt d a + i.val ∧ i.val < startAt d a := by
        unfold offsetAt
        by_cases h : startAt d a ≤ i.val
        · exact .inl ⟨ite_eq_left h, h⟩
        · exact .inr ⟨ite_eq_right h, by omega⟩
      have hb : offsetAt d b i = i.val - startAt d b ∧ startAt d b ≤ i.val ∨
          offsetAt d b i = d - startAt d b + i.val ∧ i.val < startAt d b := by
        unfold offsetAt
        by_cases h : startAt d b ≤ i.val
        · exact .inl ⟨ite_eq_left h, h⟩
        · exact .inr ⟨ite_eq_right h, by omega⟩
      fin_cases a <;> fin_cases b <;> dsimp [startAt] at ok eq ha hb ⊢ <;>
        rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;> omega
    have either : ∀ a b : Fin 3,
        (a.val = b.val ∨ a.val+1 = b.val ∨ (a.val = 2 ∧ b.val = 0)) ∨
        (b.val = a.val ∨ b.val+1 = a.val ∨ (b.val = 2 ∧ a.val = 0)) := by decide
    rcases either s t with h | h
    · refine ⟨startAt d t,fun l hl => ?_⟩
      let i : Fin d := ⟨startAt d t+l,by have := startOK t; omega⟩
      exact ⟨i,rfl,good s t h l hl i rfl⟩
    · refine ⟨startAt d s,fun l hl => ?_⟩
      let i : Fin d := ⟨startAt d s+l,by have := startOK s; omega⟩
      exact ⟨i,rfl,(good t s h l hl i rfl).symm⟩
  obtain ⟨a,choice⟩ := common
  choose v val first second using fun i : Fin (groupH p+1) => choice i.val (by omega)
  have inj : Function.Injective v := fun i j h => Fin.ext
    (Nat.add_left_cancel ((val i).symm.trans ((congrArg Fin.val h).trans (val j))))
  let S := system p d hp hd
  let i := v 0
  let lost := Finset.univ.image (fun z => S.partner z i)
  have few : lost.card ≤ groupH p := Finset.card_image_le.trans Finset.card_univ.le
  obtain ⟨j,hj,free⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := lost) (t := Finset.univ.image v)
    (by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]; omega)
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
  exact ⟨i,v l,fun ⟨z,_,eq⟩ => free (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,eq⟩),
    first 0,first l,second 0,second l⟩

theorem geometry (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) (div : 6 ∣ d) :
    Nonempty (Geometry (system p d hp hd)) := by
  classical
  let S := system p d hp hd
  have ok (k : Fin p) (w : Fin 3) (i) (h : offsetAt d w i < groupS p d) : S.active (atStripe k w) i := by
    change offsetAt d (groupStripe (atStripe k w)) i < _
    rw [stripe]
    exact h
  have together (P Q : Fin d → Prop) (h : d ≤ pop P + groupH p) (k : d ≤ pop Q + groupH p) :
      ∃ i, P i ∧ Q i := by
    by_contra! no
    have le : pop P ≤ pop (fun i => ¬Q i) := Rows.mono no
    have sum := Rows.compl Q
    rw [Fintype.card_fin] at sum
    omega
  have little (i) : pop (fun z => S.active z i) ≤ groupH p := Finset.card_le_univ _
  have row (i) : d ≤ pop (S.cross i) + groupH p := by
    have e := (CrossDates.original S i).1
    rw [Fintype.card_fin] at e
    have := little i
    omega
  have col (i) : d ≤ pop (fun j => S.cross j i) + groupH p := by
    have e := (CrossDates.original S i).2
    rw [Fintype.card_fin] at e
    have := little i
    omega
  obtain ⟨a,b,ab,ha,hb,_⟩ := witness hp hd div 0 0
  refine ⟨{
    leftBase := a, rightBase := b, baseEdge := ab
    baseCenter := fun k => atStripe k 0, baseGroup := fun _ => rfl
    baseLeft := fun k => ok k 0 a ha, baseRight := fun k => ok k 0 b hb
    cover := ?_, centerActive := ?_
    leftCommon := fun i j => together _ _ (row i) (row j)
    rightCommon := fun i j => together _ _ (col i) (col j)
    compareCenters := ?_ }⟩
  · intro i k
    have gap := (room hp hd).2.2
    obtain ⟨l,hl⟩ := div
    by_cases first : i.val < d/3
    · refine ⟨atStripe k 0,rfl,ok _ _ _ ?_⟩
      simp [offsetAt,startAt]
      omega
    by_cases second : i.val < 2*(d/3)
    · refine ⟨atStripe k 1,rfl,ok _ _ _ ?_⟩
      simp [offsetAt,startAt]
      split_ifs <;> omega
    refine ⟨atStripe k 2,rfl,ok _ _ _ ?_⟩
    simp [offsetAt,startAt]
    split_ifs <;> omega
  · intro z
    obtain ⟨i,_,_,hi,_⟩ := witness hp hd div (groupStripe z) (groupStripe z)
    exact ⟨i,hi⟩
  · intro x y eq
    obtain ⟨i,j,h,xi,xj,yi,yj⟩ := witness hp hd div (groupStripe x) (groupStripe y)
    exact Relation.ReflTransGen.single ⟨eq,i,j,h,xi,xj,yi,yj,
      fun k => ⟨atStripe k (groupStripe x),rfl,ok _ _ _ xi,ok _ _ _ xj⟩⟩

theorem members (i : Fin p) :
    pop (fun z : GroupCenter p => z.1 = i) = 3+fourth p i := by
  rw [as_sum,Fintype.sum_sigma]
  trans ∑ x : Fin p, if x = i then 3 + fourth p x else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = i <;> simp [hx]
  · simp

def ε (p : ℕ) := if Even p then 1 else 0

theorem fourth_sum (hp : 0 < p) : ∑ i : Fin p, fourth p i = ε p := by
  let l : Fin p := ⟨p-1,by omega⟩
  have iff (i : Fin p) : i.val+1 = p ↔ i = l := by
    rw [Fin.ext_iff]
    change i.val+1=p ↔ i.val = p-1
    omega
  by_cases h : Even p <;> simp [fourth,iff,h,ε]

theorem deficit (hp : 0 < p) : groupedDeficit p = 12*p + 8*ε p := by
  have val (i : Fin p) : (3+fourth p i)*(4+fourth p i) = 12 + 8*fourth p i := by
    unfold fourth
    split <;> decide
  unfold groupedDeficit
  simp_rw [val]
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ← Finset.mul_sum,fourth_sum hp,Nat.mul_comm p 12]

theorem floors (hp : 0 < p) :
    groupLoss (fun z : GroupCenter p => z.1) = p + ε p := by
  have val (i : Fin p) : pop (fun z : GroupCenter p => z.1 = i) / 2 = 1 + fourth p i := by
    rw [members]
    unfold fourth
    split <;> decide
  unfold groupLoss
  have eq : (∑ i : Fin p, pop (fun z : GroupCenter p => z.1 = i) / 2) = ∑ i, (1+fourth p i) :=
    Finset.sum_congr rfl (fun i _ => val i)
  refine eq.trans ?_
  simp [Finset.sum_add_distrib,fourth_sum hp]

theorem parity (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) (div : 6 ∣ d) :
    2*groupS p d + groupH p + 1 = d := by
  obtain ⟨k,hk⟩ := odd hp
  obtain ⟨n,hn⟩ := div
  unfold groupS
  omega

theorem totals (hp : 0 < p) (hd : 12*(groupH p+1) ≤ d) (div : 6 ∣ d) :
    totalDeficit (groupedGraph p d) d = groupedDeficit p ∧
      maxDegree (groupedGraph p d) = d ∧ IsClassTwo (groupedGraph p d) := by
  classical
  let S := system p d hp hd
  have deg (z : GroupCenter p) : S.graph.degree (center z) + (4+fourth p z.1) = d := by
    have a := Rows.compl (fun y : GroupCenter p => y.1 = z.1)
    rw [members] at a
    have e := center_degree S z
    have b : S.graph.degree (center z) = 2*pop (groupActive p d z) +
        pop (fun y : GroupCenter p => ¬y.1 = z.1) := by
      unfold pop
      convert e <;> rfl
    rw [b,active_count hp hd]
    have := parity hp hd div
    unfold groupH at this
    omega
  have maxD : maxDegree S.graph = d := by
    refine le_antisymm (S.graph.maxDegree_le_of_forall_degree_le d ?_) ?_
    · rintro (⟨s,i⟩ | z)
      · exact ((original_degree S s i).trans (Fintype.card_fin d)).le
      · exact (Nat.le_add_right _ _).trans (deg z).le
    let i : Fin d := ⟨0,by omega⟩
    exact ((original_degree S false i).trans (Fintype.card_fin d)).ge.trans (S.graph.degree_le_maxDegree _)
  have sum : ∑ z : GroupCenter p, (4+fourth p z.1) = groupedDeficit p := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,groupedDeficit]
  have balance := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => deg z)
  rw [Finset.sum_add_distrib,sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at balance
  have count := degree_sum S d (Fintype.card_fin d)
  have size : Fintype.card (CenterVertices (Fin d) (GroupCenter p)) = 2*d+groupH p := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have eq : 2*Fintype.card S.graph.edgeSet + groupedDeficit p = d*(2*d+groupH p) := by
    rw [count,Nat.add_assoc,balance]
    unfold groupH
    ring
  have small : groupedDeficit p < d := by
    rw [deficit hp]
    rw [number hp] at hd
    unfold ε
    omega
  obtain ⟨v,h⟩ := odd hp
  have ord : Fintype.card (CenterVertices (Fin d) (GroupCenter p)) = 2*(d+v)+1 := by rw [size]; omega
  have excess : d*(d+v) < Fintype.card S.graph.edgeSet := by
    rw [h] at eq
    nlinarith
  refine ⟨?_,maxD,overfull_class_two _ maxD ord excess⟩
  change d*Fintype.card (CenterVertices (Fin d) (GroupCenter p)) - 2*Fintype.card S.graph.edgeSet = _
  rw [size,← eq]
  omega

end SchauzAbsence.Intervals
