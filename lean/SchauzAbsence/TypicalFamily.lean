module

public import SchauzAbsence.BlockColor

@[expose] public section

namespace SchauzAbsence.TypicalFamily

open SpecGate Fibers
open scoped Classical BigOperators

variable {Y : Type} [Fintype Y] {H : SimpleGraph Y} {D d g : ℕ}

theorem order (reg : IsRegular H D) (conn : H.Connected) (hg : GirthGe H g) (hd : 2 ≤ D) :
    g ≤ Fintype.card Y := by
  classical
  by_contra! small
  have tree : H.IsTree := by
    refine ⟨conn,?_⟩
    intro v p cycle
    have h := cycle.support_nodup.length_le_card
    rw [List.length_tail,SimpleGraph.Walk.length_support] at h
    have := hg v p cycle
    omega
  have eq := H.sum_degrees_eq_twice_card_edges
  simp_rw [reg] at eq
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  have bound := Nat.mul_le_mul_left (Fintype.card Y) hd
  have := tree.card_edgeFinset
  omega

noncomputable def hood (H : SimpleGraph Y) (y : Y) := insert y (H.neighborFinset y)

private lemma mem_hood {x y : Y} : x ∈ hood H y ↔ x = y ∨ H.Adj y x := by
  simp only [hood, Finset.mem_insert, SimpleGraph.mem_neighborFinset]

private lemma card_hood_le (reg : IsRegular H D) (y : Y) : (hood H y).card ≤ D + 1 := by
  refine (Finset.card_insert_le _ _).trans ?_
  rw [H.card_neighborFinset_eq_degree, reg]

theorem packing (reg : IsRegular H D) :
    ∃ T : Finset Y, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (hood H x) (hood H y)) ∧
      Fintype.card Y ≤ T.card * ((D+1)*(D+1)) := by
  classical
  let ok (T : Finset Y) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (hood H x) (hood H y)
  let candidates := Finset.univ.filter ok
  have h : ∅ ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ok]⟩
  obtain ⟨T,hT,best⟩ := Finset.exists_max_image candidates Finset.card ⟨_,h⟩
  have dis : ok T := (Finset.mem_filter.mp hT).2
  let ball (x) := (hood H x).biUnion (hood H)
  have symm (x y : Y) (h : x ∈ hood H y) : y ∈ hood H x := by
    simp only [hood,Finset.mem_insert,SimpleGraph.mem_neighborFinset] at h ⊢
    exact h.imp Eq.symm SimpleGraph.Adj.symm
  have cover : Finset.univ ⊆ T.biUnion ball := by
    intro x _
    by_contra out
    have far (y) (hy : y ∈ T) : Disjoint (hood H y) (hood H x) := by
      apply Finset.disjoint_left.mpr
      intro v hv hx
      exact out (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_biUnion.mpr ⟨v,hv,symm _ _ hx⟩⟩)
    have fresh : x ∉ T := by
      intro hx
      exact Finset.disjoint_left.mp (far x hx) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have extra : ok (insert x T) := by
      intro a ha b hb ne
      rcases Finset.mem_insert.mp ha with rfl | h₁ <;> rcases Finset.mem_insert.mp hb with rfl | h₂
      · exact False.elim (ne rfl)
      · exact (far _ h₂).symm
      · exact far _ h₁
      · exact dis _ h₁ _ h₂ ne
    have bad := best (insert x T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,extra⟩)
    rw [Finset.card_insert_of_notMem fresh] at bad
    omega
  have ub (x) : (hood H x).card ≤ D+1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [H.card_neighborFinset_eq_degree,reg]
  have localBound (x) : (ball x).card ≤ (D+1)*(D+1) := by
    refine Finset.card_biUnion_le.trans ?_
    have step := Finset.sum_le_sum (s := hood H x) (fun y _ => ub y)
    rw [Finset.sum_const,smul_eq_mul] at step
    exact step.trans (Nat.mul_le_mul_right _ (ub x))
  refine ⟨T,dis,?_⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (s := T) (fun y _ => localBound y)))
  rwa [Finset.card_univ,Finset.sum_const,smul_eq_mul] at h

noncomputable def rate (d M K : ℕ) : ℝ := 1/((K : ℝ)*(4*((d+2 : ℕ) : ℝ)^M))

theorem scale {V I : Type} [Fintype V] [Fintype I] (G : SimpleGraph V) (M K : ℕ)
    (pos : 0 < K) (large : Fintype.card V ≤ Fintype.card I * K)
    (f : G.Coloring (Fin (d+2))) (A U : I → Finset V) (reg : IsRegular G d)
    (sub : ∀ i, A i ⊆ U i) (size : ∀ i, (U i).card ≤ M)
    (dis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (closed : ∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ U i)
    (forced : ∀ i, ∀ Φ : TotalColoring G (d+2), ∃ x ∈ A i, Φ.vColor x ≠ f x)
    (existsTotal : Nonempty (TotalColoring G (d+2))) :
    ∃ δ : ℕ, let n := (Fintype.card V : ℝ)
      let Ω := (Finset.univ : Finset (G.Coloring (Fin (d+2))))
      EditDistanceEq G (d+2) f δ ∧ rate d M K*n ≤ δ ∧ Ω.Nonempty ∧
      ((nearColorings G (d+2) (rate d M K*n)).card : ℝ) ≤ Real.exp (-(rate d M K)*n) * (Ω.card : ℝ) := by
  classical
  obtain ⟨nonempty,count,prob⟩ := Typical.typical_count G d M f A U
    (fun x => (reg x).le) sub size dis closed forced
  let n := (Fintype.card V : ℝ)
  let R := 4*((d+2 : ℕ) : ℝ)^M
  let r := (Fintype.card I : ℝ) / R
  have big : 1 ≤ R := by
    have h : 1 ≤ ((d+2 : ℕ) : ℝ)^M := one_le_pow₀ (by push_cast; linarith)
    unfold R
    linarith
  have bound : rate d M K*n ≤ r := by
    have s : n ≤ (Fintype.card I : ℝ) * K := by dsimp only [n]; exact_mod_cast large
    have u : 0 < (K : ℝ) := by exact_mod_cast pos
    have v : 0 < R := by linarith
    change 1 / ((K : ℝ)*R) * n ≤ _ / R
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_div_iff₀ (mul_pos u v) v).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right s v.le
  have le : r ≤ (Fintype.card I : ℝ) := div_le_self (by positivity) big
  let D := {a : ℕ | ∃ Φ : TotalColoring G (d+2), editCount Φ f = a}
  obtain ⟨Φ⟩ := existsTotal
  obtain ⟨T,eq⟩ := Nat.sInf_mem (s := D) ⟨_,Φ,rfl⟩
  have low : Fintype.card I ≤ sInf D := (count T).trans_eq eq
  refine ⟨sInf D,⟨⟨T,eq⟩,fun a => Nat.sInf_le (s := D) ⟨a,rfl⟩⟩,
    bound.trans (le.trans (Nat.cast_le.mpr low)),nonempty,?_⟩
  have sub' : nearColorings G (d+2) (rate d M K*n) ⊆ nearColorings G (d+2) r := by
    intro a ha
    obtain ⟨h,Ψ,hΨ⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨h,Ψ,hΨ.trans_le bound⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card sub')).trans (prob.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg bound)

theorem theorem5_typical : Theorem5_TypicalStmt := by
  classical
  intro d g hd hg
  obtain ⟨X,fin,B,D,⟨A⟩⟩ := Obstruction.blocks hd hg
  let _ : Fintype X := fin
  let M := (D+1)*Fintype.card X
  let K := ((D+1)*(D+1))*Fintype.card X
  have live : 0 < Fintype.card X := Fintype.card_pos_iff.mpr A.conn.nonempty
  have pos : 0 < K := by unfold K; positivity
  have ratePos : 0 < rate d M K := by unfold rate; positivity
  refine ⟨rate d M K,rate d M K,ratePos,ratePos,?_⟩
  intro N₀
  obtain ⟨n,H,conn,reg,⟨C⟩,high,_⟩ := HighGirthBipartite.lemma4_1 D (g+N₀) A.base (by omega)
  obtain ⟨φ,proper⟩ := BipartiteEdges.coloring H ⟨C⟩ (fun x => (reg x).le)
  let G := network φ A.port B
  have connectedG : G.Connected := Fibers.connected φ A.port conn A.conn
  have regularG : IsRegular G d := Fibers.regular φ A.port reg proper A.degree
  have girthG : GirthGe G g := Fibers.girth φ A.port
    (fun y p h => le_trans (Nat.le_add_right _ N₀) (high y p h)) A.girth
  have large : N₀ ≤ Fintype.card (Fin n × X) := by
    rw [Fintype.card_prod]
    have ord := order reg conn high A.base
    exact (show N₀ ≤ Fintype.card (Fin n) by omega).trans (Nat.le_mul_of_pos_right _ live)
  let y := Classical.choice conn.nonempty
  let emb := Fibers.copy φ A.port B y
  have cls := A.overfull emb (fun _ _ h => congrArg Prod.snd h) regularG connectedG.nonempty
  obtain ⟨c,obstruction⟩ := BlockColor.three A φ C hd
  have chrom : ChromaticNumberEq G 3 :=
    ⟨⟨c⟩,fun k lt ⟨u⟩ => A.optimal k lt ⟨u.comp emb⟩⟩
  let ι := Fin.castLEEmb (by omega : 3 ≤ d+2)
  let f : G.Coloring (Fin (d+2)) :=
    SimpleGraph.Coloring.mk (ι ∘ c) (fun h k => c.valid h (ι.injective k))
  obtain ⟨T,dis,many⟩ := packing reg
  let U (i : T) := (hood H i.val) ×ˢ (Finset.univ : Finset X)
  let S (i : T) := ({i.val} : Finset (Fin n)) ×ˢ (Finset.univ : Finset X)
  have sub (i) : S i ⊆ U i := by
    rintro ⟨z,x⟩ h
    obtain ⟨a,b⟩ := Finset.mem_product.mp h
    exact Finset.mem_product.mpr ⟨mem_hood.mpr (.inl (Finset.mem_singleton.mp a)),b⟩
  have size (i) : (U i).card ≤ M := by
    rw [show U i = (hood H i.val) ×ˢ (Finset.univ : Finset X) from rfl,Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_right _ (card_hood_le reg i.val)
  have apart (i j : T) (ne : i ≠ j) : Disjoint (U i) (U j) := by
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact Finset.disjoint_left.mp (dis i i.property j j.property (fun eq => ne (Subtype.ext eq)))
      (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hj).1
  have closed (i : T) (x) (hx : x ∈ S i) (w) (h : G.Adj x w) : w ∈ U i := by
    have eq : x.1 = i.val := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    refine Finset.mem_product.mpr ⟨mem_hood.mpr ?_,Finset.mem_univ _⟩
    rcases h with ⟨a,_⟩ | ⟨k,_⟩
    · exact .inl (a.symm.trans eq)
    · exact .inr (eq ▸ k)
  have forced (i : T) (Φ : TotalColoring G (d+2)) : ∃ x ∈ S i, Φ.vColor x ≠ f x := by
    obtain ⟨x,hx⟩ := obstruction i Φ
    exact ⟨(i.val,x),Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩,hx⟩
  have count : Fintype.card (Fin n × X) ≤ Fintype.card T * K := by
    rw [Fintype.card_prod,Fintype.card_coe]
    simpa only [K,mul_assoc] using Nat.mul_le_mul_right (Fintype.card X) many
  obtain ⟨δ,ok⟩ := scale G M K pos count f S U regularG sub size apart closed forced
    (BlockColor.total A φ C proper)
  exact ⟨Fin n × X,inferInstance,inferInstance,G,connectedG,regularG,chrom,cls,girthG,large,c,ι,δ,ok⟩

end SchauzAbsence.TypicalFamily
