import Conjectures.MubayiInitialInterval.Transfer

/-!
# The five-uniform graph

The edges join a triple of core vertices to a pair of the second vertex set. The core carries
Gu's two cubics, with pivots `a_i` and `b_i`. Above each of the selected triples
`a_j b_{j+1} c` two vertices of the complete bipartite graph of pairs change sides.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open Erdos1075UniformityFour (Pg)

namespace MubayiInitialInterval

/-! ## Building blocks -/

section blocks
variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- All triples consisting of a pivot, a vertex of `P i` and a vertex of `Q i`. -/
def pivotG (s : Finset ι) (piv : ι → V) (P Q : ι → Finset V) : Finset (Finset V) :=
  (s.sigma fun i => P i ×ˢ Q i).image fun x => {piv x.1, x.2.1, x.2.2}

/-- The conditions which make the triples of `pivotG` distinct. -/
structure PivotOK (piv : ι → V) (P Q : ι → Finset V) : Prop where
  inj : Function.Injective piv
  disj : ∀ i, Disjoint (P i) (Q i)
  notP : ∀ i j, piv i ∉ P j
  notQ : ∀ i j, piv i ∉ Q j

theorem PivotOK.ne {piv : ι → V} {P Q : ι → Finset V} (h : PivotOK piv P Q) {i : ι} {p q : V}
    (hp : p ∈ P i) (hq : q ∈ Q i) : piv i ≠ p ∧ piv i ≠ q ∧ p ≠ q :=
  ⟨fun e => h.notP i i (e ▸ hp), fun e => h.notQ i i (e ▸ hq),
    fun e => disjoint_left.1 (h.disj i) hp (e ▸ hq)⟩

theorem pivotG_unif {s : Finset ι} {piv : ι → V} {P Q : ι → Finset V} (h : PivotOK piv P Q) :
    Unif 3 (pivotG s piv P Q) := by
  intro e he
  obtain ⟨⟨i, p, q⟩, hx, rfl⟩ := mem_image.1 he
  simp only [mem_sigma, mem_product] at hx
  obtain ⟨h1, h2, h3⟩ := h.ne hx.2.1 hx.2.2
  exact card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩

theorem Pg_pivotG {s : Finset ι} {piv : ι → V} {P Q : ι → Finset V} (h : PivotOK piv P Q)
    (w : V → ℝ) :
    Pg (pivotG s piv P Q) w = ∑ i ∈ s, w (piv i) * (∑ p ∈ P i, w p) * ∑ q ∈ Q i, w q := by
  unfold Pg pivotG
  rw [sum_image, sum_sigma]
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, sum_mul_sum, ← sum_product', mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := h.ne (mem_product.1 hx).1 (mem_product.1 hx).2
    rw [prod_insert (by simp [h1, h2]), prod_insert (by simpa using h3), prod_singleton]
  · rintro ⟨i, p, q⟩ hx ⟨j, p', q'⟩ hy e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product] at hx hy
    simp only at e
    have hi : piv i ∈ ({piv j, p', q'} : Finset V) := by rw [← e]; simp
    have hij : i = j := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with hi | hi | hi
      · exact h.inj hi
      · exact absurd (hi ▸ hy.2.1) (h.notP i j)
      · exact absurd (hi ▸ hy.2.2) (h.notQ i j)
    subst hij
    obtain ⟨h1, h2, h3⟩ := h.ne hx.2.1 hx.2.2
    have hp : p ∈ ({piv i, p', q'} : Finset V) := by rw [← e]; simp
    have hq : q ∈ ({piv i, p', q'} : Finset V) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at hp hq
    have hpp : p = p' := by
      rcases hp with hp | hp | hp
      · exact absurd hp.symm h1
      · exact hp
      · exact absurd (hp ▸ hy.2.2) (disjoint_left.1 (h.disj i) hx.2.1)
    have hqq : q = q' := by
      rcases hq with hq | hq | hq
      · exact absurd hq.symm h2
      · exact absurd hx.2.2 (disjoint_left.1 (h.disj i) (hq ▸ hy.2.1))
      · exact hq
    rw [hpp, hqq]

/-- The complete bipartite graph between two vertex sets. -/
def bip (P Q : Finset V) : Finset (Finset V) := (P ×ˢ Q).image fun x => {x.1, x.2}

theorem bip_unif {P Q : Finset V} (h : Disjoint P Q) : Unif 2 (bip P Q) := by
  intro e he
  obtain ⟨⟨p, q⟩, hx, rfl⟩ := mem_image.1 he
  rw [mem_product] at hx
  exact card_pair fun e => disjoint_left.1 h hx.1 (e ▸ hx.2)

theorem Pg_bip {P Q : Finset V} (h : Disjoint P Q) (w : V → ℝ) :
    Pg (bip P Q) w = (∑ p ∈ P, w p) * ∑ q ∈ Q, w q := by
  unfold Pg bip
  rw [sum_image, sum_mul_sum, ← sum_product']
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_product] at hx
    exact prod_pair fun e => disjoint_left.1 h hx.1 (e ▸ hx.2)
  · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy e
    simp only [mem_coe, mem_product] at hx hy
    simp only at e
    have hp : p ∈ ({p', q'} : Finset V) := by rw [← e]; simp
    have hq : q ∈ ({p', q'} : Finset V) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at hp hq
    have hpp : p = p' := by
      rcases hp with hp | hp
      · exact hp
      · exact absurd (hp ▸ hy.2) (disjoint_left.1 h hx.1)
    have hqq : q = q' := by
      rcases hq with hq | hq
      · exact absurd hx.2 (disjoint_left.1 h (hq ▸ hy.1))
      · exact hq
    rw [hpp, hqq]

end blocks

section join
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Each triple `t` is joined to all pairs of `N t`. -/
def joinG (T : Finset (Finset A)) (N : Finset A → Finset (Finset B)) :
    Finset (Finset (A ⊕ B)) := (T.sigma N).image fun x => x.1.disjSum x.2

theorem joinG_unif {k l : ℕ} {T : Finset (Finset A)} {N : Finset A → Finset (Finset B)}
    (hT : Unif k T) (hN : ∀ t ∈ T, Unif l (N t)) : Unif (k + l) (joinG T N) := by
  intro e he
  obtain ⟨⟨t, p⟩, hx, rfl⟩ := mem_image.1 he
  rw [mem_sigma] at hx
  rw [card_disjSum, hT t hx.1, hN t hx.1 p hx.2]

theorem Pg_joinG (T : Finset (Finset A)) (N : Finset A → Finset (Finset B)) (w : A ⊕ B → ℝ) :
    Pg (joinG T N) w
      = ∑ t ∈ T, (∏ v ∈ t, w (Sum.inl v)) * Pg (N t) fun v => w (Sum.inr v) := by
  unfold Pg joinG
  rw [sum_image, sum_sigma]
  · refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun p _ => prod_disjSum _ _ _
  · rintro ⟨t, p⟩ _ ⟨t', p'⟩ _ e
    simp only at e
    have h1 := congrArg Finset.toLeft e
    have h2 := congrArg Finset.toRight e
    simp only [toLeft_disjSum, toRight_disjSum] at h1 h2
    rw [h1, h2]

end join

theorem sum_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    (∑ k, if k = i then 0 else f k) = (∑ k, f k) - f i := by
  have : ∀ k, (if k = i then 0 else f k) = f k - if k = i then f k else 0 := by
    intro k; split_ifs <;> simp
  simp [this, sum_sub_distrib]

theorem Pg_map {V W : Type*} (f : V ↪ W) (E : Finset (Finset V)) (w : W → ℝ) :
    Pg (E.map (mapEmbedding f).toEmbedding) w = Pg E fun v => w (f v) := by
  unfold Pg
  rw [sum_map]
  exact sum_congr rfl fun e _ => by simp [mapEmbedding_apply, prod_map]

/-! ## Vertices -/

/-- The core: `c`, the two lists `a`, `b`, and the component vertices. -/
abbrev Core (n : ℕ) (Y : Type) := Option (Fin n ⊕ Fin n ⊕ Y)

/-- The second set: `w₀`, `w₁`, `v` and the list `u`. -/
abbrev Sec (J : Type) := Fin 3 ⊕ J

section construction
variable {n : ℕ} {Y J : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

abbrev vc : Core n Y := none
abbrev va (i : Fin n) : Core n Y := some (.inl i)
abbrev vb (i : Fin n) : Core n Y := some (.inr (.inl i))
abbrev vy (t : Y) : Core n Y := some (.inr (.inr t))

/-- The embedding of the component vertices. -/
def yEmb : Y ↪ Core n Y := ⟨vy, fun a b h => by simpa using h⟩

/-- The side `{c, b_i}` of the first cubic. -/
def P1 (i : Fin n) : Finset (Core n Y) := {vc, vb i}
/-- The other side of the first cubic. -/
def Q1 (i : Fin n) : Finset (Core n Y) := univ.filter fun v => (match v with
  | some (.inr (.inl k)) => decide (k ≠ i)
  | some (.inr (.inr _)) => true
  | _ => false : Bool)
/-- The side `{c, a_{i+1}}` of the second cubic, where `g` is the cyclic successor. -/
def P2 (g : Fin n → Fin n) (i : Fin n) : Finset (Core n Y) := {vc, va (g i)}
/-- The other side of the second cubic. -/
def Q2 (g : Fin n → Fin n) (i : Fin n) : Finset (Core n Y) := univ.filter fun v => (match v with
  | some (.inl k) => decide (k ≠ g i)
  | some (.inr (.inr _)) => true
  | _ => false : Bool)

/-- The 3-graph of the first cubic. -/
def T1 (n : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] : Finset (Finset (Core n Y)) :=
  pivotG univ va P1 Q1
/-- The 3-graph of the second cubic. -/
def T2 (Y : Type) [Fintype Y] [DecidableEq Y] (g : Fin n → Fin n) : Finset (Finset (Core n Y)) :=
  pivotG univ vb (P2 g) (Q2 g)

theorem ok1 : PivotOK (va : Fin n → Core n Y) P1 Q1 where
  inj := fun a b h => by simpa using h
  disj := fun i => by rw [disjoint_left]; intro v hv; simp [P1, Q1] at hv ⊢; rcases hv with rfl | rfl <;> simp
  notP := fun i j => by simp [P1]
  notQ := fun i j => by simp [Q1]

theorem ok2 (g : Fin n → Fin n) : PivotOK (vb : Fin n → Core n Y) (P2 g) (Q2 g) where
  inj := fun a b h => by simpa using h
  disj := fun i => by rw [disjoint_left]; intro v hv; simp [P2, Q2] at hv ⊢; rcases hv with rfl | rfl <;> simp
  notP := fun i j => by simp [P2]
  notQ := fun i j => by simp [Q2]

theorem Pg_T1 (x : Core n Y → ℝ) : Pg (T1 n Y) x = ∑ i, x (va i) * (x vc + x (vb i)) *
    ((∑ k, x (vb k)) - x (vb i) + ∑ t, x (vy t)) := by
  unfold T1
  rw [Pg_pivotG ok1]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  · rw [P1, sum_pair (by simp)]
  · rw [Q1, sum_filter, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [sum_ne]

theorem Pg_T2 (g : Fin n → Fin n) (x : Core n Y → ℝ) : Pg (T2 Y g) x =
    ∑ i, x (vb i) * (x vc + x (va (g i))) *
      ((∑ k, x (va k)) - x (va (g i)) + ∑ t, x (vy t)) := by
  unfold T2
  rw [Pg_pivotG (ok2 g)]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  · rw [P2, sum_pair (by simp)]
  · rw [Q2, sum_filter, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [sum_ne]

/-! ## The exchange -/

/-- The selected triple `a_j b_{j+1} c`. -/
def hT (g : Fin n → Fin n) (ι : J → Fin n) (j : J) : Finset (Core n Y) :=
  {va (ι j), vb (g (ι j)), vc}

abbrev w0 : Sec J := .inl 0
abbrev w1 : Sec J := .inl 1
abbrev sv : Sec J := .inl 2
abbrev su (j : J) : Sec J := .inr j

/-- The part `{w₁, u_j}` after the exchange. -/
def XP (j : J) : Finset (Sec J) := {w1, su j}
/-- The opposite part after the exchange. -/
def XQ (j : J) : Finset (Sec J) := univ \ XP j

/-- The selectors joined to `w₀, w₁` above a triple. -/
def SS (g : Fin n → Fin n) (t : Finset (Core n Y)) : Finset (Sec J) :=
  univ.filter fun v => (match v with
  | .inl k => decide (k = 2 ∧ t ∈ T2 Y g)
  | .inr _ => decide (t ∈ T1 n Y) : Bool)

/-- The components containing a triple. -/
def RR (D : J → Finset (Finset Y)) (t : Finset (Core n Y)) : Finset (Sec J) :=
  univ.filter fun v => (match v with
  | .inl _ => false
  | .inr j => decide (t ∈ (D j).map (mapEmbedding yEmb).toEmbedding) : Bool)

open Classical in
/-- All pairs joined to a triple. -/
noncomputable def NN (g : Fin n → Fin n) (ι : J → Fin n) (D : J → Finset (Finset Y))
    (t : Finset (Core n Y)) : Finset (Finset (Sec J)) :=
  if h : ∃ j, t = hT g ι j then bip (XP h.choose) (XQ h.choose)
  else bip {w0, w1} (SS g t) ∪ bip {sv} (RR D t)

/-- All triples used by the 5-graph. -/
def TT (g : Fin n → Fin n) (D : J → Finset (Finset Y)) : Finset (Finset (Core n Y)) :=
  T1 n Y ∪ T2 Y g ∪ univ.biUnion fun j => (D j).map (mapEmbedding yEmb).toEmbedding

/-- The simple 5-graph of the construction. -/
noncomputable def GG (g : Fin n → Fin n) (ι : J → Fin n) (D : J → Finset (Finset Y)) :
    Finset (Finset (Core n Y ⊕ Sec J)) := joinG (TT g D) (NN g ι D)

theorem disj_X (j : J) : Disjoint (XP j) (XQ j) := disjoint_sdiff

theorem disj_S (g : Fin n → Fin n) (t : Finset (Core n Y)) :
    Disjoint ({w0, w1} : Finset (Sec J)) (SS g t) := by
  rw [disjoint_left]; intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [SS]

theorem disj_R (D : J → Finset (Finset Y)) (t : Finset (Core n Y)) :
    Disjoint ({sv} : Finset (Sec J)) (RR D t) := by
  rw [disjoint_left]; intro v hv
  rw [mem_singleton] at hv; subst hv; simp [RR]

theorem Dmap_unif {D : Finset (Finset Y)} (hD : Unif 3 D) :
    Unif 3 (D.map (mapEmbedding (yEmb (n := n))).toEmbedding) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_map.1 he
  simpa using hD e' he'

theorem TT_unif (g : Fin n → Fin n) {D : J → Finset (Finset Y)} (hD : ∀ j, Unif 3 (D j)) :
    Unif 3 (TT g D) := by
  intro t ht
  simp only [TT, mem_union, mem_biUnion, mem_univ, true_and] at ht
  rcases ht with (ht | ht) | ⟨j, ht⟩
  · exact pivotG_unif ok1 t ht
  · exact pivotG_unif (ok2 g) t ht
  · exact Dmap_unif (hD j) t ht

theorem NN_unif (g : Fin n → Fin n) (ι : J → Fin n) (D : J → Finset (Finset Y))
    (t : Finset (Core n Y)) : Unif 2 (NN g ι D t) := by
  unfold NN
  split_ifs with h
  · exact bip_unif (disj_X _)
  · intro e he
    rcases mem_union.1 he with he | he
    · exact bip_unif (disj_S g t) e he
    · exact bip_unif (disj_R D t) e he

theorem GG_unif (g : Fin n → Fin n) (ι : J → Fin n) {D : J → Finset (Finset Y)}
    (hD : ∀ j, Unif 3 (D j)) : Unif 5 (GG g ι D) :=
  joinG_unif (k := 3) (l := 2) (TT_unif g hD) fun t _ => NN_unif g ι D t

/-- The polynomial is homogeneous of degree three on the core and two on the second set. -/
theorem Pg_GG_scale (g : Fin n → Fin n) (ι : J → Fin n) {D : J → Finset (Finset Y)}
    (hD : ∀ j, Unif 3 (D j)) (a b : ℝ) (x : Core n Y → ℝ) (z : Sec J → ℝ) :
    Pg (GG g ι D) (Sum.elim (fun v => a * x v) fun v => b * z v)
      = a ^ 3 * b ^ 2 * Pg (GG g ι D) (Sum.elim x z) := by
  unfold GG
  rw [Pg_joinG, Pg_joinG, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Pg_smul (NN_unif g ι D t), prod_mul_distrib, prod_const, TT_unif g hD t ht]
  ring

theorem hT_mem1 (g : Fin n → Fin n) (hg : ∀ i, g i ≠ i) (ι : J → Fin n) (j : J) :
    hT g ι j ∈ T1 n Y := by
  refine mem_image.2 ⟨⟨ι j, vc, vb (g (ι j))⟩, ?_, ?_⟩
  · simp [P1, Q1, hg]
  · simp only [hT]; rw [pair_comm (vc : Core n Y)]

theorem hT_mem2 (g : Fin n → Fin n) (hg : ∀ i, g (g i) ≠ i) (ι : J → Fin n) (j : J) :
    hT g ι j ∈ T2 Y g := by
  refine mem_image.2 ⟨⟨g (ι j), vc, va (ι j)⟩, ?_, ?_⟩
  · simp [P2, Q2, (hg _).symm]
  · ext v; simp only [hT, mem_insert, mem_singleton]; tauto

theorem hT_notD (g : Fin n → Fin n) (ι : J → Fin n) (D : Finset (Finset Y)) (j : J) :
    hT g ι j ∉ D.map (mapEmbedding (yEmb (n := n))).toEmbedding := by
  intro h
  obtain ⟨e, _, he⟩ := mem_map.1 h
  have : (vc : Core n Y) ∈ hT g ι j := by simp [hT]
  rw [← he] at this
  simp [mapEmbedding_apply, yEmb] at this

theorem hT_inj (g : Fin n → Fin n) {ι : J → Fin n} (hι : Function.Injective ι) :
    Function.Injective (hT (Y := Y) g ι) := by
  intro j k h
  have : (va (ι j) : Core n Y) ∈ hT g ι k := by rw [← h]; simp [hT]
  simp only [hT, mem_insert, mem_singleton] at this
  rcases this with h | h | h
  · exact hι (by simpa using h)
  · simp at h
  · simp at h

theorem prod_hT (g : Fin n → Fin n) (ι : J → Fin n) (j : J) (x : Core n Y → ℝ) :
    ∏ v ∈ hT g ι j, x v = x (va (ι j)) * x (vb (g (ι j))) * x vc := by
  unfold hT
  rw [prod_insert (by simp), prod_insert (by simp), prod_singleton, mul_assoc]

theorem sum_Sec (z : Sec J → ℝ) : ∑ v, z v = z w0 + z w1 + z sv + ∑ j, z (su j) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]

/-- The pair polynomial above a triple. -/
theorem Pg_NN (g : Fin n → Fin n) (hg : ∀ i, g i ≠ i) (hg2 : ∀ i, g (g i) ≠ i) {ι : J → Fin n}
    (hι : Function.Injective ι) (D : J → Finset (Finset Y)) (t : Finset (Core n Y))
    (z : Sec J → ℝ) :
    Pg (NN g ι D t) z = (if t ∈ T1 n Y then (z w0 + z w1) * ∑ j, z (su j) else 0)
      + (if t ∈ T2 Y g then (z w0 + z w1) * z sv else 0)
      + (∑ j, if t = hT g ι j then (z w1 + z (su j)) * ((∑ v, z v) - (z w1 + z (su j)))
          - (z w0 + z w1) * (z sv + ∑ j, z (su j)) else 0)
      + ∑ j, if t ∈ (D j).map (mapEmbedding yEmb).toEmbedding then z sv * z (su j) else 0 := by
  by_cases h : ∃ j, t = hT g ι j
  · have hc := h.choose_spec
    rw [NN, dite_eq_left h, Pg_bip (disj_X _)]
    set j := h.choose
    have e1 : ∑ p ∈ XP j, z p = z w1 + z (su j) := by rw [XP, sum_pair (by simp)]
    have e2 : ∑ p ∈ XQ j, z p = (∑ v, z v) - (z w1 + z (su j)) := by
      rw [← e1, XQ, sum_sdiff_eq_sub (subset_univ _)]
    rw [e1, e2, hc]
    simp only [hT_mem1 g hg, hT_mem2 g hg2, hT_notD, ite_true, ite_false, sum_const_zero,
      (hT_inj (Y := Y) g hι).eq_iff, sum_ite_eq, mem_univ]
    ring
  · rw [NN, dite_eq_right h]
    push Not at h
    have hd : Disjoint (bip {w0, w1} (SS g t)) (bip ({sv} : Finset (Sec J)) (RR D t)) := by
      rw [disjoint_left]; intro e he he'
      obtain ⟨⟨p, q⟩, hx, rfl⟩ := mem_image.1 he
      obtain ⟨⟨p', q'⟩, hy, e⟩ := mem_image.1 he'
      rw [mem_product] at hx hy
      have hp : p ∈ ({p', q'} : Finset (Sec J)) := by rw [e]; simp
      simp only [mem_insert, mem_singleton] at hx hy hp
      rcases hp with rfl | rfl
      · rcases hx.1 with h | h <;> simp [hy.1] at h
      · rcases hx.1 with rfl | rfl <;> simp [RR] at hy
    have hu : Pg (bip {w0, w1} (SS g t) ∪ bip {sv} (RR D t)) z
        = Pg (bip {w0, w1} (SS g t)) z + Pg (bip {sv} (RR D t)) z := sum_union hd
    rw [hu, Pg_bip (disj_S g t), Pg_bip (disj_R D t), sum_pair (by simp), sum_singleton]
    have e1 : ∑ q ∈ SS g t, z q = (if t ∈ T2 Y g then z sv else 0)
        + if t ∈ T1 n Y then ∑ j, z (su j) else 0 := by
      rw [SS, sum_filter, Fintype.sum_sum_type, Fin.sum_univ_three]
      split_ifs <;> simp_all
    have e2 : ∑ q ∈ RR D t, z q
        = ∑ j, if t ∈ (D j).map (mapEmbedding yEmb).toEmbedding then z (su j) else 0 := by
      rw [RR, sum_filter, Fintype.sum_sum_type]; simp
    rw [e1, e2, mul_sum]
    simp only [h, ite_false, sum_const_zero, mul_ite, mul_zero]
    split_ifs <;> ring

/-- The edge polynomial of the construction. -/
theorem Pg_GG (g : Fin n → Fin n) (hg : ∀ i, g i ≠ i) (hg2 : ∀ i, g (g i) ≠ i) {ι : J → Fin n}
    (hι : Function.Injective ι) (D : J → Finset (Finset Y)) (w : Core n Y ⊕ Sec J → ℝ) :
    let x : Core n Y → ℝ := fun v => w (.inl v)
    let z : Sec J → ℝ := fun v => w (.inr v)
    Pg (GG g ι D) w = (z w0 + z w1) * ((∑ j, z (su j)) * Pg (T1 n Y) x + z sv * Pg (T2 Y g) x)
      + (∑ j, x (va (ι j)) * x (vb (g (ι j))) * x vc *
          ((z w1 + z (su j)) * ((∑ v, z v) - (z w1 + z (su j)))
            - (z w0 + z w1) * (z sv + ∑ j, z (su j))))
      + z sv * ∑ j, z (su j) * Pg (D j) fun t => x (vy t) := by
  intro x z
  have key : ∀ (S : Finset (Finset (Core n Y))) (hS : S ⊆ TT g D) (r : ℝ),
      ∑ t ∈ TT g D, (∏ v ∈ t, x v) * (if t ∈ S then r else 0) = r * Pg S x := by
    intro S hS r
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, inter_eq_right.2 hS, ← sum_mul, mul_comm]; rfl
  have key2 : ∀ (t0 : Finset (Core n Y)) (_ : t0 ∈ TT g D) (r : ℝ),
      ∑ t ∈ TT g D, (∏ v ∈ t, x v) * (if t = t0 then r else 0) = (∏ v ∈ t0, x v) * r := by
    intro t0 h0 r
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' , ite_eq_left h0]
  have s1 : T1 n Y ⊆ TT g D := subset_union_left.trans subset_union_left
  have s2 : T2 Y g ⊆ TT g D := subset_union_right.trans subset_union_left
  have s3 : ∀ j, (D j).map (mapEmbedding yEmb).toEmbedding ⊆ TT g D := fun j =>
    (subset_biUnion_of_mem (fun j => (D j).map (mapEmbedding yEmb).toEmbedding)
      (mem_univ j)).trans subset_union_right
  unfold GG
  rw [Pg_joinG]
  simp only [Pg_NN g hg hg2 hι D, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := TT g D), sum_comm (s := TT g D)]
  simp only [← mul_sum]
  have e1 := key _ s1 ((z w0 + z w1) * ∑ j, z (su j))
  have e2 := key _ s2 ((z w0 + z w1) * z sv)
  have e3 : ∀ j, ∑ t ∈ TT g D, (∏ v ∈ t, x v) * (if t = hT g ι j then
      (z w1 + z (su j)) * ((∑ v, z v) - (z w1 + z (su j)))
          - (z w0 + z w1) * (z sv + ∑ j, z (su j)) else 0) = _ :=
    fun j => key2 _ (s1 (hT_mem1 g hg ι j)) _
  have e4 : ∀ j, ∑ t ∈ TT g D, (∏ v ∈ t, x v) *
      (if t ∈ (D j).map (mapEmbedding yEmb).toEmbedding then z sv * z (su j) else 0) = _ :=
    fun j => key _ (s3 j) _
  simp only [x, z] at e1 e2 e3 e4 ⊢
  simp only [mul_add] at e3 ⊢
  rw [e1, e2, sum_congr rfl fun j _ => e3 j, sum_congr rfl fun j _ => e4 j]
  simp only [prod_hT, Pg_map, mul_sum, sum_mul, mul_assoc]
  rfl

end construction

end MubayiInitialInterval
