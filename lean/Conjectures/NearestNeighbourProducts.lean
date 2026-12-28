import Conjectures.NearestNeighbourProducts.Grid
import Conjectures.NearestNeighbourProducts.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Nearest-neighbour graphs are not in products of bounded treewidth graphs and grids

This file formalizes `results/nearest-neighbour-product-structure/PROOF.md`. Dvořák, Huynh, Joret,
Liu and Wood (*Notes on Graph Product Structure Theory*, arXiv 2001.08860) conjecture that every
`k`-nearest-neighbour graph in `ℝ^d` is a subgraph of `H ⊠ ℤ^(d-1)` for some graph `H` whose
treewidth is bounded in terms of `k` and `d` (Conjecture 28).

* `exists_nnGraph_not_isContained` (Theorem 1): for `d ≥ 3`, `k ≥ 2` and all `m`, `t` there is a
  finite set of points in `ℝ^d` such that no `k`-nearest-neighbour graph of it, however ties are
  broken, is contained in `H ⊠ ℤ^m` for a graph `H` of treewidth at most `t`.
* `not_conjecture28`, `conjecture28_one`, `conjecture28_line`, `conjecture28_iff_of_ne_two`:
  Conjecture 28 is false for `d ≥ 3` and `k ≥ 2`, and true for `k = 1` and for `d = 1`.
  `conjecture28_iff` is the statement for all `d`; the case `d = 2`, which is a theorem of
  Dujmović, Morin and Wood, is a hypothesis there and is used nowhere else.
* `exists_ballPacking_not_cliqueSum` (Theorem 2): for `d ≥ 3` and all `m`, `t`, `a` there is a
  finite family of balls in `ℝ^d` with disjoint interiors, no three of which have a common point,
  whose touching graph cannot be obtained by clique-sums from graphs that are contained in
  `(H ⊠ ℤ^m) + K_a` for graphs `H` of treewidth at most `t`.
* `not_openProblem29`: the answer to Open Problem 29 of the same paper is negative for `d ≥ 3` and
  `k ≥ 2`, also with any other bound for the treewidth.
* `layeredPoints_bounds` (Remark 1) and `exists_nnGraph_not_isContained_general` (Remark 2).

Lemma 1 is in `NearestNeighbourProducts.Grid`, Lemma 2 is in
`NearestNeighbourProducts.Construction`, and Lemma 3 is `layeredGraph_eq_ballGraph` in `NearestNeighbourProducts.Placement`.

The proof of Theorem 2 differs from the written one in two points. The property that two vertices
of the same class are close is passed on to the parts of a clique-sum by induction, so that no tree
of all parts is needed. The bags are bounded by counting, for each of the `4 a + 1` classes, the
vertices of the second factor that it uses. So the components of the parts are not considered, and
the polynomial bound is a different one.
-/

namespace NearestNeighbourProducts

open SimpleGraph Filter Asymptotics
open scoped Classical

/-! ## Growth -/

/-- If `g r = 2 ^ o(r)`, then `C * g r + C < 2 ^ L` for all large `L` and all `r` between `L` and
`4 L + 2`. -/
lemma eventually_lt_two_pow {g : ℕ → ℕ} {e : ℕ → ℝ} (he : e =o[atTop] fun r => (r : ℝ))
    (hg : ∀ r, (g r : ℝ) ≤ 2 ^ e r) (C : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ r, L ≤ r → r ≤ 4 * L + 2 → C * g r + C < 2 ^ L := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (he.bound (show (0 : ℝ) < 1 / 8 by norm_num))
  have h1 : Tendsto (fun L : ℕ => (2 : ℝ) ^ ((L : ℝ) / 2)) atTop atTop := by
    have h := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    exact h
  filter_upwards [eventually_ge_atTop R, h1.eventually_gt_atTop (3 * (C : ℝ) + 1)] with L hL hy
  intro r hr hr'
  have h2 := hR r (hL.trans hr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)] at h2
  have h3 : (r : ℝ) ≤ 4 * L + 2 := by exact_mod_cast hr'
  have h4 : e r ≤ (L : ℝ) / 2 + 1 := by linarith [le_abs_self (e r)]
  have h5 : (g r : ℝ) ≤ 2 ^ ((L : ℝ) / 2) * 2 := by
    refine (hg r).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h4).trans_eq ?_)
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have h6 : (2 : ℝ) ^ L = 2 ^ ((L : ℝ) / 2) * 2 ^ ((L : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  generalize (2 : ℝ) ^ ((L : ℝ) / 2) = y at *
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h7 : (C : ℝ) * g r + C < 2 ^ L := by
    rw [h6]
    nlinarith [mul_le_mul_of_nonneg_left h5 hC]
  exact_mod_cast h7

/-- The polynomial `(2 r + 1) ^ m` is `2 ^ o(r)`. -/
lemma exists_isLittleO_poly (m : ℕ) : ∃ e : ℕ → ℝ, e =o[atTop] (fun r => (r : ℝ)) ∧
    ∀ r : ℕ, (((2 * r + 1) ^ m : ℕ) : ℝ) ≤ 2 ^ e r := by
  refine ⟨fun r => m / Real.log 2 * Real.log (2 * r + 1), ?_, fun r => ?_⟩
  · refine IsLittleO.const_mul_left ?_ _
    have h1 : Tendsto (fun r : ℕ => 2 * (r : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num))
    refine (Real.isLittleO_log_id_atTop.comp_tendsto h1).trans_isBigO ?_
    refine IsBigO.of_bound 3 ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    simp only [Function.comp, id, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h0 : (0 : ℝ) < 2 * r + 1 := by positivity
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.rpow_def_of_pos (by norm_num),
      show Real.log 2 * (m / Real.log 2 * Real.log (2 * r + 1)) = m * Real.log (2 * r + 1) by
        field_simp, ← Real.log_pow, Real.exp_log (by positivity)]
    push_cast; exact le_rfl

/-! ## Theorem 1 -/

/-- If `G_L` is contained in `H ⊠ Q`, then each tree-decomposition of `H` has a large bag or `Q` has
large balls. -/
lemma two_pow_lt_of_isContained {L : ℕ} (hL : 1 ≤ L) {X W ι : Type*} {Q : SimpleGraph X}
    {H : SimpleGraph W} {g : ℕ → ℕ} (hQ : BallBound Q g) (D : TreeDecomposition H ι) {t : ℕ}
    (hD : ∀ i, (D.bag i).card ≤ t + 1)
    (h : (layeredGraph L).IsContained (strongProduct H Q)) :
    2 ^ L + 1 ≤ (t + 1) * g (2 * L + 1) := by
  obtain ⟨f⟩ := h
  let f' : Vertex L → (W × X) ⊕ Fin 0 := fun x => .inl (f x)
  have hf : ∀ x y, (layeredGraph L).Adj x y →
      (addComplete (strongProduct H Q) 0).Adj (f' x) (f' y) :=
    fun x y hxy => addComplete_adj_inl.2 (f.toHom.map_adj hxy)
  obtain ⟨B, hB, hB'⟩ := hQ.exists_finset (f (root L)).2 (2 * L + 1)
  obtain ⟨D', hD'⟩ := exists_treeDecomposition_of_product D hD f'
    (fun x y hxy => f.injective (Sum.inl.inj hxy)) hf (fun _ => (0 : Fin 1)) (fun _ => B)
    (fun _ => hB) (by
      intro x z hz
      obtain ⟨p, hp⟩ := exists_walk_root x
      refine hB' _ ?_
      rw [SimpleGraph.edist_comm]
      refine (edist_le_of_walk f' hf p (fun v _ => ⟨f v, rfl⟩) hz rfl).trans ?_
      exact_mod_cast hp)
  obtain ⟨i, hi⟩ := exists_large_bag hL D'
  simpa using hi.trans (hD' i)

/-- Theorem 1 with a more general second factor (Remark 2). Let `g r = 2 ^ o(r)`. There is a finite
set of points in `ℝ^d` such that no `k`-nearest-neighbour graph of it, however ties are broken, is
contained in `H ⊠ Q` for a graph `Q` in which all balls of radius `r` have at most `g r` vertices
and a graph `H` that has a tree-decomposition with bags of size at most `t + 1`. The graphs `Q` and
`H` and the tree may be infinite. -/
theorem exists_nnGraph_not_isContained_general {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (t : ℕ)
    {g : ℕ → ℕ} {e : ℕ → ℝ} (he : e =o[atTop] fun r => (r : ℝ))
    (hg : ∀ r, (g r : ℝ) ≤ 2 ^ e r) :
    ∃ P : Finset (Space d), (∃ N, IsNearestChoice P k N) ∧ ∀ N, IsNearestChoice P k N →
      ∀ {X W ι : Type*} (Q : SimpleGraph X) (H : SimpleGraph W) (D : TreeDecomposition H ι),
        BallBound Q g → (∀ i, (D.bag i).card ≤ t + 1) →
          ¬ (nnGraph N).IsContained (strongProduct H Q) := by
  obtain ⟨L, h1, h2, h3⟩ := ((eventually_lt_two_pow he hg (t + 1)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop k))).exists
  refine ⟨layeredPoints d L, exists_nearestChoice _ ?_, fun N hN X W ι Q H D hQ hD h => ?_⟩
  · rw [card_layeredPoints hd]
    exact h3.trans_lt ((Nat.lt_pow_self (by norm_num)).trans_le (four_pow_le_card_vertex L))
  · have h4 := two_pow_lt_of_isContained h2 hQ D hD
      ((layeredGraph_isContained_nnGraph hd hk hN).trans h)
    have h5 := h1 (2 * L + 1) (by omega) (by omega)
    omega

/-- **Theorem 1.** Let `d ≥ 3` and `k ≥ 2`. For all `m` and `t` there is a finite set of points in
`ℝ^d` such that no `k`-nearest-neighbour graph of it, however ties are broken, is contained in
`H ⊠ ℤ^m` for a finite graph `H` of treewidth at most `t`. -/
theorem exists_nnGraph_not_isContained {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (m t : ℕ) :
    ∃ P : Finset (Space d), (∃ N, IsNearestChoice P k N) ∧ ∀ N, IsNearestChoice P k N →
      ∀ (W : Type*) [Finite W] (H : SimpleGraph W), treewidth H ≤ t →
        ¬ (nnGraph N).IsContained (strongProduct H (gridPower m)) := by
  obtain ⟨e, he, hg⟩ := exists_isLittleO_poly m
  obtain ⟨P, h1, h2⟩ := exists_nnGraph_not_isContained_general hd hk t he hg
  refine ⟨P, h1, fun N hN W _ H hH => ?_⟩
  obtain ⟨ι, _, D, hD⟩ := treewidth_le_iff.1 hH
  exact h2 N hN _ H D (ballBound_gridPower m) hD

/-- Remark 1. The points of the construction with parameter `L ≥ 1` are `n` points with
`4 ^ L ≤ n < 5 * 4 ^ L`. If a `k`-nearest-neighbour graph of them, with `k ≥ 2`, is contained in
`H ⊠ ℤ^m`, then `tw(H) + 1 > √(n / 5) / (2 * log₂ n + 3) ^ m`. -/
theorem layeredPoints_bounds {d k L : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (hL : 1 ≤ L) (m : ℕ) :
    4 ^ L ≤ (layeredPoints d L).card ∧ (layeredPoints d L).card < 5 * 4 ^ L ∧
      ∀ N, IsNearestChoice (layeredPoints d L) k N →
        ∀ (W : Type*) [Finite W] (H : SimpleGraph W),
          (nnGraph N).IsContained (strongProduct H (gridPower m)) →
            √((layeredPoints d L).card / 5) /
              (2 * Real.logb 2 (layeredPoints d L).card + 3) ^ m < treewidth H + 1 := by
  have h1 := four_pow_le_card_vertex L
  have h2 := card_vertex_lt L
  rw [← card_layeredPoints hd] at h1 h2
  refine ⟨h1, h2, fun N hN W _ H h => ?_⟩
  obtain ⟨ι, _, D, hD⟩ := treewidth_le_iff.1 (le_refl (treewidth H))
  have h3 := two_pow_lt_of_isContained hL (ballBound_gridPower m) D hD
    ((layeredGraph_isContained_nnGraph hd hk hN).trans h)
  generalize (layeredPoints d L).card = n at *
  have h1' : (4 : ℝ) ^ L ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) < 5 * 4 ^ L := by exact_mod_cast h2
  have h4 : (4 : ℝ) ^ L = (2 ^ L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : √((n : ℝ) / 5) < 2 ^ L := by
    rw [Real.sqrt_lt' (by positivity), ← h4]; linarith
  have h6 : 2 * (L : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le (by positivity) h1')]
    rw [show (2 : ℝ) * L = ((2 * L : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    norm_num
    exact h1'
  have h7 : (4 * (L : ℝ) + 3) ^ m ≤ (2 * Real.logb 2 n + 3) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have h8 : (2 : ℝ) ^ L + 1 ≤ (treewidth H + 1) * (4 * L + 3) ^ m := by
    have : (((2 ^ L + 1 : ℕ)) : ℝ) ≤ (((treewidth H + 1) * (2 * (2 * L + 1) + 1) ^ m : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast at this
    refine this.trans_eq ?_
    ring
  have h9 : (0 : ℝ) < 2 * Real.logb 2 n + 3 := by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  rw [div_lt_iff₀ (pow_pos h9 m)]
  have h10 : (0 : ℝ) < treewidth H + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h7 h10.le]

/-! ## Conjecture 28 -/

/-- Conjecture 28 for given `d` and `k`: there is a number `t` such that every
`k`-nearest-neighbour graph of a finite set of points in `ℝ^d` is contained in `H ⊠ ℤ^(d-1)` for
some finite graph `H` of treewidth at most `t`. -/
def Conjecture28 (d k : ℕ) : Prop :=
  ∃ t, ∀ (P : Finset (Space d)) (N : P → Finset P), IsNearestChoice P k N →
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), treewidth H ≤ t ∧
      (nnGraph N).IsContained (strongProduct H (gridPower (d - 1)))

/-- Conjecture 28 is false for all `d ≥ 3` and `k ≥ 2`. -/
theorem not_conjecture28 {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) : ¬ Conjecture28 d k := by
  rintro ⟨t, h⟩
  obtain ⟨P, ⟨N, hN⟩, h'⟩ := exists_nnGraph_not_isContained.{0} hd hk (d - 1) t
  obtain ⟨W, _, H, hH, hc⟩ := h P N hN
  exact h' N hN W H hH hc

lemma isContained_strongProduct {V X : Type*} (G : SimpleGraph V) (Q : SimpleGraph X) (q : X) :
    G.IsContained (strongProduct G Q) :=
  ⟨⟨⟨fun v => (v, q), fun h => ⟨fun h' => h.ne (congrArg Prod.fst h'), Or.inr h, Or.inl rfl⟩⟩,
    fun _ _ h => congrArg Prod.fst h⟩⟩

/-- Conjecture 28 is true for `k = 1`, with the bound two. -/
theorem conjecture28_one (d : ℕ) : Conjecture28 d 1 :=
  ⟨2, fun P N hN => ⟨P, inferInstance, nnGraph N,
    treewidth_le_iff.2 (hasWidthAtMost_nnGraph_one hN),
    isContained_strongProduct _ _ 0⟩⟩

/-- Conjecture 28 is true for `d = 1`, with the bound `k`. -/
theorem conjecture28_line (k : ℕ) : Conjecture28 1 k :=
  ⟨k, fun P N hN => ⟨P, inferInstance, nnGraph N,
    treewidth_le_iff.2 (hasWidthAtMost_nnGraph_line hN), isContained_strongProduct _ _ 0⟩⟩

/-- For `d ≠ 2`, Conjecture 28 holds exactly if `d = 1` or `k = 1`. -/
theorem conjecture28_iff_of_ne_two {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (h2 : d ≠ 2) :
    Conjecture28 d k ↔ d = 1 ∨ k = 1 := by
  constructor
  · intro h
    by_contra hc
    exact not_conjecture28 (by omega) (by omega) h
  · rintro (rfl | rfl)
    · exact conjecture28_line k
    · exact conjecture28_one d

/-- Conjecture 28 holds exactly if `d ≤ 2` or `k = 1`. The hypothesis is the known case `d = 2`, a
theorem of Dujmović, Morin and Wood (arXiv 1907.05168, Theorem 22), which is not proved here. -/
theorem conjecture28_iff (planar : ∀ k, 1 ≤ k → Conjecture28 2 k) {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) : Conjecture28 d k ↔ d ≤ 2 ∨ k = 1 := by
  rcases eq_or_ne d 2 with rfl | h2
  · exact ⟨fun _ => Or.inl le_rfl, fun _ => planar k hk⟩
  · rw [conjecture28_iff_of_ne_two hd hk h2]
    omega

/-! ## Theorem 2 -/

/-- `G` is contained in `(H ⊠ Q) + K_a` for some finite graph `H` of treewidth at most `t`. -/
def InProductPlus {X : Type} (Q : SimpleGraph X) (t a : ℕ) ⦃V : Type⦄ (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W), treewidth H ≤ t ∧
    G.IsContained (addComplete (strongProduct H Q) a)

/-- A clustered graph that is contained in `(H ⊠ Q) + K_a` has small treewidth. -/
lemma InProductPlus.hasWidthAtMost {X : Type} {Q : SimpleGraph X} {t a s D : ℕ} {g : ℕ → ℕ}
    (hQ : BallBound Q g) ⦃V : Type⦄ [Finite V] {G : SimpleGraph V} (h : InProductPlus Q t a G)
    (hG : Clustered G a s D) : HasWidthAtMost G ((t + 1) * (s * g D) + a) := by
  have := Fintype.ofFinite V
  obtain ⟨W, _, H, hH, ⟨f⟩⟩ := h
  obtain ⟨ι, hι, T, hT⟩ := treewidth_le_iff.1 hH
  have hf : ∀ x y, G.Adj x y → (addComplete (strongProduct H Q) a).Adj (f x) (f y) :=
    fun x y hxy => f.toHom.map_adj hxy
  let A : Finset V := Finset.univ.filter fun x => ∃ j, f x = .inr j
  have hA : ∀ x, x ∉ A → ∃ z, f x = .inl z := by
    intro x hx
    rcases h : f x with z | j
    · exact ⟨z, rfl⟩
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, h⟩) hx
  have hAa : A.card ≤ a := by
    have h1 : A.image f ⊆ (Finset.univ : Finset (Fin a)).image Sum.inr := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hx).2
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rwa [Finset.card_image_of_injective A (f := fun x => f x) f.injective, Finset.card_univ,
      Fintype.card_fin] at h2
  obtain ⟨c, hc⟩ := hG A hAa
  have hB : ∀ j : Fin s, ∃ B : Finset X, B.card ≤ g D ∧
      ∀ x z, c x = j → f x = .inl z → z.2 ∈ B := by
    intro j
    by_cases hj : ∃ y w, c y = j ∧ f y = .inl w
    · obtain ⟨y, w, hy, hw⟩ := hj
      obtain ⟨B, h1, h2⟩ := hQ.exists_finset w.2 D
      refine ⟨B, h1, fun x z hx hz => h2 _ ?_⟩
      have hnot : ∀ x z, f x = .inl z → x ∉ A := by
        intro x z hx hxA
        obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hxA).2
        rw [hx] at hj; cases hj
      obtain ⟨p, hp, hpA⟩ := hc y x (hnot y w hw) (hnot x z hz) (hy.trans hx.symm)
      refine (edist_le_of_walk (fun x => f x) hf p (fun v hv => hA v (hpA v hv)) hw hz).trans ?_
      exact_mod_cast hp
    · exact ⟨∅, by simp, fun x z hx hz => absurd ⟨x, z, hx, hz⟩ hj⟩
  choose B hB1 hB2 using hB
  obtain ⟨T', hT'⟩ := exists_treeDecomposition_of_product T hT (fun x => f x) f.injective hf c B hB1
    fun x z hz => hB2 _ x z rfl hz
  exact ⟨ι, hι, T', fun i => (hT' i).trans (Nat.le_succ _)⟩

/-- Theorem 2 with a more general second factor. Let `g r = 2 ^ o(r)`. There is one family of balls
that works for all graphs `Q` in which all balls of radius `r` have at most `g r` vertices. The
parts of the clique-sum may use different graphs `Q`. -/
theorem exists_ballPacking_not_cliqueSum_general {d : ℕ} (hd : 3 ≤ d) (t a : ℕ) {g : ℕ → ℕ}
    {e : ℕ → ℝ} (he : e =o[atTop] fun r => (r : ℝ)) (hg : ∀ r, (g r : ℝ) ≤ 2 ^ e r) :
    ∃ (V : Type) (_ : Finite V) (c : V → Space d) (ρ : V → ℝ), IsBallPacking c ρ ∧
      ¬ CliqueSumClosure (fun _ G => ∃ (X : Type) (Q : SimpleGraph X), BallBound Q g ∧
        InProductPlus Q t a G) (ballGraph c ρ) := by
  obtain ⟨L, h1, h2⟩ := ((eventually_lt_two_pow he hg ((t + 1) * (4 * a + 1) + a)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨c, ρ, h3, h4⟩ := layeredGraph_eq_ballGraph hd L
  refine ⟨Vertex L, inferInstance, c, ρ, h3, fun h => ?_⟩
  rw [h4] at h
  obtain ⟨ι, _, D, hD⟩ := h.hasWidthAtMost
    (fun V _ G ⟨_, _, hQ, hG⟩ hc => InProductPlus.hasWidthAtMost hQ hG hc)
    (clustered_layeredGraph L a)
  obtain ⟨i, hi⟩ := exists_large_bag h2 D
  have h5 := hi.trans (hD i)
  have h6 := h1 (4 * L + 2) (by omega) le_rfl
  have h7 : (t + 1) * ((4 * a + 1) * g (4 * L + 2)) + a ≤
      ((t + 1) * (4 * a + 1) + a) * g (4 * L + 2) + ((t + 1) * (4 * a + 1) + a) := by
    rw [← mul_assoc]
    generalize (t + 1) * (4 * a + 1) = C
    rw [add_mul]
    generalize C * g (4 * L + 2) = C'
    generalize a * g (4 * L + 2) = C''
    omega
  omega

/-- **Theorem 2.** Let `d ≥ 3`. For all `m`, `t` and `a` there is a finite family of balls in `ℝ^d`
with disjoint interiors, no three of which have a common point, whose touching graph cannot be
obtained by clique-sums from graphs that are contained in `(H ⊠ ℤ^m) + K_a` for finite graphs `H` of
treewidth at most `t`. -/
theorem exists_ballPacking_not_cliqueSum {d : ℕ} (hd : 3 ≤ d) (m t a : ℕ) :
    ∃ (V : Type) (_ : Finite V) (c : V → Space d) (ρ : V → ℝ), IsBallPacking c ρ ∧
      ¬ CliqueSumClosure (InProductPlus (gridPower m) t a) (ballGraph c ρ) := by
  obtain ⟨e, he, hg⟩ := exists_isLittleO_poly m
  obtain ⟨V, hV, c, ρ, h1, h2⟩ := exists_ballPacking_not_cliqueSum_general hd t a he hg
  exact ⟨V, hV, c, ρ, h1, fun h => h2 (h.mono fun _ _ hG => ⟨_, _, ballBound_gridPower m, hG⟩)⟩

/-! ## Open Problem 29 -/

/-- A `(d,k)`-neighbourhood system: a family of balls of positive radius in `ℝ^d` such that no point
is in more than `k` of them. -/
structure IsNeighbourhoodSystem {d : ℕ} (k : ℕ) {V : Type*} (c : V → Space d) (ρ : V → ℝ) :
    Prop where
  pos : ∀ v, 0 < ρ v
  le : ∀ x, {v | x ∈ Metric.closedBall (c v) (ρ v)}.encard ≤ k

/-- A family of balls as in Theorem 2 is a `(d,k)`-neighbourhood system for every `k ≥ 2`. -/
lemma IsBallPacking.isNeighbourhoodSystem {d k : ℕ} (hk : 2 ≤ k) {V : Type*} {c : V → Space d}
    {ρ : V → ℝ} (h : IsBallPacking c ρ) : IsNeighbourhoodSystem k c ρ where
  pos := h.pos
  le x := by
    refine le_trans ?_ (show ((2 : ℕ) : ℕ∞) ≤ k by exact_mod_cast hk)
    by_contra hc
    have h3 : (3 : ℕ∞) ≤ {v | x ∈ Metric.closedBall (c v) (ρ v)}.encard := by
      have := Order.add_one_le_of_lt (not_le.1 hc)
      norm_num at this
      exact this
    obtain ⟨T, hT, hT3⟩ := Set.exists_subset_encard_eq h3
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Set.encard_eq_three.1 hT3
    exact h.no_three u v w huv huw hvw x ⟨hT (Or.inl rfl), hT (Or.inr (Or.inl rfl)),
      hT (Or.inr (Or.inr rfl))⟩

/-- The strong product `P^(m)` of `m` copies of the path with `n` vertices. -/
def pathPower (n m : ℕ) : SimpleGraph (Fin m → Fin n) := strongPower (pathGraph n) (Fin m)

/-- A product of `m` finite paths is contained in `ℤ^m`, so that its balls are not larger. -/
lemma ballBound_pathPower (n m : ℕ) : BallBound (pathPower n m) fun r => (2 * r + 1) ^ m := by
  intro q r
  let f : (Fin m → Fin n) → Fin m → ℤ := fun x a => ((x a : ℕ) : ℤ)
  have hf : Function.Injective f := fun x y h => funext fun a => by
    have := congrFun h a
    simp only [f] at this
    exact Fin.ext (by exact_mod_cast this)
  let F : pathPower n m →g gridPower m := ⟨f, fun {x y} h => by
    refine gridPower_adj.2 ⟨fun h' => h.1 (hf h'), fun a => ?_⟩
    rcases h.2 a with h' | h'
    · simp [f, h']
    · rw [pathGraph_adj] at h'
      simp only [f, abs_le]
      omega⟩
  refine le_trans ?_ (ballBound_gridPower m (f q) r)
  rw [← hf.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (pathPower n m).edist q x ≤ r := hx
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hx')
  have h1 := edist_le (p.map F)
  rw [Walk.length_map, hp] at h1
  exact h1.trans hx'

/-- Open Problem 29 for given `d` and `k`, with a bound `t` for the treewidth: is there a number `a`
such that the graph of every finite `(d,k)`-neighbourhood system can be obtained by clique-sums from
graphs that are contained in `(H ⊠ P^(d-1)) + K_a` for a graph `H` of treewidth at most `t` and a
path `P`? The problem in the source has `t = k`. -/
def OpenProblem29 (d k t : ℕ) : Prop :=
  ∃ a, ∀ (V : Type) [Finite V] (c : V → Space d) (ρ : V → ℝ), IsNeighbourhoodSystem k c ρ →
    CliqueSumClosure (fun _ G => ∃ n, InProductPlus (pathPower n (d - 1)) t a G) (ballGraph c ρ)

/-- The answer to Open Problem 29 is no for all `d ≥ 3` and `k ≥ 2`, for every bound `t` on the
treewidth. -/
theorem not_openProblem29 {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (t : ℕ) : ¬ OpenProblem29 d k t := by
  rintro ⟨a, h⟩
  obtain ⟨e, he, hg⟩ := exists_isLittleO_poly (d - 1)
  obtain ⟨V, _, c, ρ, h1, h2⟩ := exists_ballPacking_not_cliqueSum_general hd t a he hg
  exact h2 ((h V c ρ (h1.isNeighbourhoodSystem hk)).mono
    fun _ _ ⟨n, hG⟩ => ⟨_, _, ballBound_pathPower n (d - 1), hG⟩)

/-! ## The conjecture for all `k` and `d` at once -/

/-- Conjecture 28 as it is stated in the source, for all `k` and `d` at once: there is a function
`f` such that every `k`-nearest-neighbour graph in `ℝ^d` is contained in `H ⊠ ℤ^(d-1)` for some
finite graph `H` of treewidth at most `f k d`. It is false. -/
theorem not_exists_treewidth_bound :
    ¬ ∃ f : ℕ → ℕ → ℕ, ∀ d k, 1 ≤ d → 1 ≤ k → ∀ (P : Finset (Space d)) (N : P → Finset P),
      IsNearestChoice P k N → ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
        treewidth H ≤ f k d ∧ (nnGraph N).IsContained (strongProduct H (gridPower (d - 1))) :=
  fun ⟨f, h⟩ => not_conjecture28 (d := 3) (k := 2) le_rfl le_rfl
    ⟨f 2 3, h 3 2 (by norm_num) (by norm_num)⟩

/-- Open Problem 29 with the bound `k` for the treewidth, as it is stated in the source: the answer
is no for all `d ≥ 3` and `k ≥ 2`. -/
theorem not_openProblem29_self {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) : ¬ OpenProblem29 d k k :=
  not_openProblem29 hd hk k

/-- The complete graph with `n + 1` vertices has treewidth `n`. -/
theorem treewidth_top (n : ℕ) : treewidth (⊤ : SimpleGraph (Fin (n + 1))) = n := by
  apply le_antisymm
  · exact treewidth_le_iff.2 (hasWidthAtMost_of_card _ (by simp))
  · obtain ⟨ι, _, D, hD⟩ := treewidth_le_iff.1 (le_refl (treewidth (⊤ : SimpleGraph (Fin (n + 1)))))
    obtain ⟨i, hi⟩ := D.exists_bag_touching (fun v : Fin (n + 1) => ({v} : Set (Fin (n + 1))))
      (fun v => ⟨v, rfl, by rintro x rfl; exact .refl⟩)
      (fun v w => ⟨v, rfl, w, rfl, by
        by_cases h : v = w
        · exact Or.inl h
        · exact Or.inr h⟩)
    have h1 : (Finset.univ : Finset (Fin (n + 1))) ⊆ D.bag i := by
      intro v _
      obtain ⟨x, hx, hxi⟩ := hi v
      rwa [← show x = v from hx]
    have h2 := (Finset.card_le_card h1).trans (hD i)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega

end NearestNeighbourProducts
