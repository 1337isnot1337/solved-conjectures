import Conjectures.CoveringIndexConvexBodies.Bodies
import Conjectures.CoveringIndexConvexBodies.Hexagon
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Positivity

/-!
# Problems 1 and 2 of Bezdek and Khan

Theorem 1 of the written proof: the covering index is not upper semicontinuous, for the
Banach–Mazur distance and for the Hausdorff distance, and the covering index of a Minkowski
sum can be smaller than the covering indices of all summands.
-/

open Set Topology
open scoped Pointwise NNReal

namespace CoveringIndexConvexBodies

lemma isBody_hexK {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : IsBody (hexK s) :=
  ⟨hexK_convex s, hexK_isCompact s, hexK_interior h0 h1⟩

lemma isBody_hexH : IsBody hexH := hexK_zero ▸ isBody_hexK le_rfl one_pos

/-- Theorem 1, first inequality: `coin (H × [-1, 1] ^ m) ≤ 12 * 2 ^ m`. -/
theorem coin_hexH_prod_cube_le (m : ℕ) : coin (hexH ×ˢ cube m) ≤ 12 * 2 ^ m := by
  have h := coin_le_two_mul ((covNum_prod_cube_le m (isBody_hexH.exists_cover (l := 1 / 2)
    (by norm_num))).trans (Nat.mul_le_mul_left _ covNum_hexH_le))
  push_cast at h
  linarith

/-- Theorem 1, second inequality: `coin (K_s × [-1, 1] ^ m) ≥ (49 / 4) * 2 ^ m`. -/
theorem le_coin_hexK_prod_cube (m : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 21) :
    49 / 4 * 2 ^ m ≤ coin (hexK s ×ˢ cube m) := by
  refine le_coin fun l hl hl' => ?_
  have h1 := le_covNum_prod_cube (K := hexK s) m hl (by linarith)
    (((isBody_hexK hs.le (by linarith)).prod (isBody_cube m)).exists_cover hl.ne')
  have h2 : (2 : ℝ) ^ m * covNum l (hexK s) ≤ covNum l (hexK s ×ˢ cube m) := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left (le_covNum_hexK hs hs' hl hl')
    (show (0 : ℝ) ≤ 2 ^ m by positivity)
  linarith

/-! ### The sum of `K_s` and `-K_s` -/

lemma hexK_sub_mem {s : ℝ} {x y : plane} (hx : x ∈ hexK s) (hy : y ∈ hexK s) :
    ∀ i, |x.1 i - y.1 i| ≤ 2 := fun i => by
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h3, h4⟩ := hy i
  rw [abs_le]
  constructor <;> linarith

lemma exists_hexK_sub {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 21) {z : plane}
    (hz : ∀ i, |z.1 i| ≤ 2) : ∃ x ∈ hexK s, x - z ∈ hexK s := by
  have hsum : z.1 0 + z.1 1 + z.1 2 = 0 := z.2
  let p : Fin 3 → ℝ := fun i => max (z.1 i) 0
  have hp : ∀ i, 0 ≤ p i ∧ z.1 i ≤ p i ∧ p i ≤ 2 ∧ p i - z.1 i ≤ 2 := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hz i)
    refine ⟨le_max_right _ _, le_max_left _ _, max_le h2 (by norm_num), ?_⟩
    rcases le_total (z.1 i) 0 with h | h
    · simp only [p, max_eq_right h]; linarith
    · simp only [p, max_eq_left h]; linarith
  have hP : p 0 + p 1 + p 2 ≤ 2 := by
    have a0 := abs_le.1 (hz 0)
    have a1 := abs_le.1 (hz 1)
    have a2 := abs_le.1 (hz 2)
    simp only [p]
    rcases le_total (z.1 0) 0 with h0 | h0 <;> rcases le_total (z.1 1) 0 with h1 | h1 <;>
      rcases le_total (z.1 2) 0 with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h0, h1, h2] <;> linarith
  have hP0 : 0 ≤ p 0 + p 1 + p 2 := by linarith [(hp 0).1, (hp 1).1, (hp 2).1]
  -- lower and upper bounds for the coordinates of `x`, and the convex combination with sum zero
  obtain ⟨τ, h0, h1, hτ⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧
      τ * (6 - 2 * (p 0 + p 1 + p 2)) = 3 + 3 * s - (p 0 + p 1 + p 2) := by
    have hpos : 0 < 6 - 2 * (p 0 + p 1 + p 2) := by linarith
    refine ⟨(3 + 3 * s - (p 0 + p 1 + p 2)) / (6 - 2 * (p 0 + p 1 + p 2)),
      div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith),
      div_mul_cancel₀ _ hpos.ne'⟩
  let x : plane := ⟨fun i => (1 - τ) * (-1 - s + p i) + τ * (1 - s - (p i - z.1 i)), by
    change _ + _ + _ = _
    linear_combination hτ + τ * hsum⟩
  have hx : ∀ i, x.1 i = (1 - τ) * (-1 - s + p i) + τ * (1 - s - (p i - z.1 i)) := fun i => rfl
  have key : ∀ i, -1 - s + p i ≤ x.1 i ∧ x.1 i ≤ 1 - s - (p i - z.1 i) := by
    intro i
    have h3 : -1 - s + p i ≤ 1 - s - (p i - z.1 i) := by
      have := abs_le.1 (hz i)
      rcases le_total (z.1 i) 0 with h | h
      · simp only [p, max_eq_right h]; linarith
      · simp only [p, max_eq_left h]; linarith
    rw [hx]
    constructor <;> nlinarith
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · obtain ⟨h2, h3⟩ := key i
    obtain ⟨h4, h5, -⟩ := hp i
    constructor <;> linarith
  · obtain ⟨h2, h3⟩ := key i
    obtain ⟨h4, h5, -⟩ := hp i
    change -1 - s ≤ x.1 i - z.1 i ∧ x.1 i - z.1 i ≤ 1 - s
    constructor <;> linarith

/-- `(K_s × [-1, 1] ^ m) + (-(K_s × [-1, 1] ^ m)) = 2 • (H × [-1, 1] ^ m)`. -/
theorem hexK_prod_add_neg {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 21) (m : ℕ) :
    hexK s ×ˢ cube m + -(hexK s ×ˢ cube m) = (2 : ℝ) • (hexH ×ˢ cube m) := by
  ext w
  rw [mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_neg] at hy
    refine ⟨(1 / 2 : ℝ) • (x + y), ⟨fun i => ?_, fun i => ?_⟩, by simp [smul_smul]⟩
    · have h := hexK_sub_mem hx.1 hy.1 i
      change |x.1.1 i - -y.1.1 i| ≤ 2 at h
      change |1 / 2 * (x.1.1 i + y.1.1 i)| ≤ 1
      rw [sub_neg_eq_add] at h
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    · have h1 := abs_le.1 (hx.2 i)
      have h2 := abs_le.1 (hy.2 i)
      change -1 ≤ -y.2 i ∧ -y.2 i ≤ 1 at h2
      change |1 / 2 * (x.2 i + y.2 i)| ≤ 1
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨x, hx, hxz⟩ := exists_hexK_sub hs hs' (z := (2 : ℝ) • h.1) fun i => by
      change |2 * h.1.1 i| ≤ 2
      rw [abs_mul, abs_two]
      linarith [hh.1 i]
    refine ⟨(x, h.2), ⟨hx, hh.2⟩, (2 : ℝ) • h - (x, h.2), ?_, by simp⟩
    rw [Set.mem_neg]
    refine ⟨?_, fun i => ?_⟩
    · simpa using hxz
    · change |-(2 * h.2 i - h.2 i)| ≤ 1
      rw [abs_neg, show 2 * h.2 i - h.2 i = h.2 i by ring]
      exact hh.2 i

/-! ### `K_s` is close to `H` -/

lemma smul_hexH_subset {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (m : ℕ) :
    (1 - s) • (hexH ×ˢ cube m) ⊆ hexK s ×ˢ cube m := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 (hx.1 i)
    change -1 - s ≤ (1 - s) * x.1.1 i ∧ (1 - s) * x.1.1 i ≤ 1 - s
    constructor <;> nlinarith
  · change |(1 - s) * x.2 i| ≤ 1
    rw [abs_mul, abs_of_pos (by linarith)]
    have h := hx.2 i
    nlinarith [abs_nonneg (x.2 i)]

lemma hexK_subset_smul {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    hexK s ×ˢ cube m ⊆ (1 + s) • (hexH ×ˢ cube m) := by
  intro x hx
  have hpos : (0 : ℝ) < 1 + s := by linarith
  refine ⟨(1 + s)⁻¹ • x, ⟨fun i => ?_, fun i => ?_⟩, by simp [smul_smul, hpos.ne']⟩
  · obtain ⟨h1, h2⟩ := hx.1 i
    change |(1 + s)⁻¹ * x.1.1 i| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, abs_le]
    constructor <;> linarith
  · change |(1 + s)⁻¹ * x.2 i| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
    linarith [show |x.2 i| ≤ 1 from hx.2 i]

/-! ### Transfer to `ℝ ^ d` -/

lemma finrank_plane : Module.finrank ℝ plane = 2 := by
  let e : plane ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x.1 0, x.1 1]
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun a x => by ext i; fin_cases i <;> rfl
      invFun := fun y => pt 0 (y 0) (y 1)
      left_inv := fun x => by
        have hx : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
        ext i
        fin_cases i
        · simp [pt]
        · simp [pt]
        · simp [pt]
          linarith
      right_inv := fun y => by ext i; fin_cases i <;> simp [pt] }
  rw [e.finrank_eq]
  simp

/-- Some linear isomorphism of `plane × ℝ ^ m` onto `ℝ ^ (m + 2)`. -/
noncomputable def toEuclid (m : ℕ) : (plane × (Fin m → ℝ)) ≃L[ℝ] Euc (m + 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_plane, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      add_comm])

/-- `H × [-1, 1] ^ m` in `ℝ ^ (m + 2)`. -/
noncomputable def bodyH (m : ℕ) : Set (Euc (m + 2)) :=
  toEuclid m '' (hexH ×ˢ cube m)

/-- `K_s × [-1, 1] ^ m` in `ℝ ^ (m + 2)`. -/
noncomputable def bodyK (m : ℕ) (s : ℝ) : Set (Euc (m + 2)) :=
  toEuclid m '' (hexK s ×ˢ cube m)

lemma isBody_bodyH (m : ℕ) : IsBody (bodyH m) := (isBody_hexH.prod (isBody_cube m)).image _

lemma isBody_bodyK (m : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : IsBody (bodyK m s) :=
  ((isBody_hexK h0 h1).prod (isBody_cube m)).image _

lemma coin_bodyH (m : ℕ) : coin (bodyH m) ≤ 12 * 2 ^ m :=
  (coin_linear_image (toEuclid m).toLinearEquiv).trans_le (coin_hexH_prod_cube_le m)

lemma coin_bodyK (m : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 21) :
    49 / 4 * 2 ^ m ≤ coin (bodyK m s) :=
  (le_coin_hexK_prod_cube m hs hs').trans_eq
    (coin_linear_image (toEuclid m).toLinearEquiv).symm

lemma gap (m : ℕ) : (12 : ℝ) * 2 ^ m < 49 / 4 * 2 ^ m := by
  have : (0 : ℝ) < 2 ^ m := by positivity
  linarith

lemma smul_bodyH_subset (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    (1 - s) • bodyH m ⊆ bodyK m s := by
  rw [bodyH, ← image_smul_set]
  exact image_mono (smul_hexH_subset hs hs' m)

lemma bodyK_subset_smul (m : ℕ) {s : ℝ} (hs : 0 ≤ s) : bodyK m s ⊆ (1 + s) • bodyH m := by
  rw [bodyH, ← image_smul_set]
  exact image_mono (hexK_subset_smul hs m)

lemma zero_mem_bodyH (m : ℕ) : 0 ∈ bodyH m :=
  ⟨0, ⟨fun i => by simp, fun i => by simp⟩, map_zero _⟩

lemma zero_mem_bodyK (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : 0 ∈ bodyK m s :=
  smul_bodyH_subset m hs hs' ⟨0, zero_mem_bodyH m, smul_zero _⟩

/-- **Theorem 1, part 1, quantitative form for the Banach–Mazur distance.** In every dimension
`d ≥ 2` there is a convex body `H` with covering index at most `12 * 2 ^ (d - 2)` such that
convex bodies arbitrarily close to `H` have covering index at least `(49 / 4) * 2 ^ (d - 2)`. -/
theorem coin_jump_banachMazur {d : ℕ} (hd : 2 ≤ d) :
    ∃ H : ConvexBody (Euc d), (interior (H : Set (Euc d))).Nonempty ∧
      coin (H : Set (Euc d)) ≤ 12 * 2 ^ (d - 2) ∧
      ∀ δ : ℝ, 1 < δ → ∃ K : ConvexBody (Euc d),
        (interior (K : Set (Euc d))).Nonempty ∧
        bmDist (H : Set (Euc d)) K < δ ∧
        bmDist (K : Set (Euc d)) H < δ ∧
        49 / 4 * 2 ^ (d - 2) ≤ coin (K : Set (Euc d)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨(isBody_bodyH m).toConvexBody, (isBody_bodyH m).interior, coin_bodyH m,
    fun δ hδ => ?_⟩
  have hδ' : 0 < (δ - 1) / (δ + 1) := div_pos (by linarith) (by linarith)
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hδ' (show (0 : ℝ) < 1 / 21 by norm_num))
  have h1 : s < 1 / 21 := hs'.trans_le (min_le_right _ _)
  have h2 : (1 + s) / (1 - s) < δ := by
    have := hs'.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hK := isBody_bodyK m hs.le (by linarith)
  have z1 := zero_mem_bodyH m
  have z2 := zero_mem_bodyK m hs.le (show s < 1 by linarith)
  have p1 : 0 < 1 - s := by linarith
  have p2 : 0 < 1 + s := by linarith
  have i1 := smul_bodyH_subset m hs.le (show s < 1 by linarith)
  have i2 := bodyK_subset_smul m hs.le
  refine ⟨hK.toConvexBody, hK.interior, lt_of_le_of_lt ?_ h2, lt_of_le_of_lt ?_ h2,
    coin_bodyK m hs h1⟩
  · have := bmDist_le (K := bodyH m) (L := bodyK m s) (a := (1 + s)⁻¹) (b := (1 - s)⁻¹) z1 z2
      (by positivity) (inv_anti₀ p1 (by linarith)) (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := i2 hx
        simpa [smul_smul, p2.ne'] using hy)
      (fun x hx => ⟨(1 - s) • x, i1 (smul_mem_smul_set hx), by simp [smul_smul, p1.ne']⟩)
    exact this.trans_eq (by field_simp)
  · exact bmDist_le z2 z1 p1 (by linarith) i1 i2

/-- **Theorem 1, part 1.** For every `d ≥ 2` the covering index is not upper semicontinuous on
the `d`-dimensional convex bodies with the Banach–Mazur distance. -/
theorem not_upperSemicontinuous_banachMazur {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∀ H : ConvexBody (Euc d), (interior (H : Set (Euc d))).Nonempty →
      ∀ y : ℝ, coin (H : Set (Euc d)) < y → ∃ δ : ℝ, 1 < δ ∧
        ∀ K : ConvexBody (Euc d), (interior (K : Set (Euc d))).Nonempty →
          bmDist (H : Set (Euc d)) K < δ →
          coin (K : Set (Euc d)) < y := by
  intro h
  obtain ⟨H, hH, h1, h2⟩ := coin_jump_banachMazur hd
  obtain ⟨δ, hδ, h3⟩ := h H hH _ (h1.trans_lt (gap (d - 2)))
  obtain ⟨K, hK, h4, -, h5⟩ := h2 δ hδ
  exact absurd (h3 K hK h4) (not_lt.2 h5)

/-- **Theorem 1, part 1, for the Hausdorff distance.** For every `d ≥ 2` the covering index is
not upper semicontinuous on the `d`-dimensional convex bodies with the Hausdorff distance. -/
theorem not_upperSemicontinuousOn_hausdorff {d : ℕ} (hd : 2 ≤ d) :
    ¬ UpperSemicontinuousOn
      (fun K : ConvexBody (Euc d) =>
        coin (K : Set (Euc d)))
      {K | (interior (K : Set (Euc d))).Nonempty} := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  intro h
  have h1 := h (isBody_bodyH m).toConvexBody (isBody_bodyH m).interior (49 / 4 * 2 ^ m)
    ((coin_bodyH m).trans_lt (gap m))
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨R, hR⟩ := (isBody_bodyH m).compact.isBounded.exists_norm_le
  have hR' : 0 < |R| + 1 := by positivity
  obtain ⟨s, hs, hs'⟩ := exists_between
    (lt_min (div_pos hε hR') (show (0 : ℝ) < 1 / 21 by norm_num))
  have h3 : s < 1 / 21 := hs'.trans_le (min_le_right _ _)
  have h4 : s * (|R| + 1) < ε := (lt_div_iff₀ hR').1 (hs'.trans_le (min_le_left _ _))
  have hK := isBody_bodyK m hs.le (show s < 1 by linarith)
  have hb : ∀ x ∈ bodyH m, s * ‖x‖ ≤ s * (|R| + 1) := fun x hx =>
    mul_le_mul_of_nonneg_left (by linarith [hR x hx, le_abs_self R]) hs.le
  refine absurd (h2 (a := hK.toConvexBody) ⟨?_, hK.interior⟩) (not_lt.2 (coin_bodyK m hs h3))
  refine lt_of_le_of_lt ?_ h4
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, hy, rfl⟩ := bodyK_subset_smul m hs.le hx
    refine ⟨y, hy, le_trans (le_of_eq ?_) (hb y hy)⟩
    rw [dist_eq_norm]
    change ‖(1 + s) • y - y‖ = _
    rw [show (1 + s) • y - y = s • y by rw [add_smul, one_smul, add_sub_cancel_left], norm_smul,
      Real.norm_of_nonneg hs.le]
  · refine ⟨(1 - s) • x, smul_bodyH_subset m hs.le (by linarith) (smul_mem_smul_set hx),
      le_trans (le_of_eq ?_) (hb x hx)⟩
    rw [dist_eq_norm, show x - (1 - s) • x = s • x by rw [sub_smul, one_smul, sub_sub_cancel],
      norm_smul, Real.norm_of_nonneg hs.le]

/-! ### Minkowski sums -/

lemma coin_bodyK_add_neg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 21) :
    coin (bodyK m s + -bodyK m s) ≤ 12 * 2 ^ m := by
  have h : bodyK m s + -bodyK m s = (2 : ℝ) • bodyH m := by
    rw [bodyK, bodyH, ← image_smul_set, ← hexK_prod_add_neg hs hs' m, image_add, image_neg]
  rw [h, coin_smul two_ne_zero]
  exact coin_bodyH m

/-- **Theorem 1, part 2, for `K` and `-K`.** For every `d ≥ 2` there is a `d`-dimensional convex
body `K` with `coin (K + (-K)) < coin K = coin (-K)`. -/
theorem exists_coin_add_neg_lt {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ConvexBody (Euc d), (interior (K : Set (Euc d))).Nonempty ∧
      coin ((K : Set (Euc d)) + -(K : Set (Euc d))) <
        coin (K : Set (Euc d)) ∧
      coin (-(K : Set (Euc d))) =
        coin (K : Set (Euc d)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hK := isBody_bodyK m (s := 1 / 42) (by norm_num) (by norm_num)
  exact ⟨hK.toConvexBody, hK.interior,
    ((coin_bodyK_add_neg m (by norm_num) (by norm_num)).trans_lt (gap m)).trans_le
      (coin_bodyK m (by norm_num) (by norm_num)), coin_neg⟩

/-- **Theorem 1, part 2.** For every `d ≥ 2` and every number `n ≥ 2` of summands there are
`d`-dimensional convex bodies `K_1, …, K_n` such that the covering index of `K_1 + ⋯ + K_n` is
smaller than the covering index of every `K_i`. -/
theorem exists_coin_sum_lt {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∃ K : Fin n → ConvexBody (Euc d),
      (∀ i, (interior (K i : Set (Euc d))).Nonempty) ∧
      ∀ i, coin ((∑ j, K j : ConvexBody (Euc d)) :
        Set (Euc d)) < coin (K i : Set (Euc d)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : (k : ℝ≥0) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have hK := isBody_bodyK m (s := 1 / 42) (by norm_num) (by norm_num)
  have hK' : IsBody (-bodyK m (1 / 42)) := by
    have := hK.image (ContinuousLinearEquiv.neg ℝ)
    rwa [show (ContinuousLinearEquiv.neg ℝ : _ ≃L[ℝ] Euc (m + 2)) ''
      bodyK m (1 / 42) = -bodyK m (1 / 42) from by ext x; simp] at this
  have hc := coin_bodyK m (s := 1 / 42) (by norm_num) (by norm_num)
  have hsum : ((∑ j, (Fin.cons hK'.toConvexBody fun _ : Fin k => (k : ℝ≥0)⁻¹ • hK.toConvexBody :
      Fin (k + 1) → ConvexBody (Euc (m + 2))) j :
        ConvexBody (Euc (m + 2))) : Set (Euc (m + 2))) =
      bodyK m (1 / 42) + -bodyK m (1 / 42) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, mul_inv_cancel₀ hk, one_smul, ConvexBody.coe_add]
    exact add_comm _ _
  have hlt := ((coin_bodyK_add_neg m (s := 1 / 42) (by norm_num) (by norm_num)).trans_lt
    (gap m)).trans_le hc
  have hk0 : ((k : ℝ≥0)⁻¹ : ℝ) ≠ 0 := by
    have := inv_ne_zero hk
    exact_mod_cast this
  refine ⟨Fin.cons hK'.toConvexBody fun _ => (k : ℝ≥0)⁻¹ • hK.toConvexBody, fun i => ?_,
    fun i => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hK'.interior
    · simp only [Fin.cons_succ]
      rw [ConvexBody.coe_smul', IsBody.coe_toConvexBody]
      have := (hK.image (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hk0))).interior
      exact this
  · rw [hsum]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hlt.trans_eq coin_neg.symm
    · simp only [Fin.cons_succ]
      rw [ConvexBody.coe_smul', IsBody.coe_toConvexBody]
      exact hlt.trans_eq (coin_smul hk0).symm

end CoveringIndexConvexBodies
