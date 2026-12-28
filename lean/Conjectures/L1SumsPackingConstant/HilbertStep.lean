import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The choice of the next step in `ℝ ⊕₂ H`

This module contains Step 1 of Lemma 5 of the written proof, as a statement on a family of points
`(r d, s d)` of `ℝ × H`, where `H` is a real inner product space. The radius `R` is the positive
number with `R² = 4 / 3`. The result is a vector `(a, v)` of length `R` with `a ≥ 1` such that
all sums `(a + r d, s d + v)` have length at least 2, and such that a sum with first coordinate
less than `R` has a second component of length at most `√3` times the first coordinate.
-/

open Set

namespace L1SumsPackingConstant

/-- The function `f` of the written proof. -/
noncomputable def f (a : ℝ) : ℝ := a / 2 + √(1 - 3 * a ^ 2 / 4)

theorem f_one : f 1 = 1 := by
  have : √((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
  rw [f, show (1 : ℝ) - 3 * 1 ^ 2 / 4 = (1 / 2) ^ 2 by norm_num, this]
  norm_num

theorem f_of_sq {a : ℝ} (h : a ^ 2 = 4 / 3) : f a = a / 2 := by
  rw [f, h]; norm_num

/-- The function `f` decreases with slope at most `-1` on `[1, 2 / √3]`. -/
theorem f_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ^ 2 ≤ 4 / 3) :
    f b ≤ f a - (b - a) := by
  have hx : √(1 - 3 * a ^ 2 / 4) ^ 2 = 1 - 3 * a ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hy : √(1 - 3 * b ^ 2 / 4) ^ 2 = 1 - 3 * b ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hx0 := Real.sqrt_nonneg (1 - 3 * a ^ 2 / 4)
  have hy0 := Real.sqrt_nonneg (1 - 3 * b ^ 2 / 4)
  unfold f
  set x := √(1 - 3 * a ^ 2 / 4)
  set y := √(1 - 3 * b ^ 2 / 4)
  have hx1 : x ≤ 1 / 2 := by nlinarith
  have hy1 : y ≤ 1 / 2 := by nlinarith
  suffices h : 3 / 2 * (b - a) ≤ x - y by linarith
  have h1 : 3 / 2 * (b - a) ≤ (x - y) * (x + y) := by nlinarith
  have hxy : 0 ≤ x - y := by nlinarith
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- **Lemma 4.** A point `(r, s)` of length at least `2 / √3` with `r ≥ f(a)` is far enough from
`-(a, v)`. -/
theorem far_of_f_le {a r : ℝ} {s v : H} (ha : 1 ≤ a) (hv : a ^ 2 + ‖v‖ ^ 2 = 4 / 3)
    (hr : 0 ≤ r) (hs : 4 / 3 ≤ r ^ 2 + ‖s‖ ^ 2) (hf : f a ≤ r) :
    4 ≤ (a + r) ^ 2 + ‖s + v‖ ^ 2 := by
  rcases le_or_gt 1 r with h1 | h1
  · nlinarith [sq_nonneg ‖s + v‖]
  have hb0 := norm_nonneg v
  have hσ0 := norm_nonneg s
  have htri : (‖s‖ - ‖v‖) ^ 2 ≤ ‖s + v‖ ^ 2 := by
    rw [← sq_abs]
    have := abs_norm_sub_norm_le s (-v)
    rw [norm_neg, sub_neg_eq_add] at this
    gcongr
  have hg : √(1 - 3 * a ^ 2 / 4) ^ 2 = 1 - 3 * a ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hg0 := Real.sqrt_nonneg (1 - 3 * a ^ 2 / 4)
  unfold f at hf
  set g := √(1 - 3 * a ^ 2 / 4)
  set b := ‖v‖
  set σ := ‖s‖
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ S ^ 2 = 4 / 3 - r ^ 2 :=
    ⟨√(4 / 3 - r ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  have hbS : b ≤ S := by
    refine le_of_sq_le_sq ?_ hS0
    nlinarith
  have hSσ : S ≤ σ := by
    refine le_of_sq_le_sq ?_ hσ0
    linarith
  have hg1 : g ≤ 1 / 2 := by nlinarith
  have hra : 2 / 3 ≤ r * a := by
    have h2 : (a / 2 + g) * a ≤ r * a := by gcongr
    nlinarith
  have hkey : S * b ≤ r * a - 2 / 3 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have h3 : g ^ 2 ≤ (r - a / 2) ^ 2 := by
      have : g ≤ r - a / 2 := by linarith
      gcongr
    have h4 : (S * b) ^ 2 = (4 / 3 - r ^ 2) * (4 / 3 - a ^ 2) := by
      rw [mul_pow, hS]; congr 1; linarith
    rw [h4]
    nlinarith
  have h5 : (S - b) ^ 2 ≤ (σ - b) ^ 2 := by
    have : 0 ≤ S - b := by linarith
    gcongr
  nlinarith

/-- The inequality behind (3.8) of the written proof. The numbers `x` and `y` are the weights,
`n₁` and `n₂` the squared lengths of `s₁` and `s₂`, and `T` is the squared distance of these
vectors. -/
theorem claim_scalar {r₁ r₂ n₁ n₂ T x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1)
    (h₁ : 4 / 3 ≤ r₁ ^ 2 + n₁) (h₂ : 4 / 3 ≤ r₂ ^ 2 + n₂)
    (h36 : 3 * (r₁ + r₂) ^ 2 + (r₂ - r₁) ^ 2 < 4) (hT : T ≤ 3 * (r₁ + r₂) ^ 2)
    (hC : 0 ≤ x * ((4 - 4 / 3 - (r₁ ^ 2 + n₁)) / 2 - (r₁ + r₂) * r₁) +
      y * ((4 - 4 / 3 - (r₂ ^ 2 + n₂)) / 2 - (r₁ + r₂) * r₂)) :
    (x * ((4 - 4 / 3 - (r₁ ^ 2 + n₁)) / 2 - (r₁ + r₂) * r₁) +
      y * ((4 - 4 / 3 - (r₂ ^ 2 + n₂)) / 2 - (r₁ + r₂) * r₂)) ^ 2 ≤
    (4 / 3 - (r₁ + r₂) ^ 2) * (x * n₁ + y * n₂ - x * y * T) := by
  set C := x * ((4 - 4 / 3 - (r₁ ^ 2 + n₁)) / 2 - (r₁ + r₂) * r₁) +
      y * ((4 - 4 / 3 - (r₂ ^ 2 + n₂)) / 2 - (r₁ + r₂) * r₂) with hCdef
  have hw : 0 < 4 / 3 - (r₁ + r₂) ^ 2 := by nlinarith [sq_nonneg (r₂ - r₁)]
  have hx1 := mul_le_mul_of_nonneg_left h₁ hx
  have hy1 := mul_le_mul_of_nonneg_left h₂ hy
  have hC1 : C ≤ 2 / 3 - (r₁ + r₂) * (x * r₁ + y * r₂) := by
    rw [hCdef]; linarith
  have hC2 : C ^ 2 ≤ (2 / 3 - (r₁ + r₂) * (x * r₁ + y * r₂)) ^ 2 := by gcongr
  have hn : 4 / 3 - (x * r₁ ^ 2 + y * r₂ ^ 2) - x * y * T ≤ x * n₁ + y * n₂ - x * y * T := by
    linarith
  have hn' := mul_le_mul_of_nonneg_left hn hw.le
  refine hC2.trans (le_trans ?_ hn')
  -- now only the weights, `r₁`, `r₂` and `T` occur
  have hxy0 : 0 ≤ x * y := mul_nonneg hx hy
  have hT' : 0 ≤ (4 / 3 - (r₁ + r₂) ^ 2) * (x * y) * (4 - (r₂ - r₁) ^ 2 - T) :=
    mul_nonneg (mul_nonneg hw.le hxy0) (by linarith)
  have hlast : 0 ≤ (y - x) ^ 2 * (4 - 3 * (r₁ + r₂) ^ 2 - (r₂ - r₁) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hy' : y = 1 - x := by linarith
  subst hy'
  linarith

/-- The claim in Case 3: the slice of the ball at height `r₁ + r₂` contains a point that
satisfies both linear conditions. -/
theorem claim [FiniteDimensional ℝ H] {r₁ r₂ : ℝ} {s₁ s₂ : H}
    (h₁ : 4 / 3 ≤ r₁ ^ 2 + ‖s₁‖ ^ 2) (h₂ : 4 / 3 ≤ r₂ ^ 2 + ‖s₂‖ ^ 2)
    (h36 : 3 * (r₁ + r₂) ^ 2 + (r₂ - r₁) ^ 2 < 4) (hT : ‖s₁ - s₂‖ ^ 2 ≤ 3 * (r₁ + r₂) ^ 2) :
    ∃ v : H, (r₁ + r₂) ^ 2 + ‖v‖ ^ 2 ≤ 4 / 3 ∧
      (4 - 4 / 3 - (r₁ ^ 2 + ‖s₁‖ ^ 2)) / 2 - (r₁ + r₂) * r₁ ≤ inner ℝ s₁ v ∧
      (4 - 4 / 3 - (r₂ ^ 2 + ‖s₂‖ ^ 2)) / 2 - (r₁ + r₂) * r₂ ≤ inner ℝ s₂ v := by
  have hw : 0 < 4 / 3 - (r₁ + r₂) ^ 2 := by nlinarith [sq_nonneg (r₂ - r₁)]
  obtain ⟨w, hw0, hw2⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = 4 / 3 - (r₁ + r₂) ^ 2 :=
    ⟨√(4 / 3 - (r₁ + r₂) ^ 2), Real.sqrt_pos.2 hw, Real.sq_sqrt hw.le⟩
  by_contra! hcon
  have hscal := @claim_scalar r₁ r₂ (‖s₁‖ ^ 2) (‖s₂‖ ^ 2) (‖s₁ - s₂‖ ^ 2)
  set c₁ := (4 - 4 / 3 - (r₁ ^ 2 + ‖s₁‖ ^ 2)) / 2 - (r₁ + r₂) * r₁
  set c₂ := (4 - 4 / 3 - (r₂ ^ 2 + ‖s₂‖ ^ 2)) / 2 - (r₁ + r₂) * r₂
  have : ProperSpace H := FiniteDimensional.proper_real H
  let L : H →L[ℝ] ℝ × ℝ := (innerSL ℝ s₁).prod (innerSL ℝ s₂)
  have hLv : ∀ v, L v = (inner ℝ s₁ v, inner ℝ s₂ v) := fun v => rfl
  have hdisj : Disjoint (L '' Metric.closedBall 0 w) (Ici c₁ ×ˢ Ici c₂) := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff] at hv
    refine absurd (hcon v ?_ h1) (not_lt.2 h2)
    have : ‖v‖ ^ 2 ≤ w ^ 2 := by gcongr
    linarith
  obtain ⟨F, u, u', hF1, hu, hF2⟩ := geometric_hahn_banach_compact_closed
    ((convex_closedBall (0 : H) w).is_linear_image L.toLinearMap.isLinear)
    ((isCompact_closedBall 0 w).image L.continuous)
    ((convex_Ici c₁).prod (convex_Ici c₂)) (isClosed_Ici.prod isClosed_Ici) hdisj
  obtain ⟨x, hx⟩ : ∃ x, x = F (1, 0) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = F (0, 1) := ⟨_, rfl⟩
  have hF : ∀ p q : ℝ, F (p, q) = p * x + q * y := by
    intro p q
    have : ((p, q) : ℝ × ℝ) = p • (1, 0) + q • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul]
  have hc := hF2 (c₁, c₂) ⟨self_mem_Ici, self_mem_Ici⟩
  rw [hF] at hc
  have hx0 : 0 ≤ x := by
    by_contra! hneg
    have h := hF2 (c₁ + (c₁ * x + c₂ * y - u') / (-x), c₂)
      ⟨by simp only [mem_Ici]; linarith [div_pos (sub_pos.2 hc) (neg_pos.2 hneg)], self_mem_Ici⟩
    rw [hF, add_mul, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hneg.ne] at h
    linarith
  have hy0 : 0 ≤ y := by
    by_contra! hneg
    have h := hF2 (c₁, c₂ + (c₁ * x + c₂ * y - u') / (-y))
      ⟨self_mem_Ici, by simp only [mem_Ici]; linarith [div_pos (sub_pos.2 hc) (neg_pos.2 hneg)]⟩
    rw [hF, add_mul, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hneg.ne] at h
    linarith
  -- evaluation at the point of the ball in the direction of `x s₁ + y s₂`
  obtain ⟨m, hm⟩ : ∃ m, m = x • s₁ + y • s₂ := ⟨_, rfl⟩
  have hball : w * ‖m‖ < c₁ * x + c₂ * y := by
    have hv : (w / ‖m‖) • m ∈ Metric.closedBall (0 : H) w := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne ‖m‖ 0 with h | h
      · rw [h, mul_zero]; exact hw0.le
      · rw [div_mul_cancel₀ _ h]
    have h1 := hF1 _ (mem_image_of_mem L hv)
    rw [hLv, hF, mul_comm _ x, mul_comm _ y, ← real_inner_smul_left, ← real_inner_smul_left,
      ← inner_add_left, ← hm, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : w / ‖m‖ * ‖m‖ ^ 2 = w * ‖m‖ := by
      rcases eq_or_ne ‖m‖ 0 with h | h
      · simp [h]
      · field_simp
    linarith
  have hxy : 0 < x + y := by
    rcases (add_nonneg hx0 hy0).eq_or_lt with h | h
    · have hx' : x = 0 := by linarith
      have hy' : y = 0 := by linarith
      rw [hm, hx', hy'] at hball
      simp at hball
    · exact h
  have hC : 0 < c₁ * x + c₂ * y := (by positivity : 0 ≤ w * ‖m‖).trans_lt hball
  have hs := hscal (x := x / (x + y)) (y := y / (x + y)) (by positivity) (by positivity)
    (by field_simp) h₁ h₂ h36 hT
  have e1 : x / (x + y) * c₁ + y / (x + y) * c₂ = (c₁ * x + c₂ * y) / (x + y) := by
    field_simp
  have hmn : ‖m‖ ^ 2 = x ^ 2 * ‖s₁‖ ^ 2 + 2 * (x * y) * inner ℝ s₁ s₂ + y ^ 2 * ‖s₂‖ ^ 2 := by
    rw [hm, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hx0, Real.norm_of_nonneg hy0]
    ring
  have e2 : x / (x + y) * ‖s₁‖ ^ 2 + y / (x + y) * ‖s₂‖ ^ 2 -
      x / (x + y) * (y / (x + y)) * ‖s₁ - s₂‖ ^ 2 = ‖m‖ ^ 2 / (x + y) ^ 2 := by
    rw [hmn, norm_sub_sq_real]
    field_simp
    ring
  rw [e1, e2] at hs
  have hs' := hs (by positivity)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity), ← hw2,
    ← mul_pow] at hs'
  exact absurd (pow_lt_pow_left₀ hball (by positivity) two_ne_zero) (not_lt.2 hs')

/-- For `a ^ 2 + ‖v‖ ^ 2 = 4 / 3`, the condition on the length of a sum is linear in `(a, v)`. -/
theorem four_le_iff {a r : ℝ} {s v : H} (h : a ^ 2 + ‖v‖ ^ 2 = 4 / 3) :
    4 ≤ (a + r) ^ 2 + ‖s + v‖ ^ 2 ↔
      (4 - 4 / 3 - (r ^ 2 + ‖s‖ ^ 2)) / 2 ≤ a * r + inner ℝ s v := by
  rw [norm_add_sq_real]
  constructor <;> intro h' <;> linarith

/-- Among the points of the ball of squared radius `4 / 3` that satisfy two linear conditions with
nonnegative first coefficients, there is one with the largest first coordinate, and it lies on
the sphere. -/
theorem exists_highest [FiniteDimensional ℝ H] {r₁ r₂ k₁ k₂ h₀ : ℝ} {s₁ s₂ v₀ : H}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h1 : 1 ≤ h₀) (hv₀ : h₀ ^ 2 + ‖v₀‖ ^ 2 ≤ 4 / 3)
    (hc₁ : k₁ ≤ h₀ * r₁ + inner ℝ s₁ v₀) (hc₂ : k₂ ≤ h₀ * r₂ + inner ℝ s₂ v₀) :
    ∃ (a : ℝ) (v : H), h₀ ≤ a ∧ a ^ 2 + ‖v‖ ^ 2 = 4 / 3 ∧
      k₁ ≤ a * r₁ + inner ℝ s₁ v ∧ k₂ ≤ a * r₂ + inner ℝ s₂ v ∧
      ∀ (a' : ℝ) (v' : H), a' ^ 2 + ‖v'‖ ^ 2 ≤ 4 / 3 → k₁ ≤ a' * r₁ + inner ℝ s₁ v' →
        k₂ ≤ a' * r₂ + inner ℝ s₂ v' → a' ≤ a := by
  let K : Set (ℝ × H) := {x | x.1 ^ 2 + ‖x.2‖ ^ 2 ≤ 4 / 3 ∧
    k₁ ≤ x.1 * r₁ + inner ℝ s₁ x.2 ∧ k₂ ≤ x.1 * r₂ + inner ℝ s₂ x.2}
  have : ProperSpace H := FiniteDimensional.proper_real H
  have hKc : IsClosed K := by
    have e₁ : IsClosed {x : ℝ × H | x.1 ^ 2 + ‖x.2‖ ^ 2 ≤ 4 / 3} :=
      isClosed_le (by fun_prop) continuous_const
    have e₂ : IsClosed {x : ℝ × H | k₁ ≤ x.1 * r₁ + inner ℝ s₁ x.2} :=
      isClosed_le continuous_const (by fun_prop)
    have e₃ : IsClosed {x : ℝ × H | k₂ ≤ x.1 * r₂ + inner ℝ s₂ x.2} :=
      isClosed_le continuous_const (by fun_prop)
    exact e₁.inter (e₂.inter e₃)
  have hKb : K ⊆ Metric.closedBall 0 2 := by
    rintro ⟨a, v⟩ ⟨h, -⟩
    simp only at h
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs]
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖v‖]) (by norm_num),
      le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by norm_num)⟩
  have hKcomp : IsCompact K := (isCompact_closedBall 0 2).of_isClosed_subset hKc hKb
  have h0K : (h₀, v₀) ∈ K := ⟨hv₀, hc₁, hc₂⟩
  obtain ⟨⟨a, v⟩, ⟨hq, hq₁, hq₂⟩, hmax⟩ :=
    hKcomp.exists_isMaxOn ⟨_, h0K⟩ continuous_fst.continuousOn
  have hmax' : ∀ a' v', (a', v') ∈ K → a' ≤ a := fun a' v' h => hmax h
  simp only at hq hq₁ hq₂
  have hha : h₀ ≤ a := hmax' _ _ h0K
  have ha0 : 0 < a := by linarith
  -- the maximal point has length `R`
  have hlen : a ^ 2 + ‖v‖ ^ 2 = 4 / 3 := by
    by_contra hne
    have hlt : a ^ 2 < 4 / 3 - ‖v‖ ^ 2 := by
      have := lt_of_le_of_ne hq hne
      linarith
    have hlt' : a < √(4 / 3 - ‖v‖ ^ 2) := Real.lt_sqrt_of_sq_lt hlt
    refine absurd (hmax' (√(4 / 3 - ‖v‖ ^ 2)) v ⟨?_, ?_, ?_⟩) (not_le.2 hlt')
    · simp only
      rw [Real.sq_sqrt (by nlinarith)]
      linarith
    · simp only
      have := mul_le_mul_of_nonneg_right hlt'.le hr₁
      linarith
    · simp only
      have := mul_le_mul_of_nonneg_right hlt'.le hr₂
      linarith
  exact ⟨a, v, hha, hlen, hq₁, hq₂, fun a' v' h h' h'' => hmax' a' v' ⟨h, h', h''⟩⟩

/-- If the first condition is strict at a point `(a, v)` of the sphere with `a < R`, and `(R, 0)`
satisfies the second one, then both conditions hold at a higher point of the ball. -/
theorem exists_higher {R a r₁ r₂ k₁ k₂ : ℝ} {s₁ s₂ v : H} (hR0 : 0 < R) (hR : R ^ 2 = 4 / 3)
    (haR : a < R) (hlen : a ^ 2 + ‖v‖ ^ 2 = 4 / 3) (hstrict : k₁ < a * r₁ + inner ℝ s₁ v)
    (hq₂ : k₂ ≤ a * r₂ + inner ℝ s₂ v) (hge : k₂ ≤ R * r₂) :
    ∃ (a' : ℝ) (v' : H), a < a' ∧ a' ^ 2 + ‖v'‖ ^ 2 ≤ 4 / 3 ∧
      k₁ ≤ a' * r₁ + inner ℝ s₁ v' ∧ k₂ ≤ a' * r₂ + inner ℝ s₂ v' := by
  -- move from `(a, v)` a little towards `(R, 0)`
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      k₁ ≤ (1 - t) * (a * r₁ + inner ℝ s₁ v) + t * (R * r₁) := by
    set A := a * r₁ + inner ℝ s₁ v
    rcases le_or_gt k₁ (R * r₁) with h | h
    · exact ⟨1, one_pos, le_rfl, by linarith⟩
    · have hd : 0 < A - R * r₁ := by linarith
      refine ⟨(A - k₁) / (A - R * r₁), div_pos (by linarith) hd,
        (div_le_one hd).2 (by linarith), le_of_eq ?_⟩
      have : (A - k₁) / (A - R * r₁) * (A - R * r₁) = A - k₁ := div_mul_cancel₀ _ hd.ne'
      linarith
  refine ⟨(1 - t) * a + t * R, (1 - t) • v, ?_, ?_, ?_, ?_⟩
  · have h13 := mul_pos ht0 (sub_pos.2 haR)
    linarith
  · rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t)]
    have hav : a * R ≤ 4 / 3 := by
      have := mul_le_mul_of_nonneg_right haR.le hR0.le
      linarith
    have h8 := mul_nonneg (mul_nonneg ht0.le (by linarith : 0 ≤ 1 - t))
      (by linarith : 0 ≤ 4 / 3 - a * R)
    have h9 : ((1 - t) * a + t * R) ^ 2 + ((1 - t) * ‖v‖) ^ 2 =
        (1 - t) ^ 2 * (a ^ 2 + ‖v‖ ^ 2) + 2 * (t * (1 - t)) * (a * R) + t ^ 2 * R ^ 2 := by
      ring
    rw [h9, hlen, hR]
    linarith
  · rw [real_inner_smul_right]; linarith
  · rw [real_inner_smul_right]
    have h10 := mul_le_mul_of_nonneg_left hq₂ (by linarith : 0 ≤ 1 - t)
    have h11 := mul_le_mul_of_nonneg_left hge ht0.le
    linarith

/-- Case 3 of Step 1 for a finite-dimensional space: one vector works for the two critical points,
and its first coordinate is at least `r₁ + r₂`. -/
theorem case_three [FiniteDimensional ℝ H] {R r₁ r₂ : ℝ} {s₁ s₂ : H} (hR0 : 0 < R)
    (hR : R ^ 2 = 4 / 3) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (h1 : 1 ≤ r₁ + r₂)
    (h₁ : 4 / 3 ≤ r₁ ^ 2 + ‖s₁‖ ^ 2) (h₂ : 4 / 3 ≤ r₂ ^ 2 + ‖s₂‖ ^ 2)
    (h36 : 3 * (r₁ + r₂) ^ 2 + (r₂ - r₁) ^ 2 < 4) (hT : ‖s₁ - s₂‖ ^ 2 ≤ 3 * (r₁ + r₂) ^ 2) :
    ∃ (a : ℝ) (v : H), r₁ + r₂ ≤ a ∧ a ^ 2 + ‖v‖ ^ 2 = 4 / 3 ∧
      4 ≤ (a + r₁) ^ 2 + ‖s₁ + v‖ ^ 2 ∧ 4 ≤ (a + r₂) ^ 2 + ‖s₂ + v‖ ^ 2 ∧
      (a + r₁ < R → ‖s₁ + v‖ ^ 2 ≤ 3 * (a + r₁) ^ 2) := by
  have hRl : 1.15 < R := by nlinarith
  have hRu : R < 1.16 := by nlinarith
  obtain ⟨v₀, hv₀, hc₁, hc₂⟩ := claim h₁ h₂ h36 hT
  have hk₂ : (4 - 4 / 3 - (r₂ ^ 2 + ‖s₂‖ ^ 2)) / 2 ≤ 2 / 3 := by linarith
  have hiff₁ := fun (a : ℝ) (v : H) (h : a ^ 2 + ‖v‖ ^ 2 = 4 / 3) =>
    four_le_iff (r := r₁) (s := s₁) h
  have hiff₂ := fun (a : ℝ) (v : H) (h : a ^ 2 + ‖v‖ ^ 2 = 4 / 3) =>
    four_le_iff (r := r₂) (s := s₂) h
  set k₁ := (4 - 4 / 3 - (r₁ ^ 2 + ‖s₁‖ ^ 2)) / 2
  set k₂ := (4 - 4 / 3 - (r₂ ^ 2 + ‖s₂‖ ^ 2)) / 2
  obtain ⟨a, v, hha, hlen, hq₁, hq₂, hmax⟩ := exists_highest (k₁ := k₁) (k₂ := k₂) (s₁ := s₁)
    (s₂ := s₂) hr₁ (hr₁.trans hr) h1 hv₀ (by linarith) (by linarith)
  refine ⟨a, v, hha, hlen, (hiff₁ a v hlen).2 hq₁, (hiff₂ a v hlen).2 hq₂, fun haR => ?_⟩
  by_contra! hfail
  -- the condition at the first point is strict
  have hstrict : k₁ < a * r₁ + inner ℝ s₁ v := by
    have h4 : 1 ≤ (a + r₁) ^ 2 := one_le_pow₀ (by linarith)
    have h5 : 4 < (a + r₁) ^ 2 + ‖s₁ + v‖ ^ 2 := by linarith
    have h6 := norm_add_sq_real s₁ v
    have h7 : k₁ = (4 - 4 / 3 - (r₁ ^ 2 + ‖s₁‖ ^ 2)) / 2 := rfl
    linarith
  have haR' : a < R := by linarith
  -- the point `(R, 0)` violates the condition at the second point
  have hR2 : R * r₂ < k₂ := by
    by_contra! hge
    obtain ⟨a', v', haa', h10, h11, h12⟩ := exists_higher hR0 hR haR' hlen hstrict hq₂ hge
    exact absurd (hmax a' v' h10 h11 h12) (not_le.2 haa')
  have h13 := mul_le_mul_of_nonneg_right hRl.le (hr₁.trans hr)
  linarith

/-- Case 2 of Step 1: a vector that works for the critical point, with first coordinate at least
`a₁`. -/
theorem case_two {R r₁ a₁ : ℝ} {s₁ : H} (hR0 : 0 < R) (hR : R ^ 2 = 4 / 3) (hr₁ : 0 ≤ r₁)
    (hd₁ : r₁ < R / 2) (hp₁ : 4 / 3 ≤ r₁ ^ 2 + ‖s₁‖ ^ 2) (ha₁ : 1 ≤ a₁) (haR : a₁ ≤ R)
    (h32 : a₁ ^ 2 - a₁ * r₁ + r₁ ^ 2 = 1) :
    ∃ (a : ℝ) (v : H), a₁ ≤ a ∧ a ^ 2 + ‖v‖ ^ 2 = 4 / 3 ∧
      4 ≤ (a + r₁) ^ 2 + ‖s₁ + v‖ ^ 2 ∧
      (a + r₁ < R → ‖s₁ + v‖ ^ 2 ≤ 3 * (a + r₁) ^ 2) := by
  by_cases hq : 4 ≤ (R + r₁) ^ 2 + ‖s₁ + 0‖ ^ 2
  · exact ⟨R, 0, haR, by simp [hR], hq, fun h => by linarith⟩
  push Not at hq
  rw [add_zero] at hq
  have hσ : 0 < ‖s₁‖ := by
    rcases (norm_nonneg (s₁)).eq_or_lt with h | h
    · rw [← h] at hp₁; nlinarith
    · exact h
  let φ : ℝ → ℝ := fun a => (a + r₁) ^ 2 + (‖s₁‖ + √(R ^ 2 - a ^ 2)) ^ 2
  have hφc : ContinuousOn φ (Icc a₁ R) := by fun_prop
  have hφR : φ R ≤ 4 := by simpa [φ] using hq.le
  have hφ₁ : 4 ≤ φ a₁ := by
    have hb : √(R ^ 2 - a₁ ^ 2) ^ 2 = R ^ 2 - a₁ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hb0 := Real.sqrt_nonneg (R ^ 2 - a₁ ^ 2)
    simp only [φ]
    set b := √(R ^ 2 - a₁ ^ 2)
    have h9 : 2 / 3 - r₁ * a₁ ≤ ‖s₁‖ * b := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h10 : (4 / 3 - r₁ ^ 2) * (4 / 3 - a₁ ^ 2) ≤ ‖s₁‖ ^ 2 * b ^ 2 := by
        rw [hb, hR]
        exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
      have h11 : (2 / 3 - r₁ * a₁) ^ 2 = (4 / 3 - r₁ ^ 2) * (4 / 3 - a₁ ^ 2) := by
        linear_combination (4 / 3) * h32
      rw [mul_pow, h11]
      exact h10
    nlinarith
  obtain ⟨a, ⟨haa, haR'⟩, ha⟩ := intermediate_value_Icc' haR hφc ⟨hφR, hφ₁⟩
  simp only [φ] at ha
  have hb : √(R ^ 2 - a ^ 2) ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb0 := Real.sqrt_nonneg (R ^ 2 - a ^ 2)
  set b := √(R ^ 2 - a ^ 2)
  have hv : ‖(b / ‖s₁‖) • s₁‖ = b := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hσ.ne']
  have hsv : ‖s₁ + (b / ‖s₁‖) • s₁‖ = ‖s₁‖ + b := by
    have : s₁ + (b / ‖s₁‖) • s₁ = (1 + b / ‖s₁‖) • s₁ := by module
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hσ.ne']
  have hlen : a ^ 2 + ‖(b / ‖s₁‖) • s₁‖ ^ 2 = 4 / 3 := by rw [hv, hb, hR]; ring
  refine ⟨a, (b / ‖s₁‖) • s₁, haa, hlen, ?_⟩
  rw [hsv]
  exact ⟨ha.ge, fun _ => by nlinarith [one_le_pow₀ (n := 2) (by linarith : 1 ≤ a + r₁)]⟩

/-- **Step 1 of Lemma 5.** Let `(r d, s d)` be points of `ℝ × H` with length at least
`R = 2 / √3` and first coordinate `r d ≥ 0`. Suppose that `r d + r e ≥ 1` for two different
points, that `r d + r e + r g ≥ 2` for three different points, and that
`‖s d - s e‖ ≤ √3 (r d + r e)` for two different points with `r d + r e < R`. Then there is a
vector `(a, v)` of length `R` with `a ≥ 1` such that every sum `(a + r d, s d + v)` has length at
least 2, and `‖s d + v‖ ≤ √3 (a + r d)` whenever `a + r d < R`. -/
theorem step_one {I : Type*} (r : I → ℝ) (s : I → H) {R : ℝ} (hR0 : 0 < R) (hR : R ^ 2 = 4 / 3)
    (hr : ∀ d, 0 ≤ r d) (hp : ∀ d, 4 / 3 ≤ r d ^ 2 + ‖s d‖ ^ 2)
    (h2 : ∀ d e, d ≠ e → 1 ≤ r d + r e)
    (h3 : ∀ d e g, d ≠ e → d ≠ g → e ≠ g → 2 ≤ r d + r e + r g)
    (h5 : ∀ d e, d ≠ e → r d + r e < R → ‖s d - s e‖ ^ 2 ≤ 3 * (r d + r e) ^ 2) :
    ∃ (a : ℝ) (v : H), 1 ≤ a ∧ a ^ 2 + ‖v‖ ^ 2 = 4 / 3 ∧ ∀ d,
      4 ≤ (a + r d) ^ 2 + ‖s d + v‖ ^ 2 ∧
      (a + r d < R → ‖s d + v‖ ^ 2 ≤ 3 * (a + r d) ^ 2) := by
  have hRl : 1.15 < R := by nlinarith
  have hRu : R < 1.16 := by nlinarith
  have hfR : f R = R / 2 := f_of_sq hR
  have hRv : R ^ 2 + ‖(0 : H)‖ ^ 2 = 4 / 3 := by simp [hR]
  by_cases hcase : ∀ d, R / 2 ≤ r d
  · -- Case 1
    refine ⟨R, 0, by linarith, hRv, fun d => ⟨?_, fun h => ?_⟩⟩
    · exact far_of_f_le (by linarith) hRv (hr d) (hp d) (hfR.le.trans (hcase d))
    · linarith [hr d]
  -- the minimal value of `r`
  obtain ⟨d₁, hd₁, hmin⟩ : ∃ d₁, r d₁ < R / 2 ∧ ∀ d, r d₁ ≤ r d := by
    push Not at hcase
    obtain ⟨d₀, hd₀⟩ := hcase
    by_cases h : ∃ d', r d' < r d₀
    · obtain ⟨d', hd'⟩ := h
      refine ⟨d', by linarith, fun e => ?_⟩
      by_cases he : d' = e
      · rw [he]
      by_cases he' : d₀ = e
      · rw [← he']; exact hd'.le
      have := h3 d' d₀ e (by rintro rfl; exact lt_irrefl _ hd') he he'
      linarith
    · push Not at h
      exact ⟨d₀, hd₀, h⟩
  have hr₁ := hr d₁
  have hp₁ := hp d₁
  -- the number `a₁ = f(r₁)`
  obtain ⟨a₁, ha₁, haR, h32, hfa⟩ : ∃ a₁, 1 ≤ a₁ ∧ a₁ ≤ R ∧
      a₁ ^ 2 - a₁ * r d₁ + r d₁ ^ 2 = 1 ∧ f a₁ = a₁ - r d₁ := by
    generalize r d₁ = x at *
    have hx : x ^ 2 ≤ 1 / 3 := by nlinarith
    have hg : √(1 - 3 * x ^ 2 / 4) ^ 2 = 1 - 3 * x ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
    have hg0 := Real.sqrt_nonneg (1 - 3 * x ^ 2 / 4)
    set g := √(1 - 3 * x ^ 2 / 4)
    have h3x : 3 * x / 2 ≤ g := le_of_sq_le_sq (by nlinarith) hg0
    refine ⟨x / 2 + g, ?_, ?_, by linarith, ?_⟩
    · have : 1 - x / 2 ≤ g := le_of_sq_le_sq (by nlinarith) hg0
      linarith
    · have : g ≤ R - x / 2 := le_of_sq_le_sq (by nlinarith [sq_nonneg (x - R / 2)]) (by linarith)
      linarith
    · have : 1 - 3 * (x / 2 + g) ^ 2 / 4 = ((x / 2 + g) / 2 - x) ^ 2 := by linarith
      rw [f, this, Real.sqrt_sq (by linarith)]
      ring
  by_cases hcase2 : ∀ d, d ≠ d₁ → a₁ - r d₁ ≤ r d
  · -- Case 2
    have hother : ∀ (a : ℝ) (v : H), a₁ ≤ a → a ^ 2 + ‖v‖ ^ 2 = 4 / 3 → ∀ d, d ≠ d₁ →
        4 ≤ (a + r d) ^ 2 + ‖s d + v‖ ^ 2 ∧
        (a + r d < R → ‖s d + v‖ ^ 2 ≤ 3 * (a + r d) ^ 2) := by
      intro a v ha hav d hd
      have hd' := hcase2 d hd
      have hfa' := f_sub_le ha₁ ha (by nlinarith [sq_nonneg ‖v‖])
      have hfR' := f_sub_le ha₁ haR hR.le
      refine ⟨far_of_f_le (by linarith) hav (hr d) (hp d) (by linarith), fun h => ?_⟩
      linarith
    obtain ⟨a, v, haa, hlen, hq⟩ := case_two hR0 hR hr₁ hd₁ hp₁ ha₁ haR h32
    refine ⟨a, v, by linarith, hlen, fun d => ?_⟩
    by_cases hd : d = d₁
    · subst hd; exact hq
    · exact hother a v haa hlen d hd
  · -- Case 3
    push Not at hcase2
    obtain ⟨d₂, hd, hd₂⟩ := hcase2
    have hle := hmin d₂
    have hh := h2 d₁ d₂ hd.symm
    have h36 : 3 * (r d₁ + r d₂) ^ 2 + (r d₂ - r d₁) ^ 2 < 4 := by nlinarith
    have hT := h5 d₁ d₂ hd.symm (by linarith)
    -- pass to the span of the two vectors
    let W : Submodule ℝ H := Submodule.span ℝ {s d₁, s d₂}
    have hW₁ : s d₁ ∈ W := Submodule.subset_span (by simp)
    have hW₂ : s d₂ ∈ W := Submodule.subset_span (by simp)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (by simp)
    obtain ⟨a, v, hha, hlen, hq₁, hq₂, hq₃⟩ := case_three (H := W) (s₁ := ⟨s d₁, hW₁⟩)
      (s₂ := ⟨s d₂, hW₂⟩) hR0 hR hr₁ hle hh hp₁ (hp d₂) h36 hT
    have hlen' : a ^ 2 + ‖(v : H)‖ ^ 2 = 4 / 3 := hlen
    refine ⟨a, v, by linarith, hlen', fun d => ?_⟩
    by_cases h₁ : d = d₁
    · subst h₁; exact ⟨hq₁, hq₃⟩
    by_cases h₂ : d = d₂
    · subst h₂; exact ⟨hq₂, fun h => by linarith⟩
    have hrd := h3 d₁ d₂ d hd.symm (Ne.symm h₁) (Ne.symm h₂)
    have hfa' := f_sub_le le_rfl (hh.trans hha) (by nlinarith [sq_nonneg ‖(v : H)‖])
    rw [f_one] at hfa'
    refine ⟨far_of_f_le (by linarith) hlen' (hr d) (hp d) (by linarith), fun h => by linarith⟩

end L1SumsPackingConstant
