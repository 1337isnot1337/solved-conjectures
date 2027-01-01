import Conjectures.PartialCubeProfiles.OccTest
import Conjectures.PartialCubeProfiles.Super

/-! # Quadratic growth of the occupation

The scaled occupation of a ball of radius `R` exceeds a multiple of `A R²` with probability at most
`2 exp (-A r ^ (d - 2))`, for all lengths of the walk at once. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ}

lemma norm_emb_sq (z : Site d) : ‖emb z‖ ^ 2 = sq z := by
  rw [EuclideanSpace.norm_sq_eq]; simp [emb, sq]

lemma emb_sub (x y : Site d) : emb (x - y) = emb x - emb y := by ext i; simp [emb]

/-- The lattice point below a point of space. -/
noncomputable def flr (y : Eu d) : Site d := fun i => ⌊y i⌋

lemma norm_flr_sub (y : Eu d) : ‖emb (flr y) - y‖ ≤ d := by
  have h1 : ‖emb (flr y) - y‖ ^ 2 ≤ d := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
    simp only [emb, flr, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h1 := Int.floor_le (y i)
    have h2 := Int.lt_floor_add_one (y i)
    nlinarith
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simpa using h1
  · have h2 : (1 : ℝ) ≤ d := by exact_mod_cast h
    nlinarith [norm_nonneg (emb (flr y) - y)]

lemma occT_mono {r : ℝ} (hr : 0 < r) (x : Site d) (ω : Steps d) (N : ℕ) {φ φ' : Eu d → ℝ}
    (h : ∀ y, φ y ≤ φ' y) : occT r x ω N φ ≤ occT r x ω N φ' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

lemma occT_nonneg {r : ℝ} (hr : 0 < r) (x : Site d) (ω : Steps d) (N : ℕ) {φ : Eu d → ℝ}
    (h : ∀ y, 0 ≤ φ y) : 0 ≤ occT r x ω N φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => h _) (by positivity)

/-- The constant of the growth bound. -/
def gC : ℝ := 1536

theorem growth_prob [NeZero d] (hd : 3 ≤ d) {r : ℝ} (hr : 20000 ≤ r) (hrd : (d : ℝ) ≤ r) (x : Site d)
    (y : Eu d) {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) :
    Pr {ω | ∃ N : ℕ, gC * A * R ^ 2 < occT r x ω N (indicator (Metric.ball y R) 1)} ≤
      2 * Real.exp (-(A * r ^ (d - 2))) := by
  have hr0 : 0 < r := by linarith
  set z := flr (r • y)
  set ρ := (R + 1) * r with hρ
  have hρr : r ≤ ρ := by rw [hρ]; nlinarith
  refine (Pr_mono ?_).trans (occ hd (hr.trans hρr) (x - z) (A * r ^ (d - 2)))
  rintro ω ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have h1 : ∀ k, indicator (Metric.ball y R) 1 (r⁻¹ • emb (x + pos ω k)) ≤ 4 * U ρ (x - z + pos ω k) := by
    intro k
    by_cases h : r⁻¹ • emb (x + pos ω k) ∈ Metric.ball y R
    · rw [indicator_of_mem h, Pi.one_apply]
      rw [mem_ball_iff_norm] at h
      have e1 : emb (x - z + pos ω k) = r • (r⁻¹ • emb (x + pos ω k) - y) - (emb z - r • y) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
          show x - z + pos ω k = (x + pos ω k) - z by abel, emb_sub]
        abel
      have h2 : ‖emb (x - z + pos ω k)‖ ≤ ρ := by
        rw [e1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        have := norm_flr_sub (r • y)
        rw [hρ]; nlinarith
      have h3 : 1 + sq (x - z + pos ω k) / ρ ^ 2 ≤ 2 := by
        rw [← norm_emb_sq]
        have : ‖emb (x - z + pos ω k)‖ ^ 2 / ρ ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      have h4 := U_anti h3
      have h5 : (1 / 4 : ℝ) ≤ 2 ^ (-(5 / 4) : ℝ) := by
        rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    · rw [indicator_of_notMem h]; exact mul_nonneg (by norm_num) (U_pos _ _).le
  have h2 : occT r x ω N (indicator (Metric.ball y R) 1) * r ^ d ≤
      4 * ∑ k ∈ Finset.range N, U ρ (x - z + pos ω k) := by
    rw [occT, div_mul_cancel₀ _ (by positivity), Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => h1 k
  have hrd : r ^ d = r ^ 2 * r ^ (d - 2) := by rw [← pow_add]; congr 1; omega
  have h3 : gC * A * R ^ 2 * r ^ d ≤ 4 * ∑ k ∈ Finset.range N, U ρ (x - z + pos ω k) :=
    (mul_le_mul_of_nonneg_right hN.le (by positivity)).trans h2
  have h4 : 96 * ρ ^ 2 * (A * r ^ (d - 2)) ≤ gC * A * R ^ 2 * r ^ d / 4 := by
    rw [hrd, hρ, gC]
    have h5 : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    have h6 : 0 ≤ r ^ 2 * (A * r ^ (d - 2)) := by positivity
    nlinarith
  linarith

end PartialCubeProfiles
