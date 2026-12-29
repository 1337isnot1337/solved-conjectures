import Conjectures.BukhZeroSumSphere.Asymptotic
import Conjectures.BukhZeroSumSphere.Fixed
import Conjectures.BukhZeroSumSphere.Formulas

/-!
# Zero-sum triples on the sphere (Bukh, Problem 9)

Let `maxDensity d` be the supremum of the normalized surface measures of the measurable subsets of
the unit sphere of `ℝ ^ d` that contain no `x`, `y`, `z` with `x + y + z = 0`.

* `maxDensity_log_bound`: for an absolute constant `C` and all `d ≥ 3` the density lies between
  `1 / 2` and `1 / 2 + C log ^ 4 d / d ^ 2`.
* `maxDensity_table`: strict upper bounds in the dimensions `3, 5, 6, 8, 10, 12, 14, 16, 24`, valid
  in all larger dimensions as well.
* `maxDensity_lt_previous`, `maxDensity_5_lt`: these bounds are below two earlier ones for `d = 3`
  and `5 ≤ d ≤ 29`, and below a third one for `d = 5`.

The averages over the points at a fixed inner product are operators on `L ^ 2`. Orthogonal
complements in the spaces of polynomials of bounded degree take the place of spherical harmonics.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace BukhZeroSumSphere

/-- The error of the hemisphere bound is at most of order `log ^ 4 d / d ^ 2`, with an absolute
constant. -/
theorem maxDensity_log_bound : ∃ C : ℝ, ∀ d : ℕ, 3 ≤ d →
    1 / 2 ≤ maxDensity d ∧ maxDensity d ≤ 1 / 2 + C * Real.log d ^ 4 / (d : ℝ) ^ 2 := by
  have h1 : ∀ᶠ d : ℕ in atTop, 3 ≤ Real.log d :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  have h2 : ∀ᶠ d : ℕ in atTop, 1442 * Real.log d ^ 4 ≤ (d : ℝ) - 2 := by
    have h3 := (Real.isLittleO_pow_log_id_atTop (n := 4)).def (show (0 : ℝ) < 1 / 2884 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h3, eventually_ge_atTop 4] with d hd hd'
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd'
    rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hd
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨max (10 ^ 10 * Real.exp 31) ((N : ℝ) ^ 2), fun d hd => ⟨half_le_maxDensity (by lia), ?_⟩⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rcases le_or_gt N d with h | h
  · refine (maxDensity_le_of_large (hN d h).1 (hN d h).2).trans ?_
    have h7 := le_max_left (10 ^ 10 * Real.exp 31) ((N : ℝ) ^ 2)
    gcongr
  · have h3 : maxDensity d ≤ 1 := by
      have := nontrivial_eu (show 1 ≤ d by lia)
      exact maxDensity_le (by lia) fun S _ => measureReal_le_one
    have h4 : 1 ≤ Real.log d := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h5 : (d : ℝ) ≤ N := by exact_mod_cast h.le
    have h6 : (1 : ℝ) ≤ max (10 ^ 10 * Real.exp 31) ((N : ℝ) ^ 2) * Real.log d ^ 4 / (d : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      calc (d : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := mul_le_mul (le_max_right _ _) (one_le_pow₀ h4) zero_le_one
            ((sq_nonneg _).trans (le_max_right _ _))
    linarith

open MeasureTheory

/-- The bound by `maxDensity` holds for sets that are measurable only up to a null set, so the
supremum over Lebesgue measurable sets is the same. -/
theorem le_maxDensity_of_nullMeasurableSet {d : ℕ} (hd : 1 ≤ d) {A : Set (Sph d)}
    (hA : NullMeasurableSet A (surf d)) (h : ZeroSumFree A) : (surf d).real A ≤ maxDensity d := by
  obtain ⟨B, hBA, hB, hBe⟩ := hA.exists_measurable_subset_ae_eq
  rw [← measureReal_congr hBe]
  exact le_csSup (bddAbove_densities hd)
    ⟨B, hB, fun x hx y hy z hz => h x (hBA hx) y (hBA hy) z (hBA hz), rfl⟩

/-- In dimension one no three unit vectors have sum zero, so the density is one. -/
theorem maxDensity_one : maxDensity 1 = 1 := by
  have := isProb_surf le_rfl
  refine le_antisymm (csSup_le ⟨_, ∅, MeasurableSet.empty, fun x hx => hx.elim, rfl⟩ ?_) ?_
  · rintro _ ⟨A, -, -, rfl⟩
    exact measureReal_le_one
  · refine le_csSup (bddAbove_densities le_rfl) ⟨Set.univ, MeasurableSet.univ, ?_, by simp⟩
    intro x _ y _ z _ h
    have key (v : Sph 1) : (v : Eu 1) 0 = 1 ∨ (v : Eu 1) 0 = -1 := by
      have hv : ‖(v : Eu 1)‖ = 1 := by simp
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
      simpa using hv
    have h0 := congrArg (fun v : Eu 1 => v 0) h
    simp only [PiLp.add_apply, PiLp.zero_apply] at h0
    rcases key x with a | a <;> rcases key y with b | b <;> rcases key z with c | c <;>
      rw [a, b, c] at h0 <;> norm_num at h0

end BukhZeroSumSphere
