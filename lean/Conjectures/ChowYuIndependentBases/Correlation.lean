import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.Ring.Periodic

/-!
# Chow–Yu in independent bases: decay of correlations for Lipschitz functions (`LIMIT.md` §1)

`LIMIT.md` §1: "For Lipschitz `f` the transfer average `p^{-h} ∑_{j < p^h} f((z+j)/p^h)` is
`O(p^{-h})` uniformly by the Riemann sum estimate and centering.  Thus `r(h) = O(p^{-h})`",
where `r(h) = ∫_0^1 f(z) f(p^h z) dz`.

* `abs_integral_mul_comp_le`: for `L`-Lipschitz `f` with `∫_0^1 f = 0` and a continuous
  `1`-periodic `g` with `|g| ≤ G`, and every integer `M ≥ 1`,
  `|∫_0^1 f(z) g(M z) dz| ≤ G L / M`;
* `abs_correlation_le`: in particular `|∫_0^1 f(z) f(p^h z) dz| ≤ G L p^{-h}` for a centered
  `1`-periodic Lipschitz `f` with `|f| ≤ G`.
-/

namespace ChowYuIndependentBases

open intervalIntegral

theorem abs_integral_mul_comp_le (f g : ℝ → ℝ) (L : NNReal) (hf : LipschitzWith L f)
    (hf0 : ∫ z in (0 : ℝ)..1, f z = 0) (hg : Continuous g) (hgper : Function.Periodic g 1)
    (G : ℝ) (hG : ∀ z, |g z| ≤ G) (M : ℕ) (hM : 1 ≤ M) :
    |∫ z in (0 : ℝ)..1, f z * g (M * z)| ≤ G * L / M := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMR.ne'
  have hfc : Continuous f := hf.continuous
  set F : ℝ → ℝ := fun z => f z * g (M * z) with hF
  have hFc : Continuous F := hfc.mul (hg.comp (continuous_const.mul continuous_id))
  -- split `[0,1]` into `M` intervals
  have hsplit : ∫ z in (0 : ℝ)..1, F z =
      ∑ j ∈ Finset.range M, ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), F z := by
    rw [sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / M)
      (fun k _ => hFc.intervalIntegrable _ _)]
    simp [hMne]
  -- rescale each interval to `[0,1]`
  have hres : ∀ (H : ℝ → ℝ) (j : ℕ), ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), H z =
      (M : ℝ)⁻¹ * ∫ w in (0 : ℝ)..1, H (w / M + j / M) := by
    intro H j
    rw [intervalIntegral.integral_comp_div_add (f := H) hMne, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hMne, one_mul]
    congr 1 <;> push_cast <;> ring
  have hperj : ∀ (j : ℕ) (w : ℝ), g (M * (w / M + j / M)) = g w := by
    intro j w
    rw [show (M : ℝ) * (w / M + j / M) = w + j * 1 by field_simp]
    exact hgper.nat_mul j w
  -- the transfer average
  set Tf : ℝ → ℝ := fun w => (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, f (w / M + j / M) with hTf
  have hTfc : Continuous Tf := by
    simp only [hTf]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      hfc.comp ((continuous_id.div_const _).add continuous_const))
  have hmain : ∫ z in (0 : ℝ)..1, F z = ∫ w in (0 : ℝ)..1, g w * Tf w := by
    rw [hsplit]
    simp_rw [hres F]
    simp only [hF, hperj]
    rw [← Finset.mul_sum]
    rw [← intervalIntegral.integral_finsetSum (fun j _ =>
      (Continuous.intervalIntegrable (by
        exact (hfc.comp ((continuous_id.div_const _).add continuous_const)).mul hg) _ _))]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext w
    simp only [hTf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- the Riemann sum estimate
  have hriem : ∀ w ∈ Set.Icc (0 : ℝ) 1, |Tf w| ≤ L / M := by
    intro w hw
    have hint : ∀ j : ℕ, ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), f z =
        (M : ℝ)⁻¹ * ∫ v in (0 : ℝ)..1, f (v / M + j / M) := fun j => hres f j
    have hsum0 : ∑ j ∈ Finset.range M, ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), f z = 0 := by
      rw [sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / M)
        (fun k _ => hfc.intervalIntegrable _ _)]
      simpa [hMne] using hf0
    have hTfeq : Tf w = ∑ j ∈ Finset.range M,
        ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (f (w / M + j / M) - f z) := by
      have : ∀ j ∈ Finset.range M, ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M),
          (f (w / M + j / M) - f z) = (M : ℝ)⁻¹ * f (w / M + j / M) -
            ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), f z := by
        intro j _
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hfc.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul]
        congr 1
        push_cast
        field_simp
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hsum0, sub_zero]
      simp only [hTf, Finset.mul_sum]
    rw [hTfeq]
    calc |∑ j ∈ Finset.range M,
          ∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (f (w / M + j / M) - f z)|
        ≤ ∑ j ∈ Finset.range M,
          |∫ z in ((j : ℝ) / M)..(((j + 1 : ℕ) : ℝ) / M), (f (w / M + j / M) - f z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range M, (L / M) * |(((_j + 1 : ℕ) : ℝ) / M) - (_j : ℝ) / M| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
          have hz' : (j : ℝ) / M ≤ z ∧ z ≤ ((j + 1 : ℕ) : ℝ) / M := by
            have hle : (j : ℝ) / M ≤ ((j + 1 : ℕ) : ℝ) / M := by
              apply div_le_div_of_nonneg_right _ hMR.le; push_cast; linarith
            rw [Set.uIoc_of_le hle] at hz
            exact ⟨hz.1.le, hz.2⟩
          rw [Real.norm_eq_abs]
          have hlip := hf.dist_le_mul (w / M + j / M) z
          rw [Real.dist_eq, Real.dist_eq] at hlip
          refine hlip.trans ?_
          have hdist : |w / M + j / M - z| ≤ 1 / M := by
            rw [abs_le]
            push_cast at hz'
            constructor
            · have h1 : z ≤ (j + 1) / M := hz'.2
              have h2 : w / M ≥ 0 := div_nonneg hw.1 hMR.le
              have e : ((j : ℝ) + 1) / M = j / M + 1 / M := by ring
              linarith
            · have : w / M ≤ 1 / M := div_le_div_of_nonneg_right hw.2 hMR.le
              linarith [hz'.1]
          calc (L : ℝ) * |w / M + j / M - z| ≤ L * (1 / M) := by gcongr
            _ = L / M := by ring
      _ = L / M := by
          have : ∀ j : ℕ, |(((j + 1 : ℕ) : ℝ) / M) - (j : ℝ) / M| = 1 / M := by
            intro j
            rw [show (((j + 1 : ℕ) : ℝ) / M) - (j : ℝ) / M = 1 / M by push_cast; ring]
            exact abs_of_pos (by positivity)
          simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  rw [show (∫ z in (0 : ℝ)..1, f z * g (M * z)) = ∫ z in (0 : ℝ)..1, F z from rfl, hmain]
  have hb : ∀ w ∈ Set.uIoc (0 : ℝ) 1, ‖g w * Tf w‖ ≤ G * (L / M) := by
    intro w hw
    rw [Set.uIoc_of_le zero_le_one] at hw
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG w) (hriem w ⟨hw.1.le, hw.2⟩) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hG w))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at this
  simpa [mul_div_assoc] using this

/-- `r(h) = O(p^{-h})`: for a centered `1`-periodic `L`-Lipschitz `f` with `|f| ≤ G` and integers
`p ≥ 1`, `h ≥ 0`, `|∫_0^1 f(z) f(p^h z) dz| ≤ G L / p^h`. -/
theorem abs_correlation_le (f : ℝ → ℝ) (L : NNReal) (hf : LipschitzWith L f)
    (hper : Function.Periodic f 1) (hf0 : ∫ z in (0 : ℝ)..1, f z = 0) (G : ℝ)
    (hG : ∀ z, |f z| ≤ G) (p h : ℕ) (hp : 1 ≤ p) :
    |∫ z in (0 : ℝ)..1, f z * f ((p : ℝ) ^ h * z)| ≤ G * L / (p : ℝ) ^ h := by
  have := abs_integral_mul_comp_le f f L hf hf0 hf.continuous hper G hG (p ^ h)
    (Nat.one_le_pow _ _ hp)
  push_cast at this
  exact this

end ChowYuIndependentBases
