import Conjectures.HadamardGapDeficiency.Period
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic

/-!
# Hadamard gap series in the disc have no finite deficient values

Let `f(z) = ∑ a_k z^{n_k}` converge in the unit disc, with `n_0 ≥ 1` and `n_{k+1} ≥ q n_k` for some
`q > 1`. T. Murai asked (Problem 5.71 of Hayman and Lingham) whether the deficiency `δ(w, f)`
vanishes for every finite `w` if the Nevanlinna characteristic `T(r, f)` is unbounded as `r → 1`.
This file proves that it does.

* `theorem_one`: a constant `B q` bounds the mean value of `log⁺ (‖g‖₂ / |A + g|)` for every
  absolutely convergent lacunary sum `g ≠ 0` of ratio `q` and every constant `A`.
* `theorem_two`: if `T(r, f) → ∞`, then `m(r, 1/(f - w)) ≤ B q` for all `r` close to 1 and all `w`
  at once.
* `deficiency_eq_zero`: under the same hypothesis `δ(w, f) = 0` for every finite `w`.
* `characteristic_formula`: `T(r, f) = ½ log⁺ ∑ |a_k|² r^{2 n_k} + O(1)` for `0 < r < 1`, where the
  bound of the remainder depends only on `q`.
* `zeroCounting_formula`: `N(r, 1/(f - w)) = T(r, f) + O(1)` as `r → 1` if `T(r, f) → ∞`.

`m(r, ·)` is Mathlib's `ValueDistribution.proximity`. Mathlib's counting function and characteristic
are for functions that are meromorphic in the whole plane, so the versions for the disc are
defined here.
-/

open MeasureTheory Real Complex Filter Topology Metric ValueDistribution
open scoped ENNReal

namespace HadamardGapDeficiency

/-! ### Definitions -/

/-- The integrated counting function of a divisor `D` in the disc of radius `r`. The term at 0 is
`D 0 * log r`; the sum has no contribution from 0, since `log (r * 0⁻¹) = 0` in Lean. -/
noncomputable def counting (D : ℂ → ℤ) (r : ℝ) : ℝ :=
  ∑ᶠ u, D u * Real.log (r * ‖u‖⁻¹) + D 0 * Real.log r

/-- `N(r, f)`, which counts the poles of `f` in `|z| ≤ r` with multiplicity. -/
noncomputable def poleCounting (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  counting (fun u => max (-MeromorphicOn.divisor f (closedBall 0 |r|) u) 0) r

/-- `N(r, 1/(f - w))`, which counts the solutions of `f = w` in `|z| ≤ r` with multiplicity. -/
noncomputable def zeroCounting (f : ℂ → ℂ) (w : ℂ) (r : ℝ) : ℝ :=
  counting (fun u => max (MeromorphicOn.divisor (f · - w) (closedBall 0 |r|) u) 0) r

/-- The Nevanlinna characteristic `T(r, f) = m(r, f) + N(r, f)`. -/
noncomputable def characteristic (f : ℂ → ℂ) (r : ℝ) : ℝ := proximity f ⊤ r + poleCounting f r

/-- The deficiency `δ(w, f) = liminf_{r → 1} m(r, 1/(f - w)) / T(r, f)` in the unit disc. -/
noncomputable def deficiency (w : ℂ) (f : ℂ → ℂ) : ℝ :=
  liminf (fun r => proximity f w r / characteristic f r) (𝓝[<] 1)

/-- `f(z) = ∑ a_k z^{n_k}` in the unit disc, with Hadamard gaps of ratio `q`. -/
structure IsGapSeries (q : ℝ) (n : ℕ → ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop where
  pos : 1 ≤ n 0
  gap : ∀ k, q * n k ≤ n (k + 1)
  hasSum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k => a k * z ^ n k) (f z)

/-- The constant `B(q)` of the two theorems. It is 0 for `q ≤ 1`, where it is not used. -/
noncomputable def B (q : ℝ) : ℝ := if hq : 1 < q then (mean_bound hq).choose else 0

lemma B_nonneg (q : ℝ) : 0 ≤ B q := by
  unfold B
  split_ifs with hq
  · exact (mean_bound hq).choose_spec.1
  · exact le_rfl

/-! ### Theorem 1 -/

/-- **Theorem 1.** For every lacunary sum `g(θ) = ∑ c_k e^{i n_k θ}` of ratio `q > 1` with
`0 < ∑ |c_k| < ∞` and every complex `A`, the mean value of `log⁺ (‖g‖₂ / |A + g|)` over a period is
at most `B q`. The function `A + g` vanishes only on a null set and the integrand is integrable. -/
theorem theorem_one {q : ℝ} (hq : 1 < q) (n : ℕ → ℕ) (hn : 1 ≤ n 0)
    (hgap : ∀ k, q * n k ≤ n (k + 1)) (c : ℕ → ℂ) (hc : Summable fun k => ‖c k‖)
    (hc0 : 0 < ∑' k, ‖c k‖) (A : ℂ) :
    let g : ℝ → ℂ := fun θ => ∑' k, c k * cexp (n k * θ * I)
    (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (2 * π)), A + g θ ≠ 0) ∧
    IntervalIntegrable (fun θ => log⁺ (√(∑' k, ‖c k‖ ^ 2) / ‖A + g θ‖)) volume 0 (2 * π) ∧
    1 / (2 * π) * ∫ θ in 0..2 * π, log⁺ (√(∑' k, ‖c k‖ ^ 2) / ‖A + g θ‖) ≤ B q := by
  have hB : B q = (mean_bound hq).choose := dite_eq_left hq
  have hne : c ≠ 0 := by rintro rfl; simp at hc0
  have h := (mean_bound hq).choose_spec.2 n c A ⟨hq, hn, hgap⟩ hc hne
  simpa only [hB, div_eq_mul_inv, one_mul, gapSum] using h

/-! ### The circle of radius `r` -/

/-- The energy `V(r) = ∑ |a_k|² r^{2 n_k}`. -/
noncomputable def energy (a : ℕ → ℂ) (n : ℕ → ℕ) (r : ℝ) : ℝ := ∑' k, ‖a k‖ ^ 2 * r ^ (2 * n k)

namespace IsGapSeries
variable {q : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}

lemma gapq (H : IsGapSeries q n a f) (hq : 1 < q) : Gap q n := ⟨hq, H.pos, H.gap⟩

/-- The coefficients on the circle of radius `r`. -/
noncomputable def cr (a : ℕ → ℂ) (n : ℕ → ℕ) (r : ℝ) (k : ℕ) : ℂ := a k * (r : ℂ) ^ n k

lemma summable_cr (H : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun k => ‖cr a n r k‖ := by
  refine (H.hasSum r ?_).summable.norm
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2

lemma sum_sq_cr {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' k, ‖cr a n r k‖ ^ 2 = energy a n r := by
  refine tsum_congr fun k => ?_
  rw [cr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_pow,
    ← pow_mul, mul_comm (n k) 2]

lemma eq_gapSum (H : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    f (circleMap 0 r θ) = gapSum (cr a n r) n θ := by
  have hz : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
  rw [← (H.hasSum _ hz).tsum_eq, gapSum]
  refine tsum_congr fun k => ?_
  rw [circleMap_zero, mul_pow, cr, mul_assoc, ← Complex.exp_nat_mul]
  congr 3; ring

lemma energy_nonneg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ energy a n r :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg hr.1.le _)

lemma analytic (H : IsGapSeries q n a f) : AnalyticOnNhd ℂ f (ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_ball
  obtain ⟨ρ, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨(norm_nonneg z).trans_lt h1, h2⟩
  have hd : DifferentiableOn ℂ (fun z => ∑' k, a k * z ^ n k) (ball 0 ρ) := by
    refine differentiableOn_tsum_of_summable_norm (H.summable_cr hρ)
      (fun k => by fun_prop) isOpen_ball fun k z hz => ?_
    rw [cr, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ.1]
    gcongr; exact (mem_ball_zero_iff.1 hz).le
  have hz' : ball (0 : ℂ) ρ ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)
  refine ((hd.differentiableAt hz').congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hz'] with x hx
  exact (H.hasSum x (ball_subset_ball h2.le hx)).tsum_eq.symm

lemma analytic_closed (H : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℂ f (closedBall 0 |r|) :=
  H.analytic.mono (closedBall_subset_ball (by rw [abs_of_pos hr.1]; exact hr.2))

/-- An analytic function has no poles, so `T(r, f) = m(r, f)`. -/
lemma characteristic_eq (H : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    characteristic f r = proximity f ⊤ r := by
  have h : (fun u => max (-MeromorphicOn.divisor f (closedBall 0 |r|) u) 0) = 0 := by
    ext u
    have : 0 ≤ MeromorphicOn.divisor f (closedBall 0 |r|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg (H.analytic_closed hr) u
    simpa using this
  rw [characteristic, poleCounting, h]
  simp [counting]

lemma characteristic_eq_mean (H : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    characteristic f r = (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ ‖gapSum (cr a n r) n θ‖ := by
  rw [H.characteristic_eq hr, proximity_top, circleAverage_def, smul_eq_mul]
  simp only [H.eq_gapSum hr]

/-- The upper bound for the characteristic. -/
lemma characteristic_le (H : IsGapSeries q n a f) (hq : 1 < q) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    characteristic f r ≤ 1 / 2 * Real.log (1 + (1 + c2 q) * energy a n r) := by
  rw [H.characteristic_eq_mean hr, ← sum_sq_cr hr]
  exact mean_posLog_le (H.gapq hq) (H.summable_cr hr)

/-- Theorem 1 on the circle of radius `r`. -/
lemma mean_bound_circle (H : IsGapSeries q n a f) (hq : 1 < q) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hV : 0 < energy a n r) (w : ℂ) :
    (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (2 * π)), f (circleMap 0 r θ) - w ≠ 0) ∧
    IntervalIntegrable (fun θ => log⁺ (√(energy a n r) * ‖f (circleMap 0 r θ) - w‖⁻¹)) volume
      0 (2 * π) ∧
    (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ (√(energy a n r) * ‖f (circleMap 0 r θ) - w‖⁻¹) ≤ B q := by
  have hB : B q = (mean_bound hq).choose := dite_eq_left hq
  have hne : cr a n r ≠ 0 := by
    intro h; rw [← sum_sq_cr hr, h] at hV; simp at hV
  have h := (mean_bound hq).choose_spec.2 n (cr a n r) (-w) (H.gapq hq) (H.summable_cr hr) hne
  rw [sum_sq_cr hr] at h
  simpa only [hB, H.eq_gapSum hr, neg_add_eq_sub] using h

/-- `m(r, 1/(f - w)) ≤ B(q)` as soon as `V(r) ≥ 1`. -/
lemma proximity_le (H : IsGapSeries q n a f) (hq : 1 < q) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hV : 1 ≤ energy a n r) (w : ℂ) : proximity f w r ≤ B q := by
  obtain ⟨-, h1, h2⟩ := H.mean_bound_circle hq hr (by linarith) w
  refine le_trans ?_ h2
  rw [proximity_coe, circleAverage_def, smul_eq_mul]
  gcongr
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.posLog_nonneg) h1.1
    (Eventually.of_forall fun θ => ?_)
  refine Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) ?_
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.2 hV)

/-- If `T(r, f) → ∞`, then `V(r) ≥ 1` for all `r` close to 1. -/
lemma energy_ge_one (H : IsGapSeries q n a f) (hq : 1 < q)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Set.Ioo ρ 1, 1 ≤ energy a n r := by
  have h1 := hT.eventually_gt_atTop (1 / 2 * Real.log (1 + (1 + c2 q)))
  obtain ⟨l, hl, hl2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
  have hc2 := (H.gapq hq).lac.c2_nonneg
  refine ⟨max l 0, ⟨le_max_right _ _, max_lt hl one_pos⟩, fun r hr => ?_⟩
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩
  have h2 : 1 / 2 * Real.log (1 + (1 + c2 q)) < characteristic f r :=
    hl2 ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
  by_contra hcon
  have hV0 := energy_nonneg (a := a) (n := n) hr'
  have h3 : Real.log (1 + (1 + c2 q) * energy a n r) ≤ Real.log (1 + (1 + c2 q)) := by
    apply Real.log_le_log (by positivity)
    have := mul_le_of_le_one_right (show 0 ≤ 1 + c2 q by linarith) (not_le.1 hcon).le
    linarith
  linarith [H.characteristic_le hq hr']

end IsGapSeries

/-! ### Theorem 2 and its consequences -/

variable {q : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}

/-- **Theorem 2.** If `T(r, f) → ∞` as `r → 1`, then there is `ρ < 1` with
`m(r, 1/(f - w)) ≤ B q` for all `r` in `(ρ, 1)` and all complex `w`. -/
theorem theorem_two (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) :
    ∃ ρ < 1, ∀ r ∈ Set.Ioo ρ 1, ∀ w : ℂ, proximity f w r ≤ B q := by
  obtain ⟨ρ, hρ, h⟩ := hf.energy_ge_one hq hT
  exact ⟨ρ, hρ.2, fun r hr w =>
    hf.proximity_le hq ⟨hρ.1.trans_lt hr.1, hr.2⟩ (h r hr) w⟩

/-- The quotient in the definition of the deficiency tends to 0. -/
theorem tendsto_proximity_div (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) (w : ℂ) :
    Tendsto (fun r => proximity f w r / characteristic f r) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨ρ, hρ, h⟩ := theorem_two hq hf hT
  have h1 : Tendsto (fun r => B q / characteristic f r) (𝓝[<] 1) (𝓝 0) := hT.const_div_atTop _
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hT.eventually_gt_atTop 0] with r hr
    exact div_nonneg (proximity_nonneg r) hr.le
  · filter_upwards [hT.eventually_gt_atTop 0, Ioo_mem_nhdsLT hρ] with r hr hr2
    gcongr
    exact h r hr2 w

/-- **The answer to Murai's question.** If `T(r, f) → ∞` as `r → 1`, then `δ(w, f) = 0` for every
finite `w`. -/
theorem deficiency_eq_zero (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) (w : ℂ) : deficiency w f = 0 :=
  (tendsto_proximity_div hq hf hT w).liminf_eq

/-! ### The remarks on the characteristic -/

/-- `T(r, f) = ½ log⁺ ∑ |a_k|² r^{2 n_k} + O(1)` for all `0 < r < 1`, where the bound of the
remainder depends only on `q`. -/
theorem characteristic_formula (hq : 1 < q) : ∃ C : ℝ, ∀ (n : ℕ → ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ),
    IsGapSeries q n a f → ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    |characteristic f r - 1 / 2 * log⁺ (energy a n r)| ≤ C := by
  have hc2 : 0 ≤ c2 q := by
    have h1 := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
    have := cub_nonneg (ρ := q⁻¹) (by positivity)
    unfold c2; positivity
  have hl : 0 ≤ Real.log (2 + c2 q) := Real.log_nonneg (by linarith)
  have hB := B_nonneg q
  refine ⟨1 / 2 * Real.log (2 + c2 q) + B q, fun n a f hf r hr => ?_⟩
  have hV := IsGapSeries.energy_nonneg (a := a) (n := n) hr
  have hup := hf.characteristic_le hq hr
  have hT0 : 0 ≤ characteristic f r := by
    rw [hf.characteristic_eq hr]; exact proximity_nonneg r
  rcases le_or_gt 1 (energy a n r) with h | h
  · rw [Real.posLog_eq_log (by rwa [abs_of_nonneg hV])]
    obtain ⟨h1, h2, h3⟩ := hf.mean_bound_circle hq hr (by linarith) 0
    simp only [sub_zero] at h1 h2 h3
    refine abs_le.2 ⟨?_, ?_⟩
    · have hp : 0 < 2 * π := by positivity
      have hcg := continuous_gapSum (hf.summable_cr hr) n
      have i1 : IntervalIntegrable (fun θ => log⁺ ‖f (circleMap 0 r θ)‖) volume 0 (2 * π) := by
        simp only [hf.eq_gapSum hr]
        exact (Real.continuous_posLog.comp hcg.norm).intervalIntegrable _ _
      have hle : ∫ _ in 0..2 * π, 1 / 2 * Real.log (energy a n r)
          ≤ ∫ θ in 0..2 * π, (log⁺ (√(energy a n r) * ‖f (circleMap 0 r θ)‖⁻¹)
            + log⁺ ‖f (circleMap 0 r θ)‖) := by
        refine intervalIntegral.integral_mono_ae_restrict hp.le intervalIntegrable_const
          (h2.add i1) ?_
        have h1' := (ae_restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := 0)
          (b := 2 * π))).1 h1
        filter_upwards [h1'] with θ hθ
        have hx : 0 < ‖f (circleMap 0 r θ)‖ := norm_pos_iff.2 hθ
        calc _ = Real.log √(energy a n r) := by rw [Real.log_sqrt hV]; ring
          _ ≤ log⁺ √(energy a n r) := le_max_right (0 : ℝ) _
          _ = log⁺ (√(energy a n r) * ‖f (circleMap 0 r θ)‖⁻¹ * ‖f (circleMap 0 r θ)‖) := by
              rw [inv_mul_cancel_right₀ hx.ne']
          _ ≤ _ := Real.posLog_mul
      rw [intervalIntegral.integral_const, intervalIntegral.integral_add h2 i1, sub_zero,
        smul_eq_mul] at hle
      have e : characteristic f r = (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ ‖f (circleMap 0 r θ)‖ := by
        rw [hf.characteristic_eq hr, proximity_top, circleAverage_def, smul_eq_mul]
      have h5 : 1 / 2 * Real.log (energy a n r) ≤ (2 * π)⁻¹ *
          (∫ θ in 0..2 * π, log⁺ (√(energy a n r) * ‖f (circleMap 0 r θ)‖⁻¹)) +
          (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ ‖f (circleMap 0 r θ)‖ := by
        rw [← mul_add, le_inv_mul_iff₀ hp]; exact hle
      linarith
    · have h4 : Real.log (1 + (1 + c2 q) * energy a n r)
          ≤ Real.log (2 + c2 q) + Real.log (energy a n r) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith)
      linarith
  · have e : log⁺ (energy a n r) = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg hV]; exact h.le)
    rw [e, mul_zero, sub_zero, abs_of_nonneg hT0]
    have h4 : Real.log (1 + (1 + c2 q) * energy a n r) ≤ Real.log (2 + c2 q) := by
      apply Real.log_le_log (by positivity)
      have := mul_le_of_le_one_right (show 0 ≤ 1 + c2 q by linarith) h.le
      linarith
    linarith

/-- `N(r, 1/(f - w)) = T(r, f) + O(1)` as `r → 1` if `T(r, f) → ∞`, for every finite `w`. The
bound of the remainder may depend on `f` and `w`. -/
theorem zeroCounting_formula (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) (w : ℂ) :
    ∃ C ρ : ℝ, ρ < 1 ∧ ∀ r ∈ Set.Ioo ρ 1, |zeroCounting f w r - characteristic f r| ≤ C := by
  obtain ⟨ρ, hρ, h⟩ := theorem_two hq hf hT
  set t := Real.log ‖meromorphicTrailingCoeffAt (f · - w) 0‖
  refine ⟨log⁺ ‖w‖ + Real.log 2 + B q + |t|, max ρ 0, max_lt hρ one_pos, fun r hr => ?_⟩
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩
  have hm := h r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩ w
  have hm0 : 0 ≤ proximity f w r := proximity_nonneg r
  have han : AnalyticOnNhd ℂ (f · - w) (closedBall 0 |r|) :=
    (hf.analytic_closed hr').sub analyticOnNhd_const
  have hN : zeroCounting f w r = circleAverage (Real.log ‖f · - w‖) 0 r - t := by
    have hD : (fun u => max (MeromorphicOn.divisor (f · - w) (closedBall 0 |r|) u) 0)
        = MeromorphicOn.divisor (f · - w) (closedBall 0 |r|) := by
      ext u; exact max_eq_left (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u)
    rw [han.meromorphicOn.circleAverage_log_norm hr'.1.ne', zeroCounting, hD, counting]
    simp only [zero_sub, norm_neg]
    ring
  have hs : sphere (0 : ℂ) |r| ⊆ closedBall 0 |r| := sphere_subset_closedBall
  have i1 : CircleIntegrable (log⁺ ‖f · - w‖) 0 r :=
    (han.meromorphicOn.mono_set hs).circleIntegrable_posLog_norm
  have i2 : CircleIntegrable (log⁺ ‖f · - w‖⁻¹) 0 r := by
    have := (han.meromorphicOn.mono_set hs).inv.circleIntegrable_posLog_norm
    simpa only [Pi.inv_apply, norm_inv] using this
  have i3 : CircleIntegrable (log⁺ ‖f ·‖) 0 r :=
    ((hf.analytic_closed hr').meromorphicOn.mono_set hs).circleIntegrable_posLog_norm
  have i4 : CircleIntegrable (fun _ : ℂ => log⁺ ‖w‖ + Real.log 2) 0 r := circleIntegrable_const _ _ _
  have e1 : circleAverage (Real.log ‖f · - w‖) 0 r
      = circleAverage (log⁺ ‖f · - w‖) 0 r - proximity f w r := by
    rw [proximity_coe, ← circleAverage_fun_sub i1 i2]
    simp only [Real.posLog_sub_posLog_inv]
  have b1 : circleAverage (log⁺ ‖f · - w‖) 0 r
      ≤ circleAverage (log⁺ ‖f ·‖) 0 r + (log⁺ ‖w‖ + Real.log 2) := by
    rw [← circleAverage_const (log⁺ ‖w‖ + Real.log 2) (0 : ℂ) r, ← circleAverage_fun_add i3 i4]
    refine circleAverage_mono i1 (i3.add i4) fun z _ => ?_
    have := Real.posLog_norm_add_le (f z) (-w)
    rw [norm_neg, ← sub_eq_add_neg] at this
    linarith
  have b2 : circleAverage (log⁺ ‖f ·‖) 0 r
      ≤ circleAverage (log⁺ ‖f · - w‖) 0 r + (log⁺ ‖w‖ + Real.log 2) := by
    rw [← circleAverage_const (log⁺ ‖w‖ + Real.log 2) (0 : ℂ) r, ← circleAverage_fun_add i1 i4]
    refine circleAverage_mono i3 (i1.add i4) fun z _ => ?_
    have := Real.posLog_norm_add_le (f z - w) w
    rw [sub_add_cancel] at this
    linarith
  rw [hN, e1, hf.characteristic_eq hr', proximity_top]
  have t1 := abs_le.1 (le_refl |t|)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hw : 0 ≤ log⁺ ‖w‖ := Real.posLog_nonneg
  exact abs_le.2 ⟨by linarith [t1.2], by linarith [t1.1]⟩

/-! ### When the characteristic is unbounded -/

lemma IsGapSeries.summable_energy (H : IsGapSeries q n a f) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Summable fun k => ‖a k‖ ^ 2 * r ^ (2 * n k) := by
  refine (summable_sq (H.summable_cr hr)).congr fun k => ?_
  rw [cr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_pow,
    ← pow_mul, mul_comm (n k) 2]

/-- If `∑ |a_k|²` diverges, then `∑ |a_k|² r^{2 n_k} → ∞` as `r → 1`. -/
lemma IsGapSeries.tendsto_energy (H : IsGapSeries q n a f)
    (ha : ¬ Summable fun k => ‖a k‖ ^ 2) : Tendsto (energy a n) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k => sq_nonneg ‖a k‖)).1 ha
  obtain ⟨N, hN⟩ := (h1.eventually_gt_atTop M).exists
  have hc : Continuous fun r : ℝ => ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * r ^ (2 * n k) := by
    fun_prop
  have h2 := (hc.tendsto 1).eventually_const_lt (u := M) (by simpa using hN)
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT one_pos] with r h3 hr
  exact h3.le.trans ((H.summable_energy hr).sum_le_tsum _
    fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))

/-- `T(r, f) → ∞` as `r → 1` exactly if `∑ |a_k|²` diverges. -/
theorem tendsto_characteristic_iff (hq : 1 < q) (hf : IsGapSeries q n a f) :
    Tendsto (characteristic f) (𝓝[<] 1) atTop ↔ ¬ Summable fun k => ‖a k‖ ^ 2 := by
  obtain ⟨C, hC⟩ := characteristic_formula hq
  constructor
  · intro hT hs
    obtain ⟨r, h1, hr⟩ := ((hT.eventually_gt_atTop
      (C + 1 / 2 * log⁺ (∑' k, ‖a k‖ ^ 2))).and (Ioo_mem_nhdsLT one_pos)).exists
    have h2 : energy a n r ≤ ∑' k, ‖a k‖ ^ 2 := (hf.summable_energy hr).tsum_le_tsum
      (fun k => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)) hs
    have h3 := Real.posLog_le_posLog
      (neg_one_lt_zero.le.trans (IsGapSeries.energy_nonneg (a := a) (n := n) hr)) h2
    linarith [(abs_le.1 (hC n a f hf r hr)).2]
  · intro ha
    refine tendsto_atTop.2 fun M => ?_
    have h1 := Real.tendsto_log_atTop.comp (hf.tendsto_energy ha)
    filter_upwards [h1.eventually_ge_atTop (2 * (M + C)), Ioo_mem_nhdsLT one_pos] with r h2 hr
    have h3 : Real.log (energy a n r) ≤ log⁺ (energy a n r) := le_max_right _ _
    simp only [Function.comp] at h2
    linarith [(abs_le.1 (hC n a f hf r hr)).1]

/-- The hypotheses of Theorem 2 hold for `∑ z^{2^k}`, so the theorem is not vacuous. -/
theorem exists_example : ∃ f : ℂ → ℂ, IsGapSeries 2 (fun k => 2 ^ k) (fun _ => 1) f ∧
    Tendsto (characteristic f) (𝓝[<] 1) atTop := by
  have H : IsGapSeries 2 (fun k => 2 ^ k) (fun _ => 1) fun z => ∑' k : ℕ, 1 * z ^ 2 ^ k := by
    refine ⟨by simp, fun k => by push_cast; rw [pow_succ'], fun z hz => Summable.hasSum ?_⟩
    simp only [one_mul]
    exact (summable_geometric_of_norm_lt_one (mem_ball_zero_iff.1 hz)).comp_injective
      (Nat.pow_right_injective le_rfl)
  exact ⟨_, H, (tendsto_characteristic_iff one_lt_two H).2 (by simp [summable_const_iff])⟩

/-- `N(r, f) = N(r, 1/g)` for `f = 1/g`, so the two counting functions agree. -/
lemma poleCounting_inv (g : ℂ → ℂ) (r : ℝ) : poleCounting g⁻¹ r = zeroCounting g 0 r := by
  simp only [poleCounting, zeroCounting, sub_zero, MeromorphicOn.divisor_inv]
  simp

end HadamardGapDeficiency
