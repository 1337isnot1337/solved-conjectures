import Conjectures.MauldinMatrixSubrings.CharProd
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier decay of multiplicative convolutions

The one published theorem used without proof: T. Orponen, N. de Saxcé and P. Shmerkin,
*On the Fourier decay of multiplicative convolutions*, arXiv 2309.03068v2, Theorem 1.5. It is stated
as the proposition `ODSTheorem`. We deduce from it the form used below, in which the energy condition
is replaced by a condition on the masses of balls.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

/-- The kernels allowed in the regularisation: smooth, nonnegative, even and nonincreasing in `|x|`,
bounded below by a positive constant on `[-1/2,1/2]`, zero outside `[-1,1]`, with integral one. -/
structure IsKernel (P : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) P
  nonneg : ∀ x, 0 ≤ P x
  even : ∀ x, P (-x) = P x
  antitone : AntitoneOn P (Ici 0)
  lower : ∃ c, 0 < c ∧ ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), c ≤ P x
  support : ∀ x, 1 < |x| → P x = 0
  integral : ∫ x, P x = 1

/-- The density of `μ` at scale `δ`: the convolution of `μ` with `δ⁻¹ P(·/δ)`. -/
def regularise (P : ℝ → ℝ) (δ : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ t, δ⁻¹ * P ((x - t) / δ) ∂μ

/-- The `s`-energy at scale `δ`. -/
def energyAt (P : ℝ → ℝ) (δ s : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x - y| ^ (-s) * ENNReal.ofReal (regularise P δ μ x) *
    ENNReal.ofReal (regularise P δ μ y)

/-- **Orponen–de Saxcé–Shmerkin, Theorem 1.5**, for some fixed kernel. For exponents
`s₁, …, s_n ∈ (0,1]` with sum larger than one, measures on `[-1,1]` whose `s_j`-energies at scale
`δ` are at most `δ^(-ε)` have a multiplicative convolution with polynomial Fourier decay at
frequencies between `δ⁻¹` and `2 δ⁻¹`. -/
def ODSTheorem : Prop :=
  ∃ P : ℝ → ℝ, IsKernel P ∧ ∀ n : ℕ, 2 ≤ n → ∀ s : Fin n → ℝ, (∀ j, 0 < s j ∧ s j ≤ 1) →
    1 < ∑ j, s j → ∃ δ₀ ε τ : ℝ, (0 < δ₀ ∧ δ₀ ≤ 1) ∧ (0 < ε ∧ ε ≤ 1) ∧ (0 < τ ∧ τ ≤ 1) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ μ : Fin n → Measure ℝ, (∀ j, IsProbabilityMeasure (μ j)) →
        (∀ j, μ j (Icc (-1) 1)ᶜ = 0) →
        (∀ j, energyAt P δ (s j) (μ j) ≤ ENNReal.ofReal (δ ^ (-ε))) →
        ∀ ξ : ℝ, δ⁻¹ ≤ |ξ| → |ξ| ≤ 2 * δ⁻¹ →
          ‖∫ x : Fin n → ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * ((∏ j, x j : ℝ) : ℂ))
            ∂Measure.pi μ‖ ≤ |ξ| ^ (-τ)

/-- Decay for `k` factors: probability measures on `[-1,1]` giving mass at most `δ^(-η) r^t` to
intervals of radius `r ≥ δ`, where `δ ≤ δ₀`, have a multiplicative convolution whose characteristic
function is at most `δ^τ` at `± 2π/δ`. -/
def DecayAt (t : ℝ) (k : ℕ) (η τ δ₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ ν : Fin k → FiniteMeasure ℝ, (∀ j, (ν j).mass = 1) →
    (∀ j, (ν j : Measure ℝ) (Icc (-1) 1)ᶜ = 0) →
    (∀ j x r, δ ≤ r → (ν j : Measure ℝ) (closedBall x r) ≤ ENNReal.ofReal (δ ^ (-η) * r ^ t)) →
    ∀ c : ℝ, |c| = 2 * Real.pi / δ → ‖charP (List.ofFn ν) c‖ ≤ δ ^ τ

/-- The form of the decay theorem used here: for `0 < t < 1` there is decay for every large enough
number of factors. -/
def MultDecay : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η τ δ₀ : ℝ, 0 < η ∧ 0 < τ ∧ 0 < δ₀ ∧
    DecayAt t k η τ δ₀

/-! ### Balls control the energy -/

variable {P : ℝ → ℝ}

theorem kernel_le (hP : IsKernel P) (x : ℝ) : P x ≤ P 0 := by
  rcases le_total 0 x with h | h
  · exact hP.antitone (by simp) h h
  · rw [← hP.even]; exact hP.antitone (by simp) (by simpa using h) (by simpa using h)

theorem ofReal_regularise (hP : IsKernel P) {δ : ℝ} (hδ : 0 < δ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (x : ℝ) : ENNReal.ofReal (regularise P δ μ x) =
      ∫⁻ t, ENNReal.ofReal (δ⁻¹ * P ((x - t) / δ)) ∂μ := by
  have hc : Continuous P := hP.smooth.continuous
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun t =>
    mul_nonneg (inv_nonneg.2 hδ.le) (hP.nonneg _))
  refine Integrable.of_bound (by fun_prop : Continuous fun t =>
    δ⁻¹ * P ((x - t) / δ)).aestronglyMeasurable (δ⁻¹ * P 0) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hδ.le) (hP.nonneg _))]
  gcongr; exact kernel_le hP _

theorem lintegral_kernel (hP : IsKernel P) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (δ⁻¹ * P ((x - t) / δ)) = 1 := by
  have hint : Integrable P := integrable_of_integral_eq_one hP.integral
  have hint' : Integrable fun x => δ⁻¹ * P ((x - t) / δ) :=
    ((hint.comp_div hδ.ne').comp_sub_right t).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun x =>
    mul_nonneg (inv_nonneg.2 hδ.le) (hP.nonneg _)), integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x => P (x / δ)) t, Measure.integral_comp_div, hP.integral]
  simp [abs_of_pos hδ, hδ.ne']

/-- Mass of an interval for the regularised measure. -/
theorem lintegral_regularise_ball (hP : IsKernel P) {δ : ℝ} (hδ : 0 < δ) {t H : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hH : 0 ≤ H) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hb : ∀ x r, δ ≤ r → μ (closedBall x r) ≤ ENNReal.ofReal (H * r ^ t)) (x : ℝ) {r : ℝ}
    (hr : 0 < r) : ∫⁻ y in closedBall x r, ENNReal.ofReal (regularise P δ μ y) ≤
      ENNReal.ofReal ((2 * P 0 + 2) * H * r ^ t) := by
  have hP0 : 0 ≤ P 0 := hP.nonneg 0
  have hzero : ∀ y u, u ∉ closedBall y δ → P ((y - u) / δ) = 0 := by
    intro y u hu
    refine hP.support _ ?_
    rw [abs_div, abs_of_pos hδ, one_lt_div hδ, ← Real.dist_eq, dist_comm]
    simpa using hu
  simp_rw [ofReal_regularise hP hδ μ]
  rcases le_total r δ with hrδ | hrδ
  · have hpt : ∀ y, ∫⁻ u, ENNReal.ofReal (δ⁻¹ * P ((y - u) / δ)) ∂μ ≤
        ENNReal.ofReal (δ⁻¹ * P 0 * (H * δ ^ t)) := by
      intro y
      calc _ ≤ ∫⁻ u, (closedBall y δ).indicator (fun _ => ENNReal.ofReal (δ⁻¹ * P 0)) u ∂μ := by
            refine lintegral_mono fun u => ?_
            by_cases hu : u ∈ closedBall y δ
            · rw [indicator_of_mem hu]
              refine ENNReal.ofReal_le_ofReal ?_
              gcongr; exact kernel_le hP _
            · rw [indicator_of_notMem hu, hzero y u hu]; simp
        _ = ENNReal.ofReal (δ⁻¹ * P 0) * μ (closedBall y δ) :=
            lintegral_indicator_const measurableSet_closedBall _
        _ ≤ ENNReal.ofReal (δ⁻¹ * P 0) * ENNReal.ofReal (H * δ ^ t) := by gcongr; exact hb y δ le_rfl
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    calc _ ≤ ∫⁻ _y in closedBall x r, ENNReal.ofReal (δ⁻¹ * P 0 * (H * δ ^ t)) :=
          lintegral_mono fun y => hpt y
      _ = ENNReal.ofReal (δ⁻¹ * P 0 * (H * δ ^ t) * (2 * r)) := by
          rw [setLIntegral_const, Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : δ⁻¹ * δ ^ t ≤ r⁻¹ * r ^ t := by
            have e : ∀ z : ℝ, 0 < z → z⁻¹ * z ^ t = z ^ (t - 1) := fun z hz => by
              rw [Real.rpow_sub_one hz.ne']; ring
            rw [e δ hδ, e r hr]
            exact Real.rpow_le_rpow_of_nonpos hr hrδ (by linarith)
          have h2 : 0 ≤ 2 * H * r ^ t := by positivity
          calc _ = (2 * P 0 * H * r) * (δ⁻¹ * δ ^ t) := by ring
            _ ≤ (2 * P 0 * H * r) * (r⁻¹ * r ^ t) := by gcongr
            _ = 2 * P 0 * H * r ^ t := by field_simp
            _ ≤ _ := by linarith
  · have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (δ⁻¹ * P ((p.1 - p.2) / δ)) := by
      have hc : Continuous P := hP.smooth.continuous
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => δ⁻¹ * P ((p.1 - p.2) / δ)).measurable.ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc _ ≤ ∫⁻ u, (closedBall x (2 * r)).indicator (fun _ => 1) u ∂μ := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ closedBall x (2 * r)
          · rw [indicator_of_mem hu, ← lintegral_kernel hP hδ u]
            exact setLIntegral_le_lintegral _ _
          · rw [indicator_of_notMem hu]
            refine le_of_eq ?_
            refine (setLIntegral_congr_fun measurableSet_closedBall
              (g := fun _ => 0) fun y hy => ?_).trans lintegral_zero
            simp only
            rw [hzero y u fun hyu => hu ?_]
            · simp
            · rw [mem_closedBall] at *
              linarith [dist_triangle u y x]
      _ = μ (closedBall x (2 * r)) := by
          rw [lintegral_indicator_const measurableSet_closedBall, one_mul]
      _ ≤ ENNReal.ofReal (H * (2 * r) ^ t) := hb _ _ (by linarith)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ t ≤ 2 := by
            calc (2 : ℝ) ^ t ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two ht1.le
              _ = 2 := Real.rpow_one 2
          rw [Real.mul_rpow two_pos.le hr.le]
          have h2 : 0 ≤ H * r ^ t := by positivity
          nlinarith [mul_nonneg hP0 h2]

theorem kernel_pow_le {s : ℝ} (hs : 0 < s) {z : ℝ} (hz : z ≠ 0) :
    ENNReal.ofReal |z| ^ (-s) ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (2 ^ (((j : ℝ) + 1) * s)) *
      (closedBall (0 : ℝ) (2 ^ (-(j : ℝ)))).indicator (fun _ => 1) z := by
  have hz0 : 0 < |z| := abs_pos.2 hz
  rcases le_or_gt 1 |z| with h | h
  · refine le_trans ?_ le_self_add
    rw [ENNReal.ofReal_rpow_of_pos hz0]
    refine ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith))
  · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one hz0 h.le (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have e : ∀ i : ℕ, ((1 : ℝ) / 2) ^ i = 2 ^ (-(i : ℝ)) := fun i => by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    refine le_trans ?_ (le_add_left (ENNReal.le_tsum j))
    rw [indicator_of_mem (by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, ← e]; exact hj2),
      mul_one, ENNReal.ofReal_rpow_of_pos hz0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [e] at hj1
    calc |z| ^ (-s) ≤ (2 ^ (-((j + 1 : ℕ) : ℝ))) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hj1.le (by linarith)
      _ = _ := by rw [← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring

/-- The energy bound: the constant depends only on the kernel and the exponent. -/
theorem energyAt_le (hP : IsKernel P) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ δ H : ℝ, 0 < δ → 1 ≤ H → ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∀ x r, δ ≤ r → μ (closedBall x r) ≤ ENNReal.ofReal (H * r ^ t)) →
      energyAt P δ (t / 2) μ ≤ ENNReal.ofReal (C * H) := by
  set A : ℝ := 2 * P 0 + 2 with hA
  have hP0 : 0 ≤ P 0 := hP.nonneg 0
  set q : ℝ := 2 ^ (-(t / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq' : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨1 + 2 * A * (1 - q)⁻¹, by positivity, fun δ H hδ hH μ hμ hb => ?_⟩
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hreg : Measurable fun y => ENNReal.ofReal (regularise P δ μ y) := by
    simp_rw [ofReal_regularise hP hδ μ]
    have hc : Continuous P := hP.smooth.continuous
    exact Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => ENNReal.ofReal (δ⁻¹ * P ((p.1 - p.2) / δ)))
      (by fun_prop : Continuous fun p : ℝ × ℝ => δ⁻¹ * P ((p.1 - p.2) / δ)).measurable.ennreal_ofReal
  have hone : ∫⁻ y, ENNReal.ofReal (regularise P δ μ y) = 1 := by
    simp_rw [ofReal_regularise hP hδ μ]
    have hc : Continuous P := hP.smooth.continuous
    rw [lintegral_lintegral_swap ((by fun_prop : Continuous fun p : ℝ × ℝ =>
      δ⁻¹ * P ((p.1 - p.2) / δ)).measurable.ennreal_ofReal).aemeasurable]
    simp [lintegral_kernel hP hδ]
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal |x - y| ^ (-(t / 2)) *
      ENNReal.ofReal (regularise P δ μ y) ≤ ENNReal.ofReal ((1 + 2 * A * (1 - q)⁻¹) * H) := by
    intro x
    have hterm : ∀ j : ℕ, Measurable fun y => ENNReal.ofReal (2 ^ (((j : ℝ) + 1) * (t / 2))) *
        (closedBall x (2 ^ (-(j : ℝ)))).indicator (fun _ => 1) y *
          ENNReal.ofReal (regularise P δ μ y) := fun j =>
      ((measurable_const.indicator measurableSet_closedBall).const_mul _).mul hreg
    calc _ ≤ ∫⁻ y, (1 + ∑' j : ℕ, ENNReal.ofReal (2 ^ (((j : ℝ) + 1) * (t / 2))) *
          (closedBall x (2 ^ (-(j : ℝ)))).indicator (fun _ => 1) y) *
            ENNReal.ofReal (regularise P δ μ y) := by
          refine lintegral_mono_ae ?_
          have : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff, measure_singleton]
          filter_upwards [this] with y hy
          gcongr
          refine (kernel_pow_le (by linarith) (sub_ne_zero.2 hy.symm)).trans (le_of_eq ?_)
          congr 1
          refine tsum_congr fun j => ?_
          congr 1
          have : x - y ∈ closedBall (0 : ℝ) (2 ^ (-(j : ℝ))) ↔ y ∈ closedBall x (2 ^ (-(j : ℝ))) := by
            rw [mem_closedBall, dist_zero_right, mem_closedBall, dist_comm, Real.dist_eq,
              Real.norm_eq_abs]
          by_cases hy : y ∈ closedBall x (2 ^ (-(j : ℝ)))
          · rw [indicator_of_mem hy, indicator_of_mem (this.2 hy)]
          · rw [indicator_of_notMem hy, indicator_of_notMem (mt this.1 hy)]
      _ = 1 + ∑' j : ℕ, ENNReal.ofReal (2 ^ (((j : ℝ) + 1) * (t / 2))) *
          ∫⁻ y in closedBall x (2 ^ (-(j : ℝ))), ENNReal.ofReal (regularise P δ μ y) := by
          have e : ∀ (F : ℕ → ℝ≥0∞) (z : ℝ≥0∞), (1 + ∑' j, F j) * z = z + ∑' j, F j * z :=
            fun F z => by rw [add_mul, one_mul, ENNReal.tsum_mul_right]
          simp_rw [e]
          rw [lintegral_add_left hreg, hone, lintegral_tsum fun j => (hterm j).aemeasurable]
          congr 1
          refine tsum_congr fun j => ?_
          rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul _
            (hreg.indicator measurableSet_closedBall)]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ closedBall x (2 ^ (-(j : ℝ)))
          · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, zero_mul]
      _ ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (2 * A * H * q ^ j) := by
          gcongr with j
          refine (mul_le_mul_right (lintegral_regularise_ball hP hδ ht0 ht1 hH0 hb x
            (by positivity)) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : (2 : ℝ) ^ (((j : ℝ) + 1) * (t / 2)) * (2 ^ (-(j : ℝ))) ^ t = 2 ^ (t / 2) * q ^ j := by
            rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
          have e2 : (2 : ℝ) ^ (t / 2) ≤ 2 := by
            calc (2 : ℝ) ^ (t / 2) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
              _ = 2 := Real.rpow_one 2
          calc _ = (A * H) * (2 ^ (((j : ℝ) + 1) * (t / 2)) * (2 ^ (-(j : ℝ))) ^ t) := by ring
            _ = (A * H) * (2 ^ (t / 2) * q ^ j) := by rw [e1]
            _ ≤ (A * H) * (2 * q ^ j) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (1 + 2 * A * H * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            ((summable_geometric_of_lt_one hq0.le hq1).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one hq0.le hq1, ENNReal.ofReal_add zero_le_one (by positivity),
            ENNReal.ofReal_one]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ 2 * A * (1 - q)⁻¹ := by positivity
          nlinarith
  calc energyAt P δ (t / 2) μ = ∫⁻ x, ENNReal.ofReal (regularise P δ μ x) *
        ∫⁻ y, ENNReal.ofReal |x - y| ^ (-(t / 2)) * ENNReal.ofReal (regularise P δ μ y) := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul _ (by fun_prop)]
        exact lintegral_congr fun y => by ring
    _ ≤ ∫⁻ x, ENNReal.ofReal (regularise P δ μ x) *
        ENNReal.ofReal ((1 + 2 * A * (1 - q)⁻¹) * H) :=
        lintegral_mono fun x => mul_le_mul_right (hinner x) _
    _ = _ := by rw [lintegral_mul_const _ hreg, hone, one_mul]

theorem multDecay_of_ods (h : ODSTheorem) : MultDecay := by
  obtain ⟨P, hP, h⟩ := h
  intro t ht0 ht1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / t)
  refine ⟨N + 2, fun k hk => ?_⟩
  have hsum : 1 < ∑ _j : Fin k, t / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_lt_iff₀ ht0] at hN
    have : (N : ℝ) + 2 ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨δ₀, ε, τ, ⟨hδ₀, hδ₀1⟩, ⟨hε, -⟩, ⟨hτ, -⟩, h⟩ := h k (by omega) (fun _ => t / 2)
    (fun _ => ⟨by linarith, by linarith⟩) hsum
  obtain ⟨C, hC, hE⟩ := energyAt_le hP ht0 ht1
  have hlim : Tendsto (fun δ : ℝ => δ ^ (ε / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (ε / 2) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨δ₁, hδ₁, hδ₁C⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hlim.eventually (ge_mem_nhds (inv_pos.2 hC)))
  refine ⟨ε / 2, τ, min δ₀ δ₁, by linarith, hτ, lt_min hδ₀ hδ₁, fun δ hδ hδle ν hν hsupp hball c hc => ?_⟩
  have hδ1 : δ ≤ 1 := hδle.trans ((min_le_left _ _).trans hδ₀1)
  have hprob : ∀ j, IsProbabilityMeasure (ν j : Measure ℝ) := fun j =>
    isProbabilityMeasure_of_mass (hν j)
  have hCδ : C * δ ^ (-(ε / 2)) ≤ δ ^ (-ε) := by
    have h1 : δ ^ (ε / 2) ≤ C⁻¹ := hδ₁C ⟨hδ, hδle.trans (min_le_right _ _)⟩
    have h2 : δ ^ (-(ε / 2)) = δ ^ (-ε) * δ ^ (ε / 2) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    rw [h2]
    calc C * (δ ^ (-ε) * δ ^ (ε / 2)) ≤ C * (δ ^ (-ε) * C⁻¹) := by gcongr
      _ = _ := by field_simp
  have hπ := Real.pi_pos
  have hξ : |(-(c / (2 * Real.pi)))| = δ⁻¹ := by
    rw [abs_neg, abs_div, hc, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    field_simp
  have := h δ hδ (hδle.trans (min_le_left _ _)) (fun j => ν j) hprob hsupp (fun j =>
    (hE δ (δ ^ (-(ε / 2))) hδ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)) _
      (hprob j) (hball j)).trans (ENNReal.ofReal_le_ofReal hCδ)) (-(c / (2 * Real.pi))) hξ.ge
    (by rw [hξ]; linarith [inv_pos.2 hδ])
  rw [hξ, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le, inv_inv] at this
  rw [charP_ofFn]
  refine le_trans (le_of_eq ?_) this
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  field_simp

end

end MauldinMatrixSubrings
