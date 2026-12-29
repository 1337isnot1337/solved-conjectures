import Conjectures.PisotRajchmanNormality.Average
import Conjectures.PisotRajchmanNormality.SelfSim
import Conjectures.PisotRajchmanNormality.Phase
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two conditional averages

An oscillatory average along a coded point is controlled by the Fourier transform of the
self-similar probability at the overshoots of the stopping levels.
-/

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- The Fourier transform `∫ exp (2πi t u) dμ(u)`. -/
noncomputable def ft (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ u, ex (t * u) ∂μ

/-- The Rajchman property. -/
def IsRajchman (μ : Measure ℝ) : Prop := Tendsto (ft μ) (cocompact ℝ) (𝓝 0)

lemma norm_ft_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : ‖ft μ t‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ fun u => (norm_ex _).le)).trans (by simp)

lemma continuous_ft (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (ft μ) := by
  unfold ft
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun t => (continuous_ex.comp (by fun_prop)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun u => (norm_ex _).le) (integrable_const _)
    (ae_of_all _ fun u => continuous_ex.comp (by fun_prop))

lemma ex_conj (t : ℝ) : conj (ex t) = ex (-t) := by
  exact (ex_neg t).symm

lemma norm_ft_neg (μ : Measure ℝ) (t : ℝ) : ‖ft μ (-t)‖ = ‖ft μ t‖ := by
  have : ft μ (-t) = conj (ft μ t) := by
    unfold ft
    rw [← integral_conj]
    congr 1; ext u; rw [ex_conj]; congr 1; ring
  rw [this, RCLike.norm_conj]

lemma norm_ft_abs (μ : Measure ℝ) (t : ℝ) : ‖ft μ |t|‖ = ‖ft μ t‖ := by
  rcases abs_choice t with h | h <;> rw [h]
  exact norm_ft_neg μ t

/-- The length of a letter in base `b`. -/
noncomputable def lens (b : ℝ) (r : Fin m → ℝ) (j : Fin m) : ℝ := -Real.logb b |r j|

section

variable {b : ℝ} {r : Fin m → ℝ} (hb : 1 < b)
include hb

lemma lens_pos (h0 : ∀ j, r j ≠ 0) (h1 : ∀ j, |r j| < 1) (j : Fin m) : 0 < lens b r j :=
  neg_pos.2 (Real.logb_neg hb (abs_pos.2 (h0 j)) (h1 j))

lemma abs_scale (h0 : ∀ j, r j ≠ 0) (ω : Code m) (n : ℕ) :
    |scale r ω n| = b ^ (-len (lens b r) ω n) := by
  have hb0 : 0 < b := by linarith
  rw [scale, abs_prod, len, ← sum_neg_distrib, Real.rpow_sum_of_pos hb0]
  refine prod_congr rfl fun i _ => ?_
  rw [lens, neg_neg, Real.rpow_logb hb0 hb.ne' (abs_pos.2 (h0 _))]

end

/-- The stopped conditional averages. `s n` are the levels, `Ψ n` the phases, and `A` is the
derivative factor at the sampled point. -/
theorem ae_reduction {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t) {b : ℝ}
    (hb : 1 < b) {s : ℕ → ℝ} (hs : ∀ m n : ℕ, m ≤ n → (n : ℝ) - m ≤ s n - s m)
    {Ψ : ℕ → ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hlip : ∀ n x y, |Ψ n x - Ψ n y| ≤ C * b ^ s n * |x - y|)
    (hlin : ∀ᵐ x ∂μ, ∃ A : ℝ, A ≠ 0 ∧ ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∃ σ : ℝ, |σ| = 1 ∧
      ∀ z, |z - x| ≤ R * b ^ (-s n) →
        |Ψ n z - Ψ n x - A * σ * b ^ s n * (z - x)| ≤ ε) :
    ∃ C', ∀ᵐ ω ∂codeLaw p, ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, ∀ ε > 0, ∀ᶠ N in atTop,
      ‖avg (fun n => ex (Ψ n (pt r t ω))) N‖ ≤ C' * b ^ (-(k : ℝ))
        + avg (fun n => ‖ft μ (A * b ^ ((k : ℝ) - over (lens b r) (s n - k) ω))‖) N + ε := by
  have h1 := h.prob
  have h2 := h.weights.isProbabilityMeasure_code
  have hb0 : 0 < b := by linarith
  have hl := lens_pos hb h.ratio_ne h.ratio_lt
  obtain ⟨c, D, hc0, hc1, hD, hsc, hsum, hpt⟩ := exists_code_bounds h.contracting t
  have hΨc : ∀ n, Continuous (Ψ n) := fun n => by
    refine (LipschitzWith.of_dist_le_mul (K := (C * b ^ s n).toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hlip n x y
  set l := lens b r with hldef
  let Z : ℕ → Code m → ℂ := fun n ω => ex (Ψ n (pt r t ω))
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    (continuous_ex.comp (hΨc n)).measurable.comp (measurable_pt r t)
  have hZb : ∀ n ω, ‖Z n ω‖ ≤ 1 := fun n ω => (norm_ex _).le
  let E : ℝ → ℕ → Code m → ℂ := fun u n => condAvg p (hit l (s n + u)) (Z n)
  have hEd : ∀ u n, Determined (hit l (s n + u)) (E u n) := fun u n =>
    determined_condAvg (stopping_hit hl _) _
  have hEb : ∀ u n ω, ‖E u n ω‖ ≤ 1 := fun u n ω => norm_condAvg_le h.weights (hZb n) ω
  -- values of the tail
  have hdiam : ∀ ω : Code m, ∀ n ω', |pt r t (splice ω n ω') - pt r t ω|
      ≤ b ^ (-len l ω n) * (2 * D) := by
    intro ω n ω'
    rw [pt_splice h.contracting, pt_eq h.contracting t ω n, add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul, abs_scale hb h.ratio_ne]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sub _ _).trans ?_
    linarith [hpt ω', hpt fun i => ω (n + i)]
  -- the martingale part
  have hmart : ∀ k : ℕ, ∀ᵐ ω ∂codeLaw p,
      Tendsto (avg fun n => E k n ω - E (-(k : ℝ)) n ω) atTop (𝓝 0) := by
    intro k
    refine ae_tendsto_avg_zero (C := 2) (fun n => ((hEd _ _).measurable (stopping_hit hl _)).sub
      ((hEd _ _).measurable (stopping_hit hl _))) (fun n ω => ?_) (2 * k) fun i n hin => ?_
    · refine (norm_sub_le _ _).trans ?_
      linarith [hEb k n ω, hEb (-k) n ω]
    · have h3 : s i + k ≤ s n + -(k : ℝ) := by
        have h4 := hs i n (by omega)
        have h5 : (i : ℝ) + 2 * k ≤ n := by exact_mod_cast hin
        linarith
      refine integral_mul_condAvg_sub h.weights (stopping_hit hl _) (stopping_hit hl _)
        (hit_mono hl (by linarith)) (H := fun ω => conj (E k i ω - E (-(k : ℝ)) i ω)) (C := 2)
        ?_ (fun ω => ?_) (hZm n) (hZb n)
      · have h4 := (hEd k i).mono (hit_mono hl h3)
        have h5 := (hEd (-(k : ℝ)) i).mono (hit_mono hl (h3.trans' (by linarith)))
        intro ω ω' hω
        simp only [h4 ω ω' hω, h5 ω ω' hω]
      · rw [RCLike.norm_conj]
        refine (norm_sub_le _ _).trans ?_
        linarith [hEb k i ω, hEb (-k) i ω]
  -- the fine part
  have hfine : ∀ (k n : ℕ) ω, ‖Z n ω - E k n ω‖
      ≤ 2 * Real.pi * C * (2 * D) * b ^ (-(k : ℝ)) := by
    intro k n ω
    have e1 : Z n ω - E k n ω
        = ∫ ω', (Z n ω - Z n (splice ω (hit l (s n + k) ω) ω')) ∂codeLaw p := by
      rw [integral_sub (integrable_const _)]
      · simp [E, condAvg]
      · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun _ => hZb _ _)
        exact ((hZm n).comp ((measurable_splice _).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    rw [e1]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω' => ?_)).trans
      (by simp only [probReal_univ, mul_one]; exact le_rfl)
    refine (norm_ex_sub_le _ _).trans ?_
    have e2 := hdiam ω (hit l (s n + k) ω) ω'
    have e3 : b ^ (-len l ω (hit l (s n + k) ω)) ≤ b ^ (-(s n + k)) :=
      Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg (le_len_hit hl _ ω))
    have e4 : b ^ s n * b ^ (-(s n + k)) = b ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add hb0]; congr 1; ring
    calc _ ≤ 2 * Real.pi * (C * b ^ s n * (b ^ (-(s n + k)) * (2 * D))) := by
          gcongr
          rw [abs_sub_comm]
          refine (hlip _ _ _).trans ?_
          gcongr
          exact e2.trans (by gcongr)
      _ = _ := by rw [← e4]; ring
  -- the coarse part
  have hcoarse : ∀ᵐ ω ∂codeLaw p, ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n in atTop,
      ‖E (-(k : ℝ)) n ω‖ ≤ ‖ft μ (A * b ^ ((k : ℝ) - over l (s n - k) ω))‖ + ε := by
    rw [← h.map_pt] at hlin
    filter_upwards [ae_of_ae_map (measurable_pt r t).aemeasurable hlin] with ω hω
    obtain ⟨A, hA, hω⟩ := hω
    refine ⟨|A|, abs_pos.2 hA, fun k ε hε => ?_⟩
    filter_upwards [hω (b ^ (k : ℝ) * (2 * D)) (ε / (2 * Real.pi)) (by positivity)] with n hn
    obtain ⟨σ, hσ, hn⟩ := hn
    set τ := hit l (s n + -(k : ℝ)) ω with hτ
    set x := pt r t ω with hx
    set q := scale r ω τ with hq
    set d := trans r t ω τ with hd
    set y := A * σ * b ^ s n with hy
    have e1 : ∀ ω', ‖Z n (splice ω τ ω') - ex (Ψ n x - y * x + y * d) * ex (y * q * pt r t ω')‖
        ≤ ε := by
      intro ω'
      have e2 := hdiam ω τ ω'
      have e3 : b ^ (-len l ω τ) ≤ b ^ (k : ℝ) * b ^ (-s n) := by
        rw [← Real.rpow_add hb0]
        refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
        linarith [le_len_hit hl (s n + -(k : ℝ)) ω]
      have e4 := hn _ (e2.trans ((mul_le_mul_of_nonneg_right e3 (by positivity)).trans
        (le_of_eq (by ring))))
      rw [← ex_add]
      refine (norm_ex_sub_le _ _).trans ?_
      have e5 : Ψ n (pt r t (splice ω τ ω')) - (Ψ n x - y * x + y * d + y * q * pt r t ω')
          = Ψ n (pt r t (splice ω τ ω')) - Ψ n x - y * (pt r t (splice ω τ ω') - x) := by
        rw [pt_splice h.contracting]; ring
      rw [e5]
      calc _ ≤ 2 * Real.pi * (ε / (2 * Real.pi)) := by gcongr
        _ = ε := by field_simp
    have hi1 : Integrable (fun ω' => Z n (splice ω τ ω')) (codeLaw p) :=
      Integrable.of_bound ((hZm n).comp ((measurable_splice _).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
          (ae_of_all _ fun _ => hZb _ _)
    have hm2 : Measurable fun u : ℝ => ex (y * q * u) :=
      (continuous_ex.comp (by fun_prop)).measurable
    have hi2 : Integrable (fun ω' => ex (Ψ n x - y * x + y * d) * ex (y * q * pt r t ω'))
        (codeLaw p) :=
      (Integrable.of_bound (hm2.comp (measurable_pt r t)).aestronglyMeasurable 1
        (ae_of_all _ fun _ => (norm_ex _).le)).const_mul _
    have e6 : ∫ ω', ex (y * q * pt r t ω') ∂codeLaw p = ft μ (y * q) := by
      unfold ft
      conv_rhs => rw [← h.map_pt]
      rw [integral_map (measurable_pt r t).aemeasurable hm2.aestronglyMeasurable]
    have e7 : ‖E (-(k : ℝ)) n ω - ex (Ψ n x - y * x + y * d) * ft μ (y * q)‖ ≤ ε := by
      rw [← e6, ← integral_const_mul]
      change ‖∫ ω', Z n (splice ω τ ω') ∂codeLaw p - _‖ ≤ ε
      rw [← integral_sub hi1 hi2]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ e1)).trans (by simp)
    have e8 : ‖ft μ (|A| * b ^ ((k : ℝ) - over l (s n - k) ω))‖ = ‖ft μ (y * q)‖ := by
      rw [← norm_ft_abs μ (y * q), hy, abs_mul, abs_mul, abs_mul, hσ, mul_one, hq,
        abs_scale hb h.ratio_ne, abs_of_pos (Real.rpow_pos_of_pos hb0 _), mul_assoc,
        ← Real.rpow_add hb0]
      congr 4
      unfold over
      rw [hτ, ← hldef, show s n + -(k : ℝ) = s n - k from (sub_eq_add_neg _ _).symm]; ring
    rw [e8]
    calc _ = ‖ex (Ψ n x - y * x + y * d) * ft μ (y * q)
          + (E (-(k : ℝ)) n ω - ex (Ψ n x - y * x + y * d) * ft μ (y * q))‖ := by
          rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, norm_ex, one_mul]) e7)
  refine ⟨2 * Real.pi * C * (2 * D), ?_⟩
  filter_upwards [ae_all_iff.2 hmart, hcoarse] with ω hω1 hω2
  obtain ⟨A, hA, hω2⟩ := hω2
  refine ⟨A, hA, fun k ε hε => ?_⟩
  set F : ℕ → ℝ := fun n => ‖ft μ (A * b ^ ((k : ℝ) - over l (s n - k) ω))‖ with hF
  -- the excess of the coarse part
  let G : ℕ → ℝ := fun n => max (‖E (-(k : ℝ)) n ω‖ - F n) 0
  have hG : Tendsto (avg G) atTop (𝓝 0) := by
    refine tendsto_avg (Metric.tendsto_atTop.2 fun δ hδ => ?_)
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hω2 k (δ / 2) (by positivity))
    refine ⟨n0, fun n hn => ?_⟩
    have := hn0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
    exact max_lt (by simp only [hF]; linarith) hδ
  have e1 := (hω1 k).norm
  rw [norm_zero] at e1
  filter_upwards [e1.eventually (gt_mem_nhds (half_pos hε)),
    hG.eventually (gt_mem_nhds (half_pos hε))] with N hN1 hN2
  have e2 : avg (fun n => ex (Ψ n (pt r t ω))) N = avg (fun n => Z n ω - E k n ω) N
      + avg (fun n => E k n ω - E (-(k : ℝ)) n ω) N + avg (fun n => E (-(k : ℝ)) n ω) N := by
    rw [← avg_add, ← avg_add]
    exact avg_congr fun n _ => by simp only [Z]; ring
  have e3 : ‖avg (fun n => Z n ω - E k n ω) N‖ ≤ 2 * Real.pi * C * (2 * D) * b ^ (-(k : ℝ)) :=
    norm_avg_le_const (by positivity) (fun n _ => hfine k n ω) N
  have e4 : ‖avg (fun n => E (-(k : ℝ)) n ω) N‖ ≤ avg F N + avg G N := by
    refine (norm_avg_le _ _).trans ?_
    rw [← avg_add]
    refine avg_mono fun n _ => ?_
    have := le_max_left (‖E (-(k : ℝ)) n ω‖ - F n) 0
    simp only [G]; linarith
  rw [e2]
  refine (norm_add₃_le).trans ?_
  linarith

end PisotRajchmanNormality
