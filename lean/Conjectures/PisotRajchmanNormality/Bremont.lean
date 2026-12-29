import Conjectures.PisotRajchmanNormality.Converse
import Conjectures.PisotRajchmanNormality.PisotTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier decay for homogeneous self-similar probabilities

For maps `u ↦ u / β + t j` with a common ratio and not all `t j` equal, failure of the Rajchman
property forces `β` to be a Pisot number. This is the case of equal ratios of Brémont's theorem.
-/

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- Characters detect the distance to the nearest integer. -/
lemma four_mul_abs_sub_round_le (x : ℝ) : 4 * |x - round x| ≤ ‖ex x - 1‖ := by
  set y := x - round x with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have h1 : ex x = ex y := by
    have : x = y + round x := by rw [hy]; ring
    conv_lhs => rw [this, ex_add_int]
  have h2 : ‖ex y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
    have h3 := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * y)
    have h4 : ex y = Complex.exp (Complex.I * (2 * Real.pi * y : ℝ)) := by
      unfold ex; congr 1; push_cast; ring
    rw [h4, h3, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos two_pos]
    congr 3; ring
  have h3 : 2 / Real.pi * |Real.pi * y| ≤ |Real.sin (Real.pi * y)| := by
    refine Real.mul_abs_le_abs_sin ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [h1, h2]
  rw [abs_mul, abs_of_pos Real.pi_pos] at h3
  have h4 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by
    field_simp
  linarith

section

variable {μ : Measure ℝ} {p t : Fin m → ℝ} {β : ℝ}

/-- The trigonometric polynomial of the translations. -/
noncomputable def mask (p t : Fin m → ℝ) (ξ : ℝ) : ℂ := ∑ j, (p j : ℂ) * ex (ξ * t j)

lemma ft_step (h : IsSelfSimilar μ p (fun _ => β⁻¹) t) (hβ : 1 < β) (ξ : ℝ) :
    ft μ (ξ * β) = mask p t (ξ * β) * ft μ ξ := by
  have h1 := h.prob
  have hm : ∀ j, Measurable fun u : ℝ => β⁻¹ * u + t j := fun j => by fun_prop
  have hex : Continuous fun u => ex (ξ * β * u) := continuous_ex.comp (by fun_prop)
  unfold ft
  conv_lhs => rw [h.invariant]
  rw [integral_finsetSum_measure]
  · rw [mask, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_map (hm j).aemeasurable hex.aestronglyMeasurable,
      ENNReal.toReal_ofReal (h.weights.pos j).le, Complex.real_smul, mul_assoc,
      ← integral_const_mul (ex (ξ * β * t j))]
    refine congrArg ((p j : ℂ) * ·) (integral_congr_ae (ae_of_all _ fun u => ?_))
    change ex (ξ * β * (β⁻¹ * u + t j)) = ex (ξ * β * t j) * ex (ξ * u)
    rw [← ex_add]; congr 1
    have : β ≠ 0 := by linarith
    field_simp; ring
  · intro j _
    have := Measure.isProbabilityMeasure_map_iff (μ := μ) (hm j).aemeasurable |>.2 h.prob
    exact (Integrable.of_bound hex.aestronglyMeasurable 1 (ae_of_all _ fun _ =>
      (norm_ex _).le)).smul_measure ENNReal.ofReal_ne_top

lemma norm_mask_le (hp : Weights p) (ξ : ℝ) : ‖mask p t ξ‖ ≤ 1 := by
  refine (norm_sum_le_of_le (f := fun j => (p j : ℂ) * ex (ξ * t j)) (n := p) _
    fun j _ => ?_).trans hp.sum.le
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp.pos j).le]

/-- The defect of the mask bounds the distances of the differences to the integers. -/
lemma mask_defect (hp : Weights p) {i j : Fin m} (hij : i ≠ j) (ξ : ℝ) :
    ((t i - t j) * ξ - round ((t i - t j) * ξ)) ^ 2
      ≤ (min (p i) (p j))⁻¹ * (1 - ‖mask p t ξ‖ ^ 2) := by
  set φ := mask p t ξ with hφ
  let z : Fin m → ℂ := fun k => ex (ξ * t k)
  have hvar : ∑ k, p k * ‖z k - φ‖ ^ 2 = 1 - ‖φ‖ ^ 2 := by
    have h1 : ∀ k, ‖z k - φ‖ ^ 2 = 1 - 2 * (z k * conj φ).re + ‖φ‖ ^ 2 := by
      intro k
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_ex]
      ring
    have h2 : ∑ k, p k * (z k * conj φ).re = ‖φ‖ ^ 2 := by
      have h3 : ((∑ k, (p k : ℂ) * z k) * conj φ).re = ‖φ‖ ^ 2 := by
        change (φ * conj φ).re = _
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [← h3, sum_mul, Complex.re_sum]
      exact sum_congr rfl fun k _ => by rw [mul_assoc, Complex.re_ofReal_mul]
    calc _ = ∑ k, (p k - 2 * (p k * (z k * conj φ).re) + p k * ‖φ‖ ^ 2) :=
          sum_congr rfl fun k _ => by rw [h1]; ring
      _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h2, ← sum_mul, hp.sum]; ring
  set c := min (p i) (p j) with hc
  have hc0 : 0 < c := lt_min (hp.pos i) (hp.pos j)
  have h1 : p i * ‖z i - φ‖ ^ 2 + p j * ‖z j - φ‖ ^ 2 ≤ 1 - ‖φ‖ ^ 2 := by
    rw [← hvar, ← sum_pair hij (f := fun k => p k * ‖z k - φ‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (hp.pos k).le (by positivity)
  have h2 : ‖z i - z j‖ ≤ ‖z i - φ‖ + ‖z j - φ‖ := by
    rw [show z i - z j = (z i - φ) - (z j - φ) by ring]; exact norm_sub_le _ _
  have h3 : 4 * |(t i - t j) * ξ - round ((t i - t j) * ξ)| ≤ ‖z i - z j‖ := by
    refine (four_mul_abs_sub_round_le _).trans (le_of_eq ?_)
    have h4 : z i - z j = ex (ξ * t j) * (ex ((t i - t j) * ξ) - 1) := by
      simp only [z]
      rw [mul_sub, ← ex_add, mul_one]; congr 2; ring
    rw [h4, norm_mul, norm_ex, one_mul]
  set D := |(t i - t j) * ξ - round ((t i - t j) * ξ)| with hD
  have h5 : c * D ^ 2 ≤ 1 - ‖φ‖ ^ 2 := by
    refine le_trans ?_ h1
    have h6 : c * ‖z i - φ‖ ^ 2 ≤ p i * ‖z i - φ‖ ^ 2 := by gcongr; exact min_le_left _ _
    have h7 : c * ‖z j - φ‖ ^ 2 ≤ p j * ‖z j - φ‖ ^ 2 := by gcongr; exact min_le_right _ _
    refine le_trans ?_ (add_le_add h6 h7)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have h8 : 0 ≤ D := abs_nonneg _
    have h9 := h3.trans h2
    nlinarith [sq_nonneg (‖z i - φ‖ - ‖z j - φ‖), norm_nonneg (z i - φ), norm_nonneg (z j - φ)]
  rw [← sq_abs, ← hD, inv_mul_eq_div, le_div_iff₀ hc0]
  linarith

/-- **Fourier decay for a common ratio.** -/
theorem isRajchman_of_not_isPisot (h : IsSelfSimilar μ p (fun _ => β⁻¹) t) (hβ : 1 < β)
    (hnp : ¬ IsPisot β) (ht : ∃ i j, t i ≠ t j) : IsRajchman μ := by
  by_contra hnR
  have h1 := h.prob
  obtain ⟨i, j, hij⟩ := ht
  obtain ⟨L, ε, s, -, hε, hs, hblock⟩ := h.exists_blocks hβ (l := fun _ => 1)
    (fun _ => one_pos) (fun _ => by
      rw [pow_one, abs_of_pos]; have : 0 < β := by linarith
      positivity) hnR
  let y : ℕ → ℝ := fun k => ‖ft μ (s * β ^ k)‖
  let x : ℕ → ℝ := fun k => ‖mask p t (s * β ^ (k + 1))‖
  have hx1 : ∀ k, x k ≤ 1 := fun k => norm_mask_le h.weights _
  have hy0 : ∀ k, 0 ≤ y k := fun k => norm_nonneg _
  have hstep : ∀ k, y (k + 1) = x k * y k := by
    intro k
    simp only [y, x]
    rw [pow_succ, ← mul_assoc, ft_step h hβ, norm_mul]
  have hanti : Antitone y := antitone_nat_of_succ_le fun k => by
    rw [hstep]; exact mul_le_of_le_one_left (hy0 k) (hx1 k)
  have hyε : ∀ k, ε ≤ y k := fun k => by
    obtain ⟨u, -, hu⟩ := hblock k
    exact hu.trans (hanti (Nat.le_add_right k u))
  have hsum : Summable fun k => 1 - x k := by
    refine summable_of_sum_range_le (c := ε⁻¹ * y 0) (fun k => sub_nonneg.2 (hx1 k)) fun n => ?_
    have h2 : ∑ k ∈ range n, ε * (1 - x k) ≤ y 0 - y n := by
      rw [← sum_range_sub' y n]
      refine sum_le_sum fun k _ => ?_
      rw [hstep]
      have := mul_le_mul_of_nonneg_right (hyε k) (sub_nonneg.2 (hx1 k))
      linarith
    rw [← mul_sum] at h2
    rw [inv_mul_eq_div, le_div_iff₀ hε]
    linarith [hy0 n]
  set lam := (t i - t j) * s * β with hlam
  have hlam0 : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hij) hs.ne') (by linarith)
  refine hnp (isPisot_of_summable hβ hlam0 (a := fun k => round (lam * β ^ k)) ?_)
  set c := (min (p i) (p j))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (lt_min (h.weights.pos i) (h.weights.pos j))
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (hsum.mul_left (c * 2))
  have h2 := mask_defect (t := t) h.weights (fun h0 => hij (congrArg t h0)) (s * β ^ (k + 1))
  have h3 : (t i - t j) * (s * β ^ (k + 1)) = lam * β ^ k := by rw [hlam, pow_succ]; ring
  rw [h3] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  change 1 - x k ^ 2 ≤ 2 * (1 - x k)
  nlinarith [sq_nonneg (1 - x k)]

end

/-- Arbitrarily large powers of a number that is not Pisot are not Pisot. -/
theorem exists_pow_not_isPisot {b : ℝ} (hb : 1 < b) (h : ¬ IsPisot b) (N : ℕ) :
    ∃ q, N ≤ q ∧ ¬ IsPisot (b ^ q) := by
  by_contra! hn
  have hb0 : 0 < b := by linarith
  have h1 := hn (N + 1) (by omega)
  have h2 := hn (N + 2) (by omega)
  have hint : IsIntegral ℤ b := IsIntegral.of_pow (Nat.succ_pos N) h1.1
  refine h ⟨hint, hb, fun z hz hzb => ?_⟩
  by_contra hz1
  rw [not_lt] at hz1
  have key : ∀ k : ℕ, IsPisot (b ^ k) → z ^ k = (b : ℂ) ^ k := by
    intro k hk
    by_contra hne
    have h3 : Polynomial.aeval (z ^ k) (minpoly ℚ (b ^ k)) = 0 := by
      have h4 : minpoly ℚ b ∣ (minpoly ℚ (b ^ k)).comp (Polynomial.X ^ k) := by
        refine minpoly.dvd ℚ b ?_
        rw [Polynomial.aeval_comp]; simp
      obtain ⟨q, hq⟩ := h4
      have h5 := congrArg (Polynomial.aeval z) hq
      rw [map_mul, hz, zero_mul, Polynomial.aeval_comp] at h5
      simpa using h5
    have h4 := hk.2.2 _ h3 (by push_cast; exact hne)
    rw [norm_pow] at h4
    exact absurd h4 (not_lt.2 (one_le_pow₀ hz1))
  have h3 := key _ h1
  have h4 := key _ h2
  refine hzb ?_
  rw [pow_succ z (N + 1), h3, pow_succ (b : ℂ) (N + 1)] at h4
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hb0.ne')) h4

end PisotRajchmanNormality
