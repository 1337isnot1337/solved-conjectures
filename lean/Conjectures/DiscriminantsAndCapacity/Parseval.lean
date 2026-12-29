import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.DiscriminantsAndCapacity.Faber

/-!
# The mean of `ζ G'(ζ) conj (G ζ)` on a circle

For `G ζ = ζ ^ k + ∑_l β_l ζ ^ (-(l+1))` in `|ζ| > 1` the integral of `ζ G'(ζ) conj (G ζ)` over the
circle of radius `r > 1` is `2π (k r ^ (2k) - ∑_l (l+1) |β_l| ^ 2 r ^ (-2(l+1)))`.
`circle_bound` states what is needed later: the real part is at most this value with a partial sum.
-/

open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace DiscriminantsAndCapacity

noncomputable section

private lemma integral_exp_int (n : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (n * θ * Complex.I) =
      if n = 0 then 2 * Real.pi else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
    simp
  · have hc : (n * Complex.I : ℂ) ≠ 0 := by simp [h]
    have h1 : ∀ θ : ℝ, (n * θ * Complex.I : ℂ) = n * Complex.I * θ := fun θ => by ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (n * Complex.I * Real.pi) =
        Complex.exp (n * Complex.I * (-Real.pi : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    rw [h2, sub_self, zero_div, Complex.ofReal_zero]

/-- **Parseval's formula** in the form that is needed for the area: the series of `ζ G'(ζ)` and of
`G` have absolutely convergent terms `n_i a_i ζ ^ n_i` and `a_i ζ ^ n_i` with different exponents. -/
lemma hasSum_circle {n : ℕ → ℤ} (hn : Function.Injective n) (a : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (h1 : Summable fun i => ‖a i‖ * r ^ n i) (h2 : Summable fun i => ‖n i * a i‖ * r ^ n i)
    {G G₁ : ℂ → ℂ}
    (hG : ∀ θ : ℝ, HasSum (fun i => a i * (r * Complex.exp (θ * Complex.I)) ^ n i)
      (G (r * Complex.exp (θ * Complex.I))))
    (hG₁ : ∀ θ : ℝ, HasSum (fun i => n i * a i * (r * Complex.exp (θ * Complex.I)) ^ n i)
      (G₁ (r * Complex.exp (θ * Complex.I)))) :
    HasSum (fun i => ((2 * Real.pi * (n i * (‖a i‖ ^ 2 * r ^ (2 * n i))) : ℝ) : ℂ))
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, G₁ (r * Complex.exp (θ * Complex.I)) *
        conj (G (r * Complex.exp (θ * Complex.I)))) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnorm : ∀ (θ : ℝ) (i : ℕ), ‖(r * Complex.exp (θ * Complex.I)) ^ n i‖ = r ^ n i := by
    intro θ i
    rw [norm_zpow, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  set T : ℕ × ℕ → ℝ → ℂ := fun ij θ =>
    (n ij.1 * a ij.1 * (r * Complex.exp (θ * Complex.I)) ^ n ij.1) *
      conj (a ij.2 * (r * Complex.exp (θ * Complex.I)) ^ n ij.2) with hT
  have hTn : ∀ ij θ, ‖T ij θ‖ = (‖n ij.1 * a ij.1‖ * r ^ n ij.1) * (‖a ij.2‖ * r ^ n ij.2) := by
    intro ij θ
    rw [hT]
    simp only
    rw [norm_mul, RCLike.norm_conj, norm_mul _ (_ ^ n ij.1), norm_mul (a ij.2), hnorm, hnorm]
  have hTe : ∀ ij θ, T ij θ = (n ij.1 * a ij.1 * r ^ n ij.1 * (conj (a ij.2) * r ^ n ij.2)) *
      Complex.exp ((n ij.1 - n ij.2 : ℤ) * θ * Complex.I) := by
    intro ij θ
    rw [hT]
    simp only
    rw [map_mul, map_zpow₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_zpow, mul_zpow,
      ← Complex.exp_int_mul, ← Complex.exp_int_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have : Complex.exp ((n ij.1 - n ij.2 : ℤ) * θ * Complex.I) =
        Complex.exp (n ij.1 * (θ * Complex.I)) * Complex.exp (n ij.2 * (θ * -Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    ring
  have hsum : Summable fun ij : ℕ × ℕ =>
      (‖n ij.1 * a ij.1‖ * r ^ n ij.1) * (‖a ij.2‖ * r ^ n ij.2) :=
    h2.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  have hint : ∀ ij, Integrable (T ij) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    intro ij
    have : Continuous (T ij) := by
      rw [show T ij = _ from funext (hTe ij)]
      fun_prop
    exact (this.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set Set.Ioo_subset_Icc_self
  have hmain := hasSum_integral_of_summable_integral_norm hint (by
    simp_rw [hTn, integral_const]
    exact hsum.const_smul _)
  have htsum : ∀ θ : ℝ, ∑' ij, T ij θ = G₁ (r * Complex.exp (θ * Complex.I)) *
      conj (G (r * Complex.exp (θ * Complex.I))) := by
    intro θ
    have hB : HasSum (fun i => conj (a i * (r * Complex.exp (θ * Complex.I)) ^ n i))
        (conj (G (r * Complex.exp (θ * Complex.I)))) := Complex.hasSum_conj'.2 (hG θ)
    have hs : Summable fun ij => T ij θ := Summable.of_norm (hsum.congr fun ij => (hTn ij θ).symm)
    exact ((hG₁ θ).mul hB hs).tsum_eq
  simp_rw [htsum] at hmain
  have hval : ∀ ij, ∫ θ in Set.Ioo (-Real.pi) Real.pi, T ij θ =
      if ij.1 = ij.2 then ((2 * Real.pi * (n ij.1 * (‖a ij.1‖ ^ 2 * r ^ (2 * n ij.1))) : ℝ) : ℂ)
      else 0 := by
    intro ij
    simp_rw [hTe]
    rw [integral_const_mul, integral_exp_int]
    by_cases h : ij.1 = ij.2
    · rw [ite_eq_left (by rw [h, sub_self]), ite_eq_left h, ← h]
      have h3 := Complex.mul_conj' (a ij.1)
      have h4 : (r : ℂ) ^ (2 * n ij.1) = r ^ n ij.1 * r ^ n ij.1 := by
        rw [two_mul, zpow_add₀ hrC]
      push_cast
      rw [h4, ← h3]
      ring
    · rw [ite_eq_right (fun h' => h (hn (sub_eq_zero.1 h'))), ite_eq_right h,
        Complex.ofReal_zero, mul_zero]
  simp_rw [hval] at hmain
  have hinj : Function.Injective fun i : ℕ => (i, i) := fun i j h => (Prod.ext_iff.1 h).1
  rw [← hinj.hasSum_iff] at hmain
  · simpa [Function.comp_def] using hmain
  · rintro ⟨i, j⟩ hij
    refine ite_eq_right fun h => hij ⟨i, ?_⟩
    simp only at h
    rw [h]

/-- The exponents `k, -1, -2, …`. -/
private def expo (k : ℕ) (i : ℕ) : ℤ := if i = 0 then k else -i

private lemma expo_injective (k : ℕ) : Function.Injective (expo k) := by
  intro i j h
  unfold expo at h
  split_ifs at h <;> omega

/-- Let `G ζ = ζ ^ k + E (ζ⁻¹)` in `|ζ| > 1`, where `E` is analytic in the unit disc with
`E 0 = 0`. The coefficients `β` of `E` satisfy the expansion, and the real
part of the integral of `ζ G'(ζ) conj (G ζ)` over a circle is bounded above by the expression with
any partial sum. -/
theorem circle_bound {G E : ℂ → ℂ} {k : ℕ} (hE : DifferentiableOn ℂ E (Metric.ball 0 1))
    (hE0 : E 0 = 0) (hG : ∀ ζ ∈ exterior, G ζ = ζ ^ k + E ζ⁻¹) :
    ∃ β : ℕ → ℂ, (∀ ζ ∈ exterior, HasSum (fun l => β l * ζ⁻¹ ^ (l + 1)) (G ζ - ζ ^ k)) ∧
      ∀ (L : ℕ) (r : ℝ), 1 < r →
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, (r * Complex.exp (θ * Complex.I)) *
          deriv G (r * Complex.exp (θ * Complex.I)) *
          conj (G (r * Complex.exp (θ * Complex.I)))).re ≤
        2 * Real.pi * (k * r ^ (2 * k) - ∑ l ∈ range L, (l + 1) * (‖β l‖ ^ 2 * r⁻¹ ^ (2 * (l + 1)))) := by
  set e : ℕ → ℂ := fun j => (j.factorial : ℂ)⁻¹ * iteratedDeriv j E 0 with he
  have hEs : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j => e j * u ^ j) (E u) := by
    intro u hu
    refine (Complex.hasSum_taylorSeries_on_ball hE hu).congr_fun fun j => ?_
    simp only [he, smul_eq_mul, sub_zero]; ring
  have he0 : e 0 = 0 := by simp [he, hE0]
  have hE's : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j => (j * e j) * u ^ j) (u * deriv E u) := by
    intro u hu
    have h1 := (Complex.hasSum_taylorSeries_on_ball (hE.deriv Metric.isOpen_ball) hu).mul_left u
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine h1.congr_fun fun j => ?_
    simp only [he, smul_eq_mul, sub_zero, ← iteratedDeriv_succ', Nat.factorial_succ]
    have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h3 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    push_cast
    field_simp
    ring
  refine ⟨fun l => e (l + 1), fun ζ hζ => ?_, fun L r hr => ?_⟩
  · have h := hEs _ (inv_mem_ball hζ)
    rw [← hasSum_nat_add_iff' 1] at h
    simp only [Finset.sum_range_one, he0, zero_mul, sub_zero] at h
    rwa [hG ζ hζ, add_sub_cancel_left]
  · have hr0 : 0 < r := one_pos.trans hr
    set a : ℕ → ℂ := fun i => if i = 0 then 1 else e i with ha
    -- a series in `ζ⁻¹` gives a series with the exponents `expo k`
    have hshift : ∀ (ζ : ℂ), ζ ∈ exterior → ∀ (b : ℕ → ℂ) (S t : ℂ), b 0 = 0 →
        HasSum (fun j => b j * ζ⁻¹ ^ j) S →
        HasSum (fun i => (if i = 0 then t else b i) * ζ ^ expo k i) (t * ζ ^ k + S) := by
      intro ζ hζ b S t hb h
      rw [← hasSum_nat_add_iff' 1] at h ⊢
      simp only [Finset.sum_range_one, hb, zero_mul, sub_zero] at h
      simp only [Finset.sum_range_one, ite_true, expo, zpow_natCast, add_sub_cancel_left]
      refine h.congr_fun fun j => ?_
      rw [ite_eq_right (Nat.succ_ne_zero j), ite_eq_right (Nat.succ_ne_zero j), zpow_neg,
        zpow_natCast, inv_pow]
    have hmem : ∀ θ : ℝ, (r * Complex.exp (θ * Complex.I) : ℂ) ∈ exterior := by
      intro θ
      change 1 < ‖_‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact hr
    have hGs : ∀ ζ ∈ exterior, HasSum (fun i => a i * ζ ^ expo k i) (G ζ) := by
      intro ζ hζ
      have := hshift ζ hζ e _ 1 he0 (hEs _ (inv_mem_ball hζ))
      rwa [one_mul, ← hG ζ hζ] at this
    have hG's : ∀ ζ ∈ exterior,
        HasSum (fun i => expo k i * a i * ζ ^ expo k i) (ζ * deriv G ζ) := by
      intro ζ hζ
      have hζ0 := ne_zero_of_mem_exterior hζ
      have h1 := (hE's _ (inv_mem_ball hζ)).neg
      have h2 := hshift ζ hζ (fun j => -(j * e j)) _ k (by simp)
        (h1.congr_fun fun j => by ring)
      have hder : HasDerivAt G (k * ζ ^ (k - 1) + deriv E ζ⁻¹ * (-(ζ ^ 2)⁻¹)) ζ := by
        have h3 : HasDerivAt E (deriv E ζ⁻¹) ζ⁻¹ :=
          (hE.differentiableAt (Metric.isOpen_ball.mem_nhds (inv_mem_ball hζ))).hasDerivAt
        have h4 := (hasDerivAt_pow k ζ).add (h3.comp ζ (hasDerivAt_inv hζ0))
        exact h4.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_exterior.mem_nhds hζ) fun w hw => hG w hw)
      have h5 : ζ * deriv G ζ = k * ζ ^ k + -(ζ⁻¹ * deriv E ζ⁻¹) := by
        rw [hder.deriv, mul_add]
        congr 1
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]
        · field_simp
      rw [h5]
      refine h2.congr_fun fun i => ?_
      simp only [ha, expo]
      split_ifs <;> simp
    have hrext : (r : ℂ) ∈ exterior := by simpa using hmem 0
    have hsumm : ∀ (b : ℕ → ℂ) (S : ℂ), HasSum (fun i => b i * (r : ℂ) ^ expo k i) S →
        Summable fun i => ‖b i‖ * r ^ expo k i := by
      intro b S h
      refine h.summable.norm.congr fun i => ?_
      rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hP := hasSum_circle (expo_injective k) a hr0 (hsumm _ _ (hGs _ hrext))
      (hsumm _ _ (hG's _ hrext)) (G := G) (G₁ := fun ζ => ζ * deriv G ζ)
      (fun θ => hGs _ (hmem θ)) (fun θ => hG's _ (hmem θ))
    have hR := Complex.hasSum_re hP
    simp only [Complex.ofReal_re] at hR
    rw [← hasSum_nat_add_iff' 1] at hR
    simp only [Finset.sum_range_one] at hR
    have hneg := sum_le_hasSum (range L) (fun i _ => ?_) hR.neg
    · have h6 : ∀ l ∈ range L, -(2 * Real.pi * ((expo k (l + 1) : ℤ) * (‖a (l + 1)‖ ^ 2 *
          r ^ (2 * expo k (l + 1))))) =
          2 * Real.pi * ((l + 1) * (‖e (l + 1)‖ ^ 2 * r⁻¹ ^ (2 * (l + 1)))) := by
        intro l _
        have h7 : expo k (l + 1) = -((l + 1 : ℕ) : ℤ) := by simp [expo]
        have h8 : r ^ (2 * expo k (l + 1)) = r⁻¹ ^ (2 * (l + 1)) := by
          rw [h7, mul_neg, zpow_neg, inv_pow, ← zpow_natCast]
          push_cast; rfl
        rw [h8, h7]
        simp only [ha, Nat.succ_ne_zero, ite_false]
        push_cast
        ring
      rw [Finset.sum_congr rfl h6, ← Finset.mul_sum] at hneg
      have h9 : (expo k 0 : ℝ) * (‖a 0‖ ^ 2 * r ^ (2 * expo k 0)) = k * r ^ (2 * k) := by
        simp only [expo, ha, ite_true, norm_one, one_pow, one_mul]
        rw [← zpow_natCast]
        push_cast; rfl
      rw [h9] at hneg
      linarith
    · have h7 : (expo k (i + 1) : ℝ) = -((i + 1 : ℕ) : ℝ) := by simp [expo]
      rw [h7]
      have := Real.pi_pos
      have h8 : 0 ≤ 2 * Real.pi * (((i + 1 : ℕ) : ℝ) * (‖a (i + 1)‖ ^ 2 *
          r ^ (2 * expo k (i + 1)))) := by positivity
      linarith

end

end DiscriminantsAndCapacity
