import Conjectures.ErdosStretchedExponentialFrequencies.Moments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One block of the characteristic function

Adding a block of higher frequencies to a trigonometric sum multiplies the integral of
`h * exp (i * λ * S)` by `1 - λ² v / 2` up to explicit errors, where `v` is the variance of the
block.
-/

open Finset Filter Topology MeasureTheory

namespace ErdosStretchedExponentialFrequencies

lemma exp_taylor_two (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤
      4 * |y| ^ 3 := by
  rcases le_total |y| 1 with h | h
  · have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((y : ℂ) * Complex.I) 3
    have h2 : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
    rw [h2] at h1
    have h3 : ∑ m ∈ range 3, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
        1 + (y : ℂ) * Complex.I - (y : ℂ) ^ 2 / 2 := by
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
      push_cast
      have := Complex.I_sq
      linear_combination (y : ℂ) ^ 2 / 2 * this
    rw [h3] at h1
    have h4 : Real.exp |y| ≤ 4 := by
      have := Real.exp_le_exp.2 h
      have := Real.exp_one_lt_d9
      linarith
    calc _ = ‖Complex.exp ((y : ℂ) * Complex.I) -
          (1 + (y : ℂ) * Complex.I - (y : ℂ) ^ 2 / 2)‖ := by congr 1; ring
      _ ≤ _ := h1
      _ ≤ |y| ^ 3 * 4 := by gcongr
      _ = _ := by ring
  · have e1 : ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I y
    have e2 : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
    have e3 : ‖(y : ℂ) ^ 2 / 2‖ = |y| ^ 2 / 2 := by simp
    have h1 : ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2‖ ≤
        1 + 1 + |y| + |y| ^ 2 / 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans ?_) e2.le)) e3.le)
      rw [e1, norm_one]
    have h2 : |y| ≤ |y| ^ 3 := le_self_pow₀ h (by norm_num)
    have h3 : |y| ^ 2 ≤ |y| ^ 3 := pow_le_pow_right₀ h (by norm_num)
    linarith

/-- An oscillatory integral against a function with bounded derivative. -/
lemma oscillation {w w' : ℝ → ℂ} (hw : ∀ x, HasDerivAt w (w' x) x) (hc : Continuous w')
    {B₀ B₁ : ℝ} (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖w x‖ ≤ B₀)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖w' x‖ ≤ B₁) {M : ℝ} (hM : M ≠ 0) (c : ℝ) :
    ‖∫ x in (0 : ℝ)..1, w x * (Real.cos (2 * Real.pi * M * x + c) : ℂ)‖ ≤
      (2 * B₀ + B₁) / |M| := by
  let v : ℝ → ℂ := fun x => ((Real.sin (2 * Real.pi * M * x + c) / (2 * Real.pi * M) : ℝ) : ℂ)
  have hπ : 2 * Real.pi * M ≠ 0 := by positivity
  have hv : ∀ x, HasDerivAt v (Real.cos (2 * Real.pi * M * x + c) : ℂ) x := by
    intro x
    have e1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * M * x + c) (2 * Real.pi * M) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi * M)).add_const c
    have e2 := (e1.sin.div_const (2 * Real.pi * M)).ofReal_comp
    convert e2 using 1
    rw [mul_div_cancel_right₀ _ hπ]
  have hvb : ∀ x, ‖v x‖ ≤ 1 / |M| := by
    intro x
    simp only [v]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hπ1 : |M| ≤ |2 * Real.pi * M| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_le_pi, abs_nonneg M]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (abs_pos.2 hM) hπ1
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := w) (v := v) (u' := w') (v' := fun x => (Real.cos (2 * Real.pi * M * x + c) : ℂ))
    (fun x _ => hw x) (fun x _ => hv x) (hc.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hparts]
  have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans (h0 0 (by simp))
  have hB1 : 0 ≤ B₁ := (norm_nonneg _).trans (h1 0 (by simp))
  have hMi : 0 ≤ 1 / |M| := by positivity
  have b1 : ‖w 1 * v 1‖ ≤ B₀ * (1 / |M|) := by
    rw [norm_mul]; exact mul_le_mul (h0 1 (by simp)) (hvb 1) (norm_nonneg _) hB0
  have b2 : ‖w 0 * v 0‖ ≤ B₀ * (1 / |M|) := by
    rw [norm_mul]; exact mul_le_mul (h0 0 (by simp)) (hvb 0) (norm_nonneg _) hB0
  have b3 : ‖∫ x in (0 : ℝ)..1, w' x * v x‖ ≤ B₁ * (1 / |M|) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x => w' x * v x) (C := B₁ * (1 / |M|)) (fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        rw [norm_mul]
        exact mul_le_mul (h1 x (Set.Ioc_subset_Icc_self hx)) (hvb x) (norm_nonneg _) hB1)
    simpa using this
  calc _ ≤ B₀ * (1 / |M|) + B₀ * (1 / |M|) + B₁ * (1 / |M|) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)
    _ = _ := by ring

/-- The square of a trigonometric sum, split into its mean and oscillating terms. -/
lemma trig_sq (m : ℕ → ℤ) (θ : ℕ → ℝ) (I : Finset ℕ) (x : ℝ) :
    2 * trig m θ I x ^ 2 - I.card =
      ∑ p ∈ I ×ˢ I, Real.cos (2 * Real.pi * ((m p.1 + m p.2 : ℤ) : ℝ) * x + (θ p.1 + θ p.2)) +
      ∑ p ∈ I.offDiag,
        Real.cos (2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x + (θ p.1 - θ p.2)) := by
  classical
  have h1 : ∑ p ∈ I ×ˢ I,
      Real.cos (2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x + (θ p.1 - θ p.2)) =
      I.card + ∑ p ∈ I.offDiag,
        Real.cos (2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x + (θ p.1 - θ p.2)) := by
    rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag I), sum_diag]
    simp
  have h2 : 2 * trig m θ I x ^ 2 = ∑ p ∈ I ×ˢ I,
      (Real.cos (2 * Real.pi * ((m p.1 + m p.2 : ℤ) : ℝ) * x + (θ p.1 + θ p.2)) +
      Real.cos (2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x + (θ p.1 - θ p.2))) := by
    rw [trig, sq, sum_mul_sum, ← sum_product', mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have e1 : 2 * Real.pi * ((m p.1 + m p.2 : ℤ) : ℝ) * x + (θ p.1 + θ p.2) =
        (2 * Real.pi * m p.1 * x + θ p.1) + (2 * Real.pi * m p.2 * x + θ p.2) := by
      push_cast; ring
    have e2 : 2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x + (θ p.1 - θ p.2) =
        (2 * Real.pi * m p.1 * x + θ p.1) - (2 * Real.pi * m p.2 * x + θ p.2) := by
      push_cast; ring
    rw [e1, e2]
    generalize 2 * Real.pi * m p.1 * x + θ p.1 = u
    generalize 2 * Real.pi * m p.2 * x + θ p.2 = v
    rw [Real.cos_add, Real.cos_sub]
    ring
  rw [h2, sum_add_distrib, h1]
  ring

/-- The weighted exponential of a trigonometric sum. -/
noncomputable def wexp (h : ℝ → ℝ) (t : ℝ) (m : ℕ → ℤ) (θ : ℕ → ℝ) (I : Finset ℕ) (x : ℝ) : ℂ :=
  (h x : ℂ) * Complex.exp (((t * trig m θ I x : ℝ) : ℂ) * Complex.I)

lemma wexp_continuous {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ) (m : ℕ → ℤ) (θ : ℕ → ℝ)
    (I : Finset ℕ) : Continuous (wexp h t m θ I) := by
  have := trig_continuous m θ I
  unfold wexp; fun_prop

lemma norm_wexp (h : ℝ → ℝ) (t : ℝ) (m : ℕ → ℤ) (θ : ℕ → ℝ) (I : Finset ℕ) (x : ℝ) :
    ‖wexp h t m θ I x‖ = |h x| := by
  rw [wexp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The derivative of the weighted exponential, with a bound in terms of the largest frequency. -/
lemma wexp_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {H : ℝ} (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ H)
    (hH1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv h x| ≤ H) (t : ℝ) (m : ℕ → ℤ) (θ : ℕ → ℝ)
    (I : Finset ℕ) {μ : ℝ} (hμ : ∀ i ∈ I, |(m i : ℝ)| ≤ μ) :
    ∃ w' : ℝ → ℂ, Continuous w' ∧ (∀ x, HasDerivAt (wexp h t m θ I) (w' x) x) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖w' x‖ ≤ H + H * (|t| * (I.card * (2 * Real.pi * μ))) := by
  let S' : ℝ → ℝ := fun x => ∑ k ∈ I, -Real.sin (2 * Real.pi * m k * x + θ k) *
    (2 * Real.pi * m k)
  have hS : ∀ x, HasDerivAt (trig m θ I) (S' x) x := by
    intro x
    have : ∀ k ∈ I, HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * m k * x + θ k))
        (-Real.sin (2 * Real.pi * m k * x + θ k) * (2 * Real.pi * m k)) x := by
      intro k _
      have e1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * m k * x + θ k) (2 * Real.pi * m k) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi * m k)).add_const (θ k)
      exact e1.cos
    exact HasDerivAt.fun_sum this
  have hSb : ∀ x, |S' x| ≤ I.card * (2 * Real.pi * μ) := by
    intro x
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun k hk => ?_
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    calc _ ≤ 1 * (2 * Real.pi * |(m k : ℝ)|) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ ≤ _ := by rw [one_mul]; gcongr; exact hμ k hk
  let e : ℝ → ℂ := fun x => Complex.exp (((t * trig m θ I x : ℝ) : ℂ) * Complex.I)
  have he : ∀ x, HasDerivAt e (e x * (((t * S' x : ℝ) : ℂ) * Complex.I)) x := fun x =>
    ((((hS x).const_mul t).ofReal_comp).mul_const Complex.I).cexp
  have hd : ∀ x, HasDerivAt h (deriv h x) x := fun x =>
    (hh.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdc : Continuous (deriv h) := hh.continuous_deriv (by simp)
  have hec : Continuous e := by
    have := trig_continuous m θ I
    simp only [e]; fun_prop
  have hSc : Continuous S' := by simp only [S']; fun_prop
  have hhc := hh.continuous
  refine ⟨fun x => ((deriv h x : ℝ) : ℂ) * e x + (h x : ℂ) *
    (e x * (((t * S' x : ℝ) : ℂ) * Complex.I)), by fun_prop,
    fun x => (hd x).ofReal_comp.mul (he x), fun x hx => ?_⟩
  have hen : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH x hx)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, hen, mul_one, Complex.norm_real]
    exact hH1 x hx
  · rw [norm_mul, norm_mul, norm_mul, hen, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      one_mul, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hH x hx) (mul_le_mul_of_nonneg_left (hSb x) (abs_nonneg t))
      (by positivity) hH0

lemma trig_union (m : ℕ → ℤ) (θ : ℕ → ℝ) {I J : Finset ℕ} (hIJ : Disjoint I J) (x : ℝ) :
    trig m θ (I ∪ J) x = trig m θ I x + trig m θ J x := sum_union hIJ

/-- **One block.** The effect of adding to the past indices `P` a gap `G` and a block `R`, where the
frequencies in `R` and their differences are at least `Q` times the bound `μ` for the past
frequencies. -/
lemma block_step {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {H : ℝ}
    (hH : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ H) (hH1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv h x| ≤ H)
    (t : ℝ) (m : ℕ → ℤ) (θ : ℕ → ℝ) {P G R : Finset ℕ} (hPG : Disjoint P G)
    (hPR : Disjoint (P ∪ G) R) {μ Q n : ℝ} (hμ1 : 1 ≤ μ) (hQ : 0 < Q)
    (hμ : ∀ i ∈ P, |(m i : ℝ)| ≤ μ) (hPn : (P.card : ℝ) ≤ n) (hRn : (R.card : ℝ) ≤ n)
    (hR1 : ∀ k ∈ R, Q * μ ≤ m k)
    (hR2 : ∀ k ∈ R, ∀ l ∈ R, k ≠ l → Q * μ ≤ |((m k - m l : ℤ) : ℝ)|) :
    ‖(∫ x in (0 : ℝ)..1, wexp h t m θ (P ∪ G ∪ R) x) -
        (1 - t ^ 2 * R.card / 4 : ℝ) * ∫ x in (0 : ℝ)..1, wexp h t m θ P x‖ ≤
      H * |t| * (∫ x in (0 : ℝ)..1, |trig m θ G x|) +
      4 * H * |t| ^ 3 * (∫ x in (0 : ℝ)..1, |trig m θ R x| ^ 3) +
      (|t| * n + t ^ 2 * n ^ 2) * ((3 * H + H * (|t| * (n * (2 * Real.pi)))) / Q) := by
  classical
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 (by simp))
  have hhc := hh.continuous
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hPn
  set w := wexp h t m θ P with hw
  have hwc : Continuous w := wexp_continuous hhc t m θ P
  have cG := trig_continuous m θ G
  have cR := trig_continuous m θ R
  obtain ⟨w', hw'c, hw'd, hw'b⟩ := wexp_deriv hh hH hH1 t m θ P hμ
  set K := (3 * H + H * (|t| * (n * (2 * Real.pi)))) / Q with hK
  -- each oscillating term is small
  have hosc : ∀ (M : ℤ) (c : ℝ), Q * μ ≤ |(M : ℝ)| →
      ‖∫ x in (0 : ℝ)..1, w x * (Real.cos (2 * Real.pi * M * x + c) : ℂ)‖ ≤ K := by
    intro M c hM
    have hQμ : 0 < Q * μ := by positivity
    have hM0 : (M : ℝ) ≠ 0 := abs_pos.1 (hQμ.trans_le hM)
    refine (oscillation hw'd hw'c (fun x hx => (norm_wexp h t m θ P x).trans_le (hH x hx)) hw'b
      hM0 c).trans ?_
    have e1 : 2 * H + (H + H * (|t| * (P.card * (2 * Real.pi * μ)))) ≤
        (3 * H + H * (|t| * (n * (2 * Real.pi)))) * μ := by
      have e2 : H * (|t| * (P.card * (2 * Real.pi * μ))) ≤
          H * (|t| * (n * (2 * Real.pi * μ))) := by gcongr
      have e3 : 3 * H ≤ 3 * H * μ := le_mul_of_one_le_right (by positivity) hμ1
      calc _ ≤ 3 * H * μ + H * (|t| * (n * (2 * Real.pi * μ))) := by linarith
        _ = _ := by ring
    rw [hK, div_le_div_iff₀ (hQμ.trans_le hM) hQ]
    calc _ ≤ (3 * H + H * (|t| * (n * (2 * Real.pi)))) * μ * Q := by gcongr
      _ = (3 * H + H * (|t| * (n * (2 * Real.pi)))) * (Q * μ) := by ring
      _ ≤ _ := by gcongr
  have hK0 : 0 ≤ K := by positivity
  have hRc0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  -- the linear term
  have hlin : ‖∫ x in (0 : ℝ)..1, w x * (trig m θ R x : ℂ)‖ ≤ n * K := by
    have e1 : ∀ x, w x * (trig m θ R x : ℂ) =
        ∑ k ∈ R, w x * (Real.cos (2 * Real.pi * m k * x + θ k) : ℂ) := by
      intro x; rw [trig, Complex.ofReal_sum, mul_sum]
    simp_rw [e1]
    rw [intervalIntegral.integral_finsetSum
      fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine (norm_sum_le_of_le _ fun k hk => hosc (m k) (θ k)
      ((hR1 k hk).trans (le_abs_self _))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr
  -- the quadratic term
  have hquad : ‖∫ x in (0 : ℝ)..1, w x * ((2 * trig m θ R x ^ 2 - R.card : ℝ) : ℂ)‖ ≤
      2 * n ^ 2 * K := by
    have e1 : ∀ x, w x * ((2 * trig m θ R x ^ 2 - R.card : ℝ) : ℂ) =
        ∑ p ∈ R ×ˢ R, w x * (Real.cos (2 * Real.pi * ((m p.1 + m p.2 : ℤ) : ℝ) * x +
          (θ p.1 + θ p.2)) : ℂ) +
        ∑ p ∈ R.offDiag, w x * (Real.cos (2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x +
          (θ p.1 - θ p.2)) : ℂ) := by
      intro x
      rw [trig_sq, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, mul_add, mul_sum,
        mul_sum]
    simp_rw [e1]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_finsetSum
        fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _,
      intervalIntegral.integral_finsetSum
        fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    have c1 : ((R ×ˢ R).card : ℝ) ≤ n ^ 2 := by
      rw [card_product, Nat.cast_mul, sq]; gcongr
    have c2 : (R.offDiag.card : ℝ) ≤ n ^ 2 := by
      refine le_trans ?_ c1
      exact_mod_cast card_le_card (fun p hp => by
        obtain ⟨h1, h2, -⟩ := mem_offDiag.1 hp
        exact mem_product.2 ⟨h1, h2⟩)
    have b1 := norm_sum_le_of_le (R ×ˢ R) (f := fun p => ∫ x in (0 : ℝ)..1, w x *
      (Real.cos (2 * Real.pi * ((m p.1 + m p.2 : ℤ) : ℝ) * x + (θ p.1 + θ p.2)) : ℂ))
      (n := fun _ => K) (fun p hp => by
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        refine hosc (m p.1 + m p.2) (θ p.1 + θ p.2) ?_
        have g1 := hR1 _ hp1
        have g2 := hR1 _ hp2
        have g3 : 0 < Q * μ := by positivity
        push_cast
        exact (by linarith : Q * μ ≤ (m p.1 : ℝ) + m p.2).trans (le_abs_self _))
    have b2 := norm_sum_le_of_le R.offDiag (f := fun p => ∫ x in (0 : ℝ)..1, w x *
      (Real.cos (2 * Real.pi * ((m p.1 - m p.2 : ℤ) : ℝ) * x + (θ p.1 - θ p.2)) : ℂ))
      (n := fun _ => K) (fun p hp => by
        obtain ⟨hp1, hp2, hp3⟩ := mem_offDiag.1 hp
        exact hosc (m p.1 - m p.2) (θ p.1 - θ p.2) (hR2 _ hp1 _ hp2 hp3))
    rw [sum_const, nsmul_eq_mul] at b1 b2
    have d1 := mul_le_mul_of_nonneg_right c1 hK0
    have d2 := mul_le_mul_of_nonneg_right c2 hK0
    refine (norm_add_le _ _).trans ?_
    linarith
  -- pointwise decomposition
  let y : ℝ → ℝ := fun x => t * trig m θ R x
  let T1 : ℝ → ℂ := fun x => w x * Complex.exp ((y x : ℂ) * Complex.I) *
    (Complex.exp (Complex.I * ((t * trig m θ G x : ℝ) : ℂ)) - 1)
  let T2 : ℝ → ℂ := fun x => w x * (Complex.exp ((y x : ℂ) * Complex.I) - 1 -
    (y x : ℂ) * Complex.I + (y x : ℂ) ^ 2 / 2)
  let T3 : ℝ → ℂ := fun x => (t * Complex.I : ℂ) * (w x * (trig m θ R x : ℂ))
  let T4 : ℝ → ℂ := fun x => (-(t ^ 2 / 4) : ℂ) *
    (w x * ((2 * trig m θ R x ^ 2 - R.card : ℝ) : ℂ))
  have hdecomp : ∀ x, wexp h t m θ (P ∪ G ∪ R) x - (1 - t ^ 2 * R.card / 4 : ℝ) * w x =
      T1 x + T2 x + (T3 x + T4 x) := by
    intro x
    have e1 : wexp h t m θ (P ∪ G ∪ R) x = w x * Complex.exp ((y x : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((t * trig m θ G x : ℝ) : ℂ)) := by
      simp only [wexp, hw, y]
      rw [trig_union m θ hPR, trig_union m θ hPG, mul_assoc, mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e1]
    simp only [T1, T2, T3, T4, y]
    push_cast
    ring
  have c1 : Continuous T1 := by simp only [T1, y]; fun_prop
  have c2 : Continuous T2 := by simp only [T2, y]; fun_prop
  have c3 : Continuous T3 := by simp only [T3]; fun_prop
  have c4 : Continuous T4 := by simp only [T4]; fun_prop
  have hint : (∫ x in (0 : ℝ)..1, wexp h t m θ (P ∪ G ∪ R) x) -
      (1 - t ^ 2 * R.card / 4 : ℝ) * ∫ x in (0 : ℝ)..1, w x =
      (∫ x in (0 : ℝ)..1, T1 x) + (∫ x in (0 : ℝ)..1, T2 x) +
        ((∫ x in (0 : ℝ)..1, T3 x) + ∫ x in (0 : ℝ)..1, T4 x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((wexp_continuous hhc t m θ _).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (f := fun x => T1 x + T2 x) (g := fun x => T3 x + T4 x)
        ((c1.add c2).intervalIntegrable _ _) ((c3.add c4).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ => hdecomp x
  have hwb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖w x‖ ≤ H := fun x hx =>
    (norm_wexp h t m θ P x).trans_le (hH x hx)
  have b1 : ‖∫ x in (0 : ℝ)..1, T1 x‖ ≤ H * |t| * ∫ x in (0 : ℝ)..1, |trig m θ G x| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine Eventually.of_forall fun x hx => ?_
    have hx' := Set.Ioc_subset_Icc_self hx
    simp only [T1]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc, ← abs_mul]
    exact mul_le_mul (hwb x hx') Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _) hH0
  have b2 : ‖∫ x in (0 : ℝ)..1, T2 x‖ ≤
      4 * H * |t| ^ 3 * ∫ x in (0 : ℝ)..1, |trig m θ R x| ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine Eventually.of_forall fun x hx => ?_
    have hx' := Set.Ioc_subset_Icc_self hx
    simp only [T2]
    rw [norm_mul]
    refine (mul_le_mul (hwb x hx') (exp_taylor_two (y x)) (norm_nonneg _) hH0).trans (le_of_eq ?_)
    simp only [y]
    rw [abs_mul]
    ring
  have b3 : ‖∫ x in (0 : ℝ)..1, T3 x‖ ≤ |t| * (n * K) := by
    simp only [T3]
    rw [intervalIntegral.integral_const_mul, norm_mul]
    have : ‖(t * Complex.I : ℂ)‖ = |t| := by simp
    rw [this]
    gcongr
  have b4 : ‖∫ x in (0 : ℝ)..1, T4 x‖ ≤ t ^ 2 / 4 * (2 * n ^ 2 * K) := by
    simp only [T4]
    rw [intervalIntegral.integral_const_mul, norm_mul]
    have : ‖(-(t ^ 2 / 4) : ℂ)‖ = t ^ 2 / 4 := by simp
    rw [this]
    gcongr
  rw [hint]
  have b5 : ‖(∫ x in (0 : ℝ)..1, T1 x) + (∫ x in (0 : ℝ)..1, T2 x) +
        ((∫ x in (0 : ℝ)..1, T3 x) + ∫ x in (0 : ℝ)..1, T4 x)‖ ≤ _ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2))
      ((norm_add_le _ _).trans (add_le_add b3 b4)))
  refine b5.trans ?_
  have : 0 ≤ t ^ 2 * n ^ 2 * K := by positivity
  nlinarith

end ErdosStretchedExponentialFrequencies
