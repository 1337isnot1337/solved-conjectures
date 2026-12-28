import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# A logarithmic lower bound for homogeneous approximation at corners

Let `K = -K` be a convex body in `ℝ ^ d` with a boundary point that has more than one supporting
hyperplane. If `g` and `h` are real homogeneous polynomials of degrees `n` and `n + 1`, then the
uniform norm of `1 - g - h` on the boundary of `K` is at least `c / log n` for all `n ≥ 2`, where
`c > 0` depends only on `K`. This is `log_lower_bound`. It settles Problem 4 (`kroo_problem_four`,
all polytopes `K = -K` with nonempty interior in dimension at least two) and Problem 3
(`kroo_problem_three`, the square `|x| + |y| = 1`) of A. Kroó, *Homogeneous polynomial approximation on convex and star like domains*,
Dolomites Research Notes on Approximation 16 (2023), Section 5.

The proof follows `results/kroo-lower-bound-corners/PROOF.md` with two changes.

* The growth estimate near the corner does not use Jensen's inequality and an integral of a
  logarithm. The polynomial is divided by the explicit function `majorant` on a half-disc, and the
  maximum principle is applied. On the half-circle a crude bound from the Phragmén--Lindelöf
  principle is enough.
* The estimate is proved with `1 + log N` in place of `log N`. It then holds for every `N ≥ 1`, and
  small degrees need no separate compactness argument.
-/

open Complex Set Filter Topology Polynomial Bornology

namespace KrooCornerLowerBound

/-! ## Growth in a half-plane -/

/-- A polynomial is bounded by a constant times `‖w + 1‖ ^ N` on the right half-plane. -/
lemma exists_bound_half_plane (R : ℂ[X]) (N : ℕ) (hdeg : R.natDegree ≤ N) :
    ∃ M : ℝ, ∀ w : ℂ, 0 ≤ w.re → ‖R.eval w‖ ≤ M * ‖w + 1‖ ^ N := by
  refine ⟨∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖, fun w hw ↦ ?_⟩
  have h1 : 1 ≤ ‖w + 1‖ := by
    have := Complex.re_le_norm (w + 1)
    simp at this; linarith
  have h2 : ‖w‖ ≤ ‖w + 1‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi' : i ≤ N := by have := Finset.mem_range.1 hi; omega
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 i).trans (pow_le_pow_right₀ h1 hi')

/-- A crude bound from the Phragmén--Lindelöf principle. -/
lemma crude_bound (R : ℂ[X]) (N : ℕ) (hdeg : R.natDegree ≤ N)
    (hR : ∀ x : ℝ, ‖R.eval (x * I)‖ ≤ 3 * (1 + |x|) ^ N) (w : ℂ) (hw : 0 ≤ w.re) :
    ‖R.eval w‖ ≤ 3 * 2 ^ N * ‖w + 1‖ ^ N := by
  have hne : ∀ w : ℂ, 0 ≤ w.re → w + 1 ≠ 0 := by
    intro w hw h
    have := congrArg Complex.re h
    simp at this; linarith
  obtain ⟨M, hM⟩ := exists_bound_half_plane R N hdeg
  have hcl : closure {z : ℂ | 0 < z.re} = {z : ℂ | 0 ≤ z.re} := Complex.closure_setOfPred_lt_re 0
  have hbd : ∀ z : ℂ, 0 ≤ z.re → ‖R.eval z / (z + 1) ^ N‖ ≤ M := by
    intro z hz
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hne z hz)) _)]
    exact hM z hz
  have key : ‖R.eval w / (w + 1) ^ N‖ ≤ 3 * 2 ^ N := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real
      (f := fun z ↦ R.eval z / (z + 1) ^ N) ?_ ?_ ?_ ?_ hw
    · apply DifferentiableOn.diffContOnCl
      rw [hcl]
      intro z hz
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (z + 1) ^ N) z := by fun_prop
      exact (R.differentiableAt.div h1 (pow_ne_zero N (hne z hz))).differentiableWithinAt
    · refine ⟨1, by norm_num, 0, ?_⟩
      refine Asymptotics.IsBigO.of_bound M ?_
      refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_)
      simpa using hbd z (le_of_lt hz)
    · refine ⟨M, ?_⟩
      simp only [eventually_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact hbd x (by simpa using hx)
    · intro x
      have h0 : (x : ℂ) * I + 1 ≠ 0 := hne _ (by simp)
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 h0) _), mul_assoc, ← mul_pow]
      refine (hR x).trans ?_
      gcongr
      have h1 := Complex.abs_re_le_norm ((x : ℂ) * I + 1)
      have h2 := Complex.abs_im_le_norm ((x : ℂ) * I + 1)
      simp at h1 h2
      linarith
  rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hne w hw)) _)] at key

/-- The comparison function `(N w + 1 / L) exp (N (2 w - 2 w log w))`. -/
noncomputable def majorant (N L : ℝ) (w : ℂ) : ℂ :=
  (N * w + (1 / L : ℝ)) * exp (N * (2 * w - 2 * (w * log w)))

lemma continuousWithinAt_mul_log (w : ℂ) (hw : 0 ≤ w.re) : ContinuousWithinAt (fun w ↦ w * log w)
    {z : ℂ | 0 ≤ z.re} w := by
  by_cases h : w = 0
  · subst h
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, zero_mul]
    apply squeeze_zero_norm (a := fun z : ℂ ↦ |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi)
    · intro z
      rw [norm_mul, abs_mul, abs_norm, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.log_re, Complex.log_im]
      exact add_le_add le_rfl (Complex.abs_arg_le_pi z)
    · have : Continuous fun z : ℂ ↦ |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi :=
        ((Real.continuous_mul_log.comp continuous_norm).abs).add (by fun_prop)
      simpa using this.tendsto 0
  · have hs : w ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hw.lt_or_eq with h1 | h1
      · exact Or.inl h1
      · right; intro h2; exact h (Complex.ext h1.symm h2)
    exact (continuousAt_id.mul (continuousAt_clog hs)).continuousWithinAt

lemma majorant_ne_zero {N L : ℝ} (hN : 0 ≤ N) (hL : 0 < L) (w : ℂ) (hw : 0 ≤ w.re) :
    majorant N L w ≠ 0 := by
  refine mul_ne_zero (fun h ↦ ?_) (exp_ne_zero _)
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at this
  have h1 : 0 < 1 / L := by positivity
  nlinarith [mul_nonneg hN hw]

lemma norm_majorant (N L : ℝ) (w : ℂ) : ‖majorant N L w‖ = ‖(N : ℂ) * w + (1 / L : ℝ)‖ *
    Real.exp (N * (2 * w.re - 2 * (w.re * Real.log ‖w‖ - w.im * arg w))) := by
  rw [majorant, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re]
  congr 4
  · simp
  · simp [Complex.mul_re, Complex.log_re, Complex.log_im]

lemma im_mul_arg_nonneg (w : ℂ) : 0 ≤ w.im * arg w := by
  rcases le_total 0 w.im with h | h
  · exact mul_nonneg h (Complex.arg_nonneg_iff.2 h)
  · rcases h.lt_or_eq with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (Complex.arg_neg_iff.2 h).le
    · simp [h]

lemma im_sq_le_im_mul_arg (w : ℂ) (hw : ‖w‖ = 1) : w.im ^ 2 ≤ w.im * arg w := by
  have h1 : Real.sin (arg w) = w.im := by rw [Complex.sin_arg, hw, div_one]
  have h2 : |w.im| ≤ |arg w| := by rw [← h1]; exact Real.abs_sin_le_abs
  rw [← abs_of_nonneg (im_mul_arg_nonneg w), abs_mul, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- The main growth estimate, in the right half-plane. -/
lemma half_plane_bound (R : ℂ[X]) (N : ℕ) (hN : 1 ≤ N) (hdeg : R.natDegree ≤ N)
    (L : ℝ) (hL : 1 ≤ L) (hlog : Real.log N ≤ L)
    (hR : ∀ x : ℝ, ‖R.eval (x * I)‖ ≤ 3 * (1 + |x|) ^ N)
    (hR' : ∀ x : ℝ, N * |x| ≤ 1 → ‖R.eval (x * I)‖ ≤ Real.exp 1 * (N * |x| + 1 / L))
    (w : ℂ) (hw : 0 ≤ w.re) (hw' : ‖w‖ ≤ 1 / (N * L)) :
    ‖R.eval w‖ ≤ 12 * Real.exp 16 / L := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < L := by linarith
  have hLi : 0 < 1 / L := by positivity
  set U : Set ℂ := Metric.ball 0 1 ∩ {z : ℂ | 0 < z.re} with hU
  have hcl : closure U ⊆ {z : ℂ | 0 ≤ z.re} := by
    refine (closure_mono inter_subset_right).trans ?_
    exact (Complex.closure_setOfPred_lt_re 0).subset
  have hfr : ∀ z ∈ frontier U, 0 ≤ z.re ∧ ((z.re = 0 ∧ ‖z‖ ≤ 1) ∨ ‖z‖ = 1) := by
    intro z hz
    refine ⟨hcl (frontier_subset_closure hz), ?_⟩
    rcases frontier_inter_subset _ _ hz with h | h
    · right
      have := Metric.frontier_ball_subset_sphere h.1
      simpa using this
    · left
      have h1 := h.2
      have h2 := Metric.closure_ball_subset_closedBall h.1
      rw [Complex.frontier_setOfPred_lt_re] at h1
      exact ⟨h1, by simpa using h2⟩
  have hF0 := fun z hz ↦ majorant_ne_zero (N := N) (L := L) (by linarith) hL0 z hz
  have hdiff : DiffContOnCl ℂ (fun z ↦ R.eval z / majorant N L z) U := by
    constructor
    · intro z hz
      have hz0 : 0 < z.re := hz.2
      have hs : z ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hz0)
      have h1 : DifferentiableAt ℂ (majorant N L) z := by
        unfold majorant
        have : DifferentiableAt ℂ (fun w : ℂ ↦ w * log w) z :=
          differentiableAt_fun_id.mul (Complex.differentiableAt_log hs)
        refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.cexp ?_)
        exact (DifferentiableAt.sub (by fun_prop) (this.const_mul 2)).const_mul _
      exact (R.differentiableAt.div h1 (hF0 z hz0.le)).differentiableWithinAt
    · intro z hz
      have h1 : ContinuousWithinAt (majorant N L) (closure U) z := by
        have h2 := (continuousWithinAt_mul_log z (hcl hz)).mono hcl
        unfold majorant
        refine ContinuousWithinAt.mul (by fun_prop) (ContinuousWithinAt.cexp ?_)
        exact continuousWithinAt_const.mul
          (ContinuousWithinAt.sub (by fun_prop) (continuousWithinAt_const.mul h2))
      exact R.continuous.continuousWithinAt.div h1 (hF0 z (hcl hz))
  have hbd : ∀ z ∈ frontier U, ‖R.eval z / majorant N L z‖ ≤ 6 := by
    intro z hz
    obtain ⟨hre, h⟩ := hfr z hz
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hF0 z hre)), norm_majorant,
      Complex.ofReal_natCast]
    rcases h with ⟨h0, h1⟩ | h1
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x * I := ⟨z.im, by apply Complex.ext <;> simp [h0]⟩
      have hA1 : N * |x| ≤ ‖(N : ℂ) * (x * I) + (1 / L : ℝ)‖ := by
        have := Complex.abs_im_le_norm ((N : ℂ) * (x * I) + (1 / L : ℝ))
        simpa [abs_mul] using this
      have hA2 : 1 / L ≤ ‖(N : ℂ) * (x * I) + (1 / L : ℝ)‖ := by
        have := Complex.re_le_norm ((N : ℂ) * (x * I) + (1 / L : ℝ))
        simpa using this
      have hE : |x| ≤ 2 * ((x * I : ℂ).im * arg (x * I)) := by
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · have : (x : ℂ) * I = ((-x : ℝ) : ℂ) * (-I) := by push_cast; ring
          rw [this, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I, abs_of_neg hx]
          simp
          nlinarith [Real.pi_gt_three]
        · simp
        · rw [Complex.arg_real_mul _ hx, Complex.arg_I, abs_of_pos hx]
          simp
          nlinarith [Real.pi_gt_three]
      set A := ‖(N : ℂ) * (x * I) + (1 / L : ℝ)‖ with hA
      have hA0 : 0 ≤ A := norm_nonneg _
      have hexp : Real.exp (N * |x|) ≤ Real.exp (N * (2 * (x * I : ℂ).re - 2 *
          ((x * I : ℂ).re * Real.log ‖(x * I : ℂ)‖ - (x * I : ℂ).im * arg (x * I)))) := by
        apply Real.exp_le_exp.2
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [h0]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp hA0) (by norm_num))
      by_cases hx : N * |x| ≤ 1
      · refine (hR' x hx).trans ?_
        have h1 : 1 ≤ Real.exp (N * |x|) := Real.one_le_exp (by positivity)
        have h3 := Real.exp_one_lt_d9
        have h4 : A ≤ A * Real.exp (N * |x|) := le_mul_of_one_le_right hA0 h1
        have h5 : Real.exp 1 * (N * |x| + 1 / L) ≤ 3 * (N * |x| + 1 / L) := by
          gcongr; linarith
        linarith
      · refine (hR x).trans ?_
        have h1 : (1 + |x|) ^ N ≤ Real.exp (N * |x|) := by
          rw [Real.exp_nat_mul]
          gcongr
          linarith [Real.add_one_le_exp |x|]
        have h2 : 1 ≤ A := by linarith
        have h3 : Real.exp (N * |x|) ≤ A * Real.exp (N * |x|) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h2
        have := Real.exp_pos (N * |x|)
        linarith
    · have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.sq_norm z
        rw [h1, Complex.normSq_apply] at this; linarith
      have hA : 1 ≤ ‖(N : ℂ) * z + (1 / L : ℝ)‖ := by
        rw [← abs_of_nonneg (norm_nonneg ((N : ℂ) * z + (1 / L : ℝ))), ← one_le_sq_iff_one_le_abs,
          Complex.sq_norm, Complex.normSq_apply]
        have e1 : ((N : ℂ) * z + (1 / L : ℝ)).re = N * z.re + 1 / L := by simp
        have e2 : ((N : ℂ) * z + (1 / L : ℝ)).im = N * z.im := by simp
        rw [e1, e2]
        have : 0 ≤ N * z.re := by positivity
        have h3 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN'
        nlinarith [mul_nonneg this hLi.le, sq_nonneg (1 / L)]
      have hre1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
      have hexp : Real.exp (N * 2) ≤ Real.exp (N * (2 * z.re - 2 *
          (z.re * Real.log ‖z‖ - z.im * arg z))) := by
        apply Real.exp_le_exp.2
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have := im_sq_le_im_mul_arg z h1
        rw [h1, Real.log_one]
        nlinarith
      have hc := crude_bound R N hdeg hR z hre
      have h2 : ‖z + 1‖ ≤ 2 := (norm_add_le _ _).trans (by simp [h1]; norm_num)
      have h4 : (2 : ℝ) ^ N * ‖z + 1‖ ^ N ≤ Real.exp (N * 2) := by
        rw [Real.exp_nat_mul, ← mul_pow]
        gcongr
        have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h6 := Real.exp_one_gt_d9
        nlinarith
      have h7 : Real.exp (N * 2) ≤ ‖(N : ℂ) * z + (1 / L : ℝ)‖ * Real.exp (N * (2 * z.re - 2 *
          (z.re * Real.log ‖z‖ - z.im * arg z))) :=
        hexp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hA)
      have := Real.exp_pos (N * 2 : ℝ)
      calc _ ≤ _ := hc
        _ = 3 * (2 ^ N * ‖z + 1‖ ^ N) := by ring
        _ ≤ 6 * Real.exp (N * 2) := by linarith
        _ ≤ _ := by gcongr
  -- the point `w` lies in the closure of `U`
  have hNL : 1 ≤ N * L := by nlinarith
  have hw1 : ‖w‖ ≤ 1 := hw'.trans (by rw [div_le_one (by linarith)]; exact hNL)
  have hwU : w ∈ closure U := by
    rw [hU]
    have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.re}) :=
      (convex_closedBall _ _).inter (convex_halfSpace_re_ge 0)
    have ho : ((1 / 2 : ℝ) : ℂ) ∈ interior (Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.re}) := by
      rw [interior_inter, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_re]
      constructor
      · rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
      · simp
    have hmem : w ∈ closure (Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.re}) :=
      subset_closure ⟨by simpa using hw1, hw⟩
    rwa [← hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, ho⟩,
      interior_inter, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_re]
      at hmem
  have hmain := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset inter_subset_left) hdiff hbd hwU
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hF0 w hw)), norm_majorant,
    Complex.ofReal_natCast] at hmain
  have hwNL : N * ‖w‖ ≤ 1 / L := by
    calc N * ‖w‖ ≤ N * (1 / (N * L)) := by gcongr
      _ = 1 / L := by field_simp
  have hA : ‖(N : ℂ) * w + (1 / L : ℝ)‖ ≤ 2 / L := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hLi.le]
    calc _ ≤ 1 / L + 1 / L := by linarith
      _ = _ := by ring
  have hL1 : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
  -- the exponent is bounded
  have hent : -(N * (‖w‖ * Real.log ‖w‖)) ≤ 3 := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; norm_num
    · have h1 : Real.log (1 / (N * L * ‖w‖)) ≤ 1 / (N * L * ‖w‖) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_mul (by positivity) h.ne',
        Real.log_mul (by positivity) hL0.ne', Real.log_one] at h1
      have h2 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
      have h3 : -Real.log ‖w‖ ≤ 1 / (N * L * ‖w‖) + 2 * L := by linarith
      calc -(N * (‖w‖ * Real.log ‖w‖)) = N * ‖w‖ * (-Real.log ‖w‖) := by ring
        _ ≤ N * ‖w‖ * (1 / (N * L * ‖w‖) + 2 * L) := by gcongr
        _ = 1 / L + 2 * (N * ‖w‖ * L) := by field_simp
        _ ≤ 1 + 2 * (1 / L * L) := by gcongr
        _ = 3 := by field_simp; norm_num
  have hE : N * (2 * w.re - 2 * (w.re * Real.log ‖w‖ - w.im * arg w)) ≤ 16 := by
    have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have h2 : w.im * arg w ≤ ‖w‖ * 4 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_im_le_norm w)
        ((Complex.abs_arg_le_pi w).trans (by linarith [Real.pi_lt_four])) (abs_nonneg _)
        (norm_nonneg _)
    have h3 : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hw1
    have h4 : -(w.re * Real.log ‖w‖) ≤ -(‖w‖ * Real.log ‖w‖) := by nlinarith
    have h5 : N * (2 * w.re - 2 * (w.re * Real.log ‖w‖ - w.im * arg w)) ≤
        N * (2 * ‖w‖ + 2 * -(‖w‖ * Real.log ‖w‖) + 8 * ‖w‖) := by
      gcongr; linarith
    linarith
  have h1 := Real.exp_le_exp.2 hE
  calc ‖R.eval w‖ ≤ _ := hmain
    _ ≤ 6 * (2 / L * Real.exp 16) := by gcongr
    _ = 12 * Real.exp 16 / L := by ring

/-! ## The one-variable estimate -/

/-- The constant in the growth estimate. -/
noncomputable def growthConst : ℝ := 12 * Real.exp 16

lemma growthConst_pos : 0 < growthConst := by unfold growthConst; positivity

/-- The growth estimate on a full disc. -/
lemma disc_bound (Q : ℂ[X]) (N : ℕ) (hN : 1 ≤ N) (hdeg : Q.natDegree ≤ N)
    (L : ℝ) (hL : 1 ≤ L) (hlog : Real.log N ≤ L)
    (hQ : ∀ x : ℝ, ‖Q.eval (x : ℂ)‖ ≤ 3 * (1 + |x|) ^ N)
    (hQ' : ∀ x : ℝ, N * |x| ≤ 1 → ‖Q.eval (x : ℂ)‖ ≤ Real.exp 1 * (N * |x| + 1 / L))
    (z : ℂ) (hz : ‖z‖ ≤ 1 / (N * L)) : ‖Q.eval z‖ ≤ growthConst / L := by
  have hdeg' : ∀ a : ℂ, (Q.comp (C a * X)).natDegree ≤ N := by
    intro a
    refine natDegree_comp_le.trans ?_
    calc _ ≤ N * 1 := Nat.mul_le_mul hdeg ((natDegree_C_mul_le a X).trans natDegree_X_le)
      _ = N := mul_one N
  rcases le_total 0 z.im with h | h
  · have := half_plane_bound (Q.comp (C I * X)) N hN (hdeg' I) L hL hlog
      (fun x ↦ by
        have := hQ (-x)
        have e : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by
          push_cast; linear_combination (x : ℂ) * I_mul_I
        simpa [e, -ofReal_neg] using this)
      (fun x hx ↦ by
        have := hQ' (-x) (by simpa using hx)
        have e : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by
          push_cast; linear_combination (x : ℂ) * I_mul_I
        simpa [e, -ofReal_neg] using this)
      (-I * z) (by simpa using h) (by simpa using hz)
    have e : I * (-I * z) = z := by linear_combination -z * I_mul_I
    unfold growthConst
    simpa only [eval_comp, eval_mul, eval_C, eval_X, e] using this
  · have := half_plane_bound (Q.comp (C (-I) * X)) N hN (hdeg' (-I)) L hL hlog
      (fun x ↦ by
        have := hQ x
        have e : -I * ((x : ℂ) * I) = x := by linear_combination -(x : ℂ) * I_mul_I
        simpa only [eval_comp, eval_mul, eval_C, eval_X, e] using this)
      (fun x hx ↦ by
        have := hQ' x hx
        have e : -I * ((x : ℂ) * I) = x := by linear_combination -(x : ℂ) * I_mul_I
        simpa only [eval_comp, eval_mul, eval_C, eval_X, e] using this)
      (I * z) (by simpa using h) (by simpa using hz)
    have e : -I * (I * z) = z := by linear_combination -z * I_mul_I
    unfold growthConst
    simpa only [eval_comp, eval_mul, eval_C, eval_X, e] using this

/-- A second difference is quadratically small if the polynomial is almost constant on a disc. -/
lemma second_difference_bound (P : ℂ[X]) (ρ B : ℝ) (hρ : 0 < ρ)
    (hP : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖P.eval z - 1‖ ≤ B) (t : ℝ) (ht : |t| ≤ ρ) :
    ‖P.eval (t : ℂ) + P.eval (-t : ℂ) - 2 * P.eval 0‖ ≤ 4 * B * (t / ρ) ^ 2 := by
  set G : ℂ[X] := P + P.comp (C (-1) * X) - C (2 * P.eval 0) with hG
  have hGe : ∀ z : ℂ, G.eval z = P.eval z + P.eval (-z) - 2 * P.eval 0 := by
    intro z; simp [hG]
  have hdvd : (X : ℂ[X]) ^ 2 ∣ G := by
    rw [X_pow_dvd_iff]
    intro d hd
    have h0 : d = 0 ∨ d = 1 := by omega
    rcases h0 with rfl | rfl
    · rw [coeff_zero_eq_eval_zero, hGe]; simp; ring
    · have h1 : (P.comp (C (-1) * X)).coeff 1 = -P.coeff 1 := by
        rw [comp_C_mul_X_coeff]; ring
      rw [hG, coeff_sub, coeff_add, h1, coeff_C]; simp
  obtain ⟨K, hK⟩ := hdvd
  have hGb : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖G.eval z‖ ≤ 4 * B := by
    intro z hz
    have e : G.eval z = (P.eval z - 1) + (P.eval (-z) - 1) - 2 * (P.eval 0 - 1) := by
      rw [hGe]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul]
    have h1 := hP z hz
    have h2 := hP (-z) (by simpa using hz)
    have h3 := hP 0 (by simpa using hρ.le)
    norm_num
    linarith
  have hKb : ∀ z ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖K.eval z‖ ≤ 4 * B / ρ ^ 2 := by
    intro z hz
    rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
    have h1 := hGb z hz.le
    rw [hK, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    K.differentiable.diffContOnCl hKb (z := (t : ℂ))
    (by rw [closure_ball _ hρ.ne']; simpa using ht)
  rw [← hGe, hK, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  calc t ^ 2 * ‖K.eval (t : ℂ)‖ ≤ t ^ 2 * (4 * B / ρ ^ 2) := by gcongr
    _ = _ := by ring

/-- The one-variable form of the lower bound. The constant depends only on the size `κ` of the
corner. -/
theorem one_variable_bound (κ : ℝ) (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (P : ℝ[X]), P.natDegree ≤ N → ∀ (p : ℝ → ℝ) (ε : ℝ),
      (∀ t, 0 ≤ p t) → (∀ t, |p t - 1| ≤ |t|) →
      (∀ t, 0 < t → t ≤ 1 → κ * N * t ≤ p t ^ N + p (-t) ^ N - 2) →
      (∀ t, |P.eval t - p t ^ N| ≤ ε * p t ^ N) → c / (1 + Real.log N) ≤ ε := by
  have hC := growthConst_pos
  set l : ℝ := min 1 (κ / (8 * growthConst)) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := min_le_left _ _
  have hl2 : 8 * growthConst * l ≤ κ := by
    have : l ≤ κ / (8 * growthConst) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨min 1 (κ * l / 16), by positivity, ?_⟩
  intro N hN P hdeg p ε hp hlip hcorner hP
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set L : ℝ := 1 + Real.log N with hLdef
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  have hL : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  rcases le_or_gt ε (1 / L) with hε | hε
  swap
  · refine le_trans ?_ hε.le
    gcongr
    exact min_le_left _ _
  have hL1 : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
  have hp0 : p 0 = 1 := by
    have := hlip 0
    rw [abs_zero] at this
    linarith [abs_eq_zero.1 (le_antisymm this (abs_nonneg _))]
  have hε0 : 0 ≤ ε := by
    have := (abs_nonneg _).trans (hP 0)
    simpa [hp0] using this
  have hup : ∀ t, p t ≤ 1 + |t| := fun t ↦ by linarith [(abs_le.1 (hlip t)).2]
  have hlow : ∀ t, 1 - |t| ≤ p t := fun t ↦ by linarith [(abs_le.1 (hlip t)).1]
  have hpow : ∀ t, p t ^ N ≤ (1 + |t|) ^ N := fun t ↦ pow_le_pow_left₀ (hp t) (hup t) N
  have hexp : ∀ t : ℝ, (1 + |t|) ^ N ≤ Real.exp (N * |t|) := by
    intro t
    rw [Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp |t|]
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) - 1 with hQ
  have hPe : ∀ t : ℝ, (P.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((P.eval t : ℝ) : ℂ) := by
    intro t
    rw [eval_map_algebraMap, ← Complex.coe_algebraMap, aeval_algebraMap_apply]
    simp
  have hQe : ∀ t : ℝ, ‖Q.eval (t : ℂ)‖ = |P.eval t - 1| := by
    intro t
    rw [hQ, eval_sub, hPe, eval_one, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hQdeg : Q.natDegree ≤ N := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one]
    exact max_le (natDegree_map_le.trans hdeg) (Nat.zero_le N)
  have htri : ∀ t : ℝ, |P.eval t - 1| ≤ |p t ^ N - 1| + ε * p t ^ N := by
    intro t
    have := abs_add_le (P.eval t - p t ^ N) (p t ^ N - 1)
    rw [show P.eval t - p t ^ N + (p t ^ N - 1) = P.eval t - 1 by ring] at this
    linarith [hP t]
  have hb1 : ∀ x : ℝ, ‖Q.eval (x : ℂ)‖ ≤ 3 * (1 + |x|) ^ N := by
    intro x
    rw [hQe]
    refine (htri x).trans ?_
    have h1 : (1 : ℝ) ≤ (1 + |x|) ^ N := one_le_pow₀ (by linarith [abs_nonneg x])
    have h2 := hpow x
    have h3 : 0 ≤ p x ^ N := pow_nonneg (hp x) N
    have h4 : ε * p x ^ N ≤ 1 * p x ^ N := by gcongr; linarith
    have h5 : |p x ^ N - 1| ≤ (1 + |x|) ^ N := by rw [abs_le]; constructor <;> linarith
    linarith
  have hb2 : ∀ x : ℝ, N * |x| ≤ 1 →
      ‖Q.eval (x : ℂ)‖ ≤ Real.exp 1 * (N * |x| + 1 / L) := by
    intro x hx
    rw [hQe]
    refine (htri x).trans ?_
    set s := N * |x| with hs
    have hs0 : 0 ≤ s := by positivity
    have hx1 : |x| ≤ 1 := by nlinarith [abs_nonneg x]
    have h2 : p x ^ N ≤ Real.exp s := (hpow x).trans (hexp x)
    have h3 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.2 hx
    have h4 : 1 - s ≤ p x ^ N := by
      have := one_add_mul_le_pow (a := -|x|) (by linarith) N
      refine le_trans (by rw [hs]; linarith) (this.trans ?_)
      exact pow_le_pow_left₀ (by linarith) (by linarith [hlow x]) N
    have h5 : Real.exp s - 1 ≤ Real.exp 1 * s := by
      have h6 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      have h7 : Real.exp s * (1 - s) ≤ 1 := by
        calc _ ≤ Real.exp s * Real.exp (-s) := by gcongr
          _ = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have h8 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h9 : |p x ^ N - 1| ≤ Real.exp 1 * s := by
      rw [abs_le]; constructor <;> nlinarith
    have h10 : ε * p x ^ N ≤ 1 / L * Real.exp 1 := by
      have := pow_nonneg (hp x) N
      gcongr; exact h2.trans h3
    linarith
  set ρ : ℝ := 1 / (N * L) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hdisc := disc_bound Q N hN hQdeg L hL (by linarith) hb1 hb2
  have ht0 : 0 < l * ρ := by positivity
  have hNρ : N * ρ = 1 / L := by rw [hρ]; field_simp
  have hNt : N * (l * ρ) ≤ 1 := by
    calc N * (l * ρ) = l * (1 / L) := by rw [← hNρ]; ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  have ht1 : l * ρ ≤ 1 := by nlinarith
  have hsd := second_difference_bound (P.map (algebraMap ℝ ℂ)) ρ (growthConst / L) hρ0
    (fun z hz ↦ by simpa [hQ] using hdisc z hz) (l * ρ)
    (by rw [abs_of_pos ht0]; nlinarith)
  have e1 : (-((l * ρ : ℝ) : ℂ)) = ((-(l * ρ) : ℝ) : ℂ) := by push_cast; ring
  have e2 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
  rw [e1, e2, hPe, hPe, hPe] at hsd
  have e3 : ((P.eval (l * ρ) : ℝ) : ℂ) + ((P.eval (-(l * ρ)) : ℝ) : ℂ) -
      2 * ((P.eval 0 : ℝ) : ℂ) =
      ((P.eval (l * ρ) + P.eval (-(l * ρ)) - 2 * P.eval 0 : ℝ) : ℂ) := by push_cast; ring
  rw [e3, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, div_self hρ0.ne', mul_one] at hsd
  have h1 := (le_abs_self _).trans hsd
  have h2 := hcorner (l * ρ) ht0 ht1
  have h3 := (abs_le.1 (hP (l * ρ))).1
  have h4 := (abs_le.1 (hP (-(l * ρ)))).1
  have h5 := (abs_le.1 (hP 0)).2
  rw [hp0, one_pow] at h5
  have hpe : ∀ t : ℝ, |t| = l * ρ → p t ^ N ≤ 3 := by
    intro t ht
    refine ((hpow t).trans (hexp t)).trans ?_
    rw [ht]
    exact (Real.exp_le_exp.2 hNt).trans (by linarith [Real.exp_one_lt_d9])
  have h6 : ε * p (l * ρ) ^ N ≤ ε * 3 := by gcongr; exact hpe _ (abs_of_pos ht0)
  have h7 : ε * p (-(l * ρ)) ^ N ≤ ε * 3 := by
    gcongr; exact hpe _ (by rw [abs_neg, abs_of_pos ht0])
  have h8 : κ * N * (l * ρ) = κ * l / L := by
    calc _ = κ * l * (N * ρ) := by ring
      _ = _ := by rw [hNρ]; ring
  rw [h8] at h2
  have h9 : 4 * (growthConst / L) * l ^ 2 ≤ κ * l / L / 2 := by
    calc 4 * (growthConst / L) * l ^ 2 = (8 * growthConst * l) * l / L / 2 := by ring
      _ ≤ _ := by gcongr
  calc min 1 (κ * l / 16) / L ≤ (κ * l / 16) / L := by gcongr; exact min_le_right _ _
    _ = κ * l / L / 16 := by ring
    _ ≤ ε := by linarith

/-! ## Convex bodies and corners -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `H` is a supporting hyperplane of `K` at `v`: it is `{x | l x = l v}` for a nonzero continuous
linear functional `l` whose maximum on `K` is `l v`. -/
def IsSupportingHyperplane (K : Set E) (v : E) (H : Set E) : Prop :=
  ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ (∀ x ∈ K, l x ≤ l v) ∧ H = {x | l x = l v}

/-- Some boundary point of `K` has more than one supporting hyperplane. -/
def HasCorner (K : Set E) : Prop :=
  ∃ v ∈ frontier K, ∃ H₁ H₂ : Set E, H₁ ≠ H₂ ∧
    IsSupportingHyperplane K v H₁ ∧ IsSupportingHyperplane K v H₂

/-- A symmetric convex set with nonempty interior is a neighbourhood of the origin. -/
lemma mem_nhds_zero_of_symmetric {K : Set E} (hK : Convex ℝ K) (hint : (interior K).Nonempty)
    (hsymm : -K = K) : K ∈ 𝓝 (0 : E) := by
  obtain ⟨x, hx⟩ := hint
  have hx' : -x ∈ interior K := by
    have h := (Homeomorph.neg E).preimage_interior K
    have e : (Homeomorph.neg E) ⁻¹' K = K := hsymm
    rw [e] at h
    rw [← h] at hx
    exact hx
  have := hK.interior hx hx' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_neg, add_neg_cancel] at this
  exact mem_interior_iff_mem_nhds.1 this

lemma le_gauge_mul {K : Set E} (h0 : K ∈ 𝓝 (0 : E)) (l : E →L[ℝ] ℝ) (a : ℝ)
    (hl : ∀ x ∈ K, l x ≤ a) (x : E) : l x ≤ gauge K x * a := by
  have ha : 0 ≤ a := by simpa using hl 0 (mem_of_mem_nhds h0)
  have h1 : ∀ b, gauge K x < b → l x ≤ b * a := by
    intro b hb
    obtain ⟨r, hr0, hrb, y, hy, rfl⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero h0) hb
    simp only [map_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hl y hy) hr0.le).trans (mul_le_mul_of_nonneg_right hrb.le ha)
  refine ge_of_tendsto (f := fun b ↦ b * a) (x := 𝓝[>] (gauge K x)) ?_
    (eventually_of_mem self_mem_nhdsWithin h1)
  exact ((continuous_mul_const a).tendsto _).mono_left nhdsWithin_le_nhds

lemma gauge_abs_smul {K : Set E} (hsymm : -K = K) (t : ℝ) (x : E) :
    gauge K (t • x) = |t| * gauge K x := by
  have hneg : ∀ y ∈ K, -y ∈ K := fun y hy ↦ by rw [← hsymm]; simpa using hy
  rcases le_total 0 t with h | h
  · rw [gauge_smul_of_nonneg h, abs_of_nonneg h, smul_eq_mul]
  · rw [← gauge_neg hneg, ← neg_smul, gauge_smul_of_nonneg (neg_nonneg.2 h), abs_of_nonpos h,
      smul_eq_mul]

/-- The data of Section 1 of the written proof: a direction `w` along which the norm has a
corner at `v`. -/
lemma exists_corner_direction {K : Set E} (hK : Convex ℝ K) (h0 : K ∈ 𝓝 (0 : E))
    (hsymm : -K = K) (hcorner : HasCorner K) :
    ∃ v w : E, ∃ l l' : E →L[ℝ] ℝ, gauge K v = 1 ∧ gauge K w = 1 ∧
      l v = 1 ∧ l' v = 1 ∧ (∀ x, l x ≤ gauge K x) ∧ (∀ x, l' x ≤ gauge K x) ∧ l w < l' w := by
  obtain ⟨v, hv, H₁, H₂, hne, ⟨l₁, h₁, hs₁, rfl⟩, ⟨l₂, h₂, hs₂, rfl⟩⟩ := hcorner
  have hpos : ∀ l : E →L[ℝ] ℝ, l ≠ 0 → (∀ x ∈ K, l x ≤ l v) → 0 < l v := by
    intro l hl hs
    refine lt_of_le_of_ne (by simpa using hs 0 (mem_of_mem_nhds h0)) fun h ↦ hl ?_
    have h2 : ∀ x, l x ≤ 0 := fun x ↦ by
      have := le_gauge_mul h0 l _ hs x
      rwa [← h, mul_zero] at this
    ext x
    have h3 := h2 (-x)
    rw [map_neg] at h3
    simpa using le_antisymm (h2 x) (by linarith)
  have p₁ := hpos l₁ h₁ hs₁
  have p₂ := hpos l₂ h₂ hs₂
  have hle : ∀ l : E →L[ℝ] ℝ, 0 < l v → (∀ x ∈ K, l x ≤ l v) →
      ∀ x, ((l v)⁻¹ • l) x ≤ gauge K x := by
    intro l hl hs x
    rw [_root_.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hl, mul_comm]
    exact le_gauge_mul h0 l _ hs x
  have g₁ := hle l₁ p₁ hs₁
  have g₂ := hle l₂ p₂ hs₂
  have e₁ : ((l₁ v)⁻¹ • l₁) v = 1 := by simp [p₁.ne']
  have e₂ : ((l₂ v)⁻¹ • l₂) v = 1 := by simp [p₂.ne']
  have hx : ∃ x, ((l₁ v)⁻¹ • l₁) x ≠ ((l₂ v)⁻¹ • l₂) x := by
    by_contra! h
    apply hne
    ext x
    have := h x
    simp only [_root_.smul_apply, smul_eq_mul] at this
    simp only [mem_ofPred_eq]
    have a₁ : l₁ x = l₁ v ↔ (l₁ v)⁻¹ * l₁ x = 1 := by rw [inv_mul_eq_one₀ p₁.ne', eq_comm]
    have a₂ : l₂ x = l₂ v ↔ (l₂ v)⁻¹ * l₂ x = 1 := by rw [inv_mul_eq_one₀ p₂.ne', eq_comm]
    rw [a₁, a₂, this]
  set m := (l₁ v)⁻¹ • l₁
  set m' := (l₂ v)⁻¹ • l₂
  obtain ⟨x, hx⟩ : ∃ x, m x < m' x := by
    obtain ⟨x, hx⟩ := hx
    rcases hx.lt_or_gt with h | h
    · exact ⟨x, h⟩
    · exact ⟨-x, by simpa using h⟩
  have hgpos : 0 < gauge K x := by
    have hx1 := g₂ x
    have hx2 := g₁ (-x)
    rw [map_neg, gauge_neg (fun y hy ↦ by rw [← hsymm]; simpa using hy)] at hx2
    linarith
  refine ⟨v, (gauge K x)⁻¹ • x, m, m', (gauge_eq_one_iff_mem_frontier hK h0).2 hv, ?_, e₁, e₂,
    g₁, g₂, ?_⟩
  · rw [gauge_smul_of_nonneg (inv_nonneg.2 hgpos.le), smul_eq_mul, inv_mul_cancel₀ hgpos.ne']
  · simp only [map_smul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left hx (inv_pos.2 hgpos)

/-- A point at which a nonzero functional attains its maximum on `K` is a boundary point. -/
lemma mem_frontier_of_support {K : Set E} {v : E} (hv : v ∈ K) (l : E →L[ℝ] ℝ) (hl : l ≠ 0)
    (hs : ∀ x ∈ K, l x ≤ l v) : v ∈ frontier K := by
  refine ⟨subset_closure hv, fun hi ↦ hl ?_⟩
  have : IsLocalMax l v := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hi] with x hx using hs x hx
  exact this.hasFDerivAt_eq_zero l.hasFDerivAt

end Geometry

/-! ## Homogeneous polynomials -/

lemma sum_exponents {d n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    {m : Fin d →₀ ℕ} (hm : m ∈ h.support) : ∑ i, m i = n := by
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact hh (MvPolynomial.mem_support_iff.1 hm)

lemma eval_smul_homogeneous {d n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (r : ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval (r • x) h = r ^ n * MvPolynomial.eval x h := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : ∑ i, m i = n := sum_exponents hh hm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hd]
  ring

/-- The restriction of a homogeneous polynomial to the line `t ↦ v + t w`. -/
lemma exists_line_restriction {d n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (v w : Fin d → ℝ) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
      ∀ t : ℝ, P.eval t = MvPolynomial.eval (v + t • w) h := by
  refine ⟨∑ m ∈ h.support, C (h.coeff m) * ∏ i, (C (w i) * X + C (v i)) ^ m i, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    have hd : ∑ i, m i = n := sum_exponents hh hm
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    rw [← hd]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine natDegree_pow_le.trans ?_
    calc _ ≤ m i * 1 := Nat.mul_le_mul le_rfl natDegree_linear_le
      _ = m i := mul_one _
  · intro t
    rw [MvPolynomial.eval_eq', eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [eval_mul, eval_C, eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- One homogeneous polynomial of even degree, close to `1` on the boundary. -/
lemma even_degree_bound {d : ℕ} (K : Set (Fin d → ℝ)) (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hint : (interior K).Nonempty) (hsymm : -K = K) (hcorner : HasCorner K) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ h : MvPolynomial (Fin d) ℝ, h.IsHomogeneous N →
      ∀ ε : ℝ, (∀ x ∈ frontier K, |1 - MvPolynomial.eval x h| ≤ ε) →
        c / (1 + Real.log N) ≤ ε := by
  have h0 := mem_nhds_zero_of_symmetric hK hint hsymm
  have habs : Absorbent ℝ K := absorbent_nhds_zero h0
  obtain ⟨v, w, l, l', hv, hw, hlv, hlv', hl, hl', hlt⟩ :=
    exists_corner_direction hK h0 hsymm hcorner
  obtain ⟨c, hc, H⟩ := one_variable_bound (l' w - l w) (by linarith)
  refine ⟨c, hc, fun N hN h hh ε hε ↦ ?_⟩
  obtain ⟨P, hPdeg, hP⟩ := exists_line_restriction hh v w
  have hneg : ∀ y, gauge K (-y) = gauge K y := gauge_neg fun y hy ↦ by
    rw [← hsymm]; simpa using hy
  refine H N hN P hPdeg (fun t ↦ gauge K (v + t • w)) ε (fun t ↦ gauge_nonneg _) ?_ ?_ ?_
  · intro t
    have h1 := gauge_add_le hK habs v (t • w)
    have h2 := gauge_add_le hK habs (v + t • w) (-(t • w))
    rw [hneg, gauge_abs_smul hsymm, hw, mul_one] at h2
    rw [add_neg_cancel_right, hv] at h2
    rw [gauge_abs_smul hsymm, hw, hv, mul_one] at h1
    rw [abs_le]; constructor <;> linarith
  · intro t ht0 ht1
    have a1 : l' w ≤ 1 := hw ▸ hl' w
    have a2 : l w ≤ 1 := hw ▸ hl w
    have a3 : -l' w ≤ 1 := by have := hl' (-w); rwa [map_neg, hneg, hw] at this
    have a4 : -l w ≤ 1 := by have := hl (-w); rwa [map_neg, hneg, hw] at this
    have b1 : 1 + t * l' w ≤ gauge K (v + t • w) := by
      have := hl' (v + t • w)
      rwa [map_add, map_smul, hlv', smul_eq_mul] at this
    have b2 : 1 + -t * l w ≤ gauge K (v + -t • w) := by
      have := hl (v + -t • w)
      rwa [map_add, map_smul, hlv, smul_eq_mul] at this
    have c1 : -1 ≤ t * l' w := by nlinarith
    have c2 : -1 ≤ -t * l w := by nlinarith
    have d1 := (one_add_mul_le_pow (by linarith) N).trans
      (pow_le_pow_left₀ (by linarith) b1 N)
    have d2 := (one_add_mul_le_pow (by linarith) N).trans
      (pow_le_pow_left₀ (by linarith) b2 N)
    linarith
  · intro t
    rw [hP]
    set x := v + t • w
    rcases (gauge_nonneg (s := K) x).eq_or_lt with hx | hx
    · have hx0 : x = 0 := (gauge_eq_zero habs (hcomp.isVonNBounded ℝ)).1 hx.symm
      have e := eval_smul_homogeneous hh 0 (0 : Fin d → ℝ)
      rw [smul_zero, zero_pow (by omega), zero_mul] at e
      rw [hx0, gauge_zero, e, zero_pow (by omega)]
      simp
    · have hy : (gauge K x)⁻¹ • x ∈ frontier K := by
        rw [← gauge_eq_one_iff_mem_frontier hK h0, gauge_smul_of_nonneg (inv_nonneg.2 hx.le),
          smul_eq_mul, inv_mul_cancel₀ hx.ne']
      have e : x = gauge K x • ((gauge K x)⁻¹ • x) := by rw [smul_inv_smul₀ hx.ne']
      have h1 := hε _ hy
      have h2 : MvPolynomial.eval x h =
          gauge K x ^ N * MvPolynomial.eval ((gauge K x)⁻¹ • x) h := by
        rw [← eval_smul_homogeneous hh, ← e]
      rw [h2]
      calc _ = |gauge K x ^ N * -(1 - MvPolynomial.eval ((gauge K x)⁻¹ • x) h)| := by
            congr 1; ring
        _ = gauge K x ^ N * |1 - MvPolynomial.eval ((gauge K x)⁻¹ • x) h| := by
            rw [abs_mul, abs_neg, abs_of_pos (pow_pos hx N)]
        _ ≤ gauge K x ^ N * ε := by gcongr
        _ = _ := mul_comm _ _

/-- The lower bound for every number `ε` that bounds the error at each boundary point. -/
theorem pointwise_lower_bound {d : ℕ} (K : Set (Fin d → ℝ)) (hK : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hcorner : HasCorner K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ g h : MvPolynomial (Fin d) ℝ,
      g.IsHomogeneous n → h.IsHomogeneous (n + 1) → ∀ ε : ℝ,
        (∀ x ∈ frontier K, |1 - MvPolynomial.eval x g - MvPolynomial.eval x h| ≤ ε) →
        c / Real.log n ≤ ε := by
  obtain ⟨c, hc, H⟩ := even_degree_bound K hK hcomp hint hsymm hcorner
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c / (1 / Real.log 2 + 2), by positivity, fun n hn g h hg hh ε hε ↦ ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hlogn0 : 0 < Real.log n := hlog2.trans_le hlogn
  have hfrneg : ∀ x ∈ frontier K, -x ∈ frontier K := by
    intro x hx
    have h1 := (Homeomorph.neg (Fin d → ℝ)).preimage_frontier K
    have e : (Homeomorph.neg (Fin d → ℝ)) ⁻¹' K = K := hsymm
    rw [e] at h1
    rw [← h1] at hx
    exact hx
  have hevalneg : ∀ {m : ℕ} {q : MvPolynomial (Fin d) ℝ}, q.IsHomogeneous m → ∀ x,
      MvPolynomial.eval (-x) q = (-1) ^ m * MvPolynomial.eval x q := by
    intro m q hq x
    rw [← eval_smul_homogeneous hq, neg_one_smul]
  have key : ∀ N : ℕ, 1 ≤ N → N ≤ n + 1 → c / (1 + Real.log N) ≤ ε →
      c / (1 / Real.log 2 + 2) / Real.log n ≤ ε := by
    intro N hN1 hN2 hN
    refine le_trans ?_ hN
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN2' : (N : ℝ) ≤ n + 1 := by exact_mod_cast hN2
    have h1 : Real.log N ≤ 2 * Real.log n := by
      calc Real.log N ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = _ := by rw [Real.log_pow]; norm_num
    have h2 : 1 ≤ 1 / Real.log 2 * Real.log n := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2]; exact hlogn
    have h3 := Real.log_nonneg hN1'
    rw [div_div]
    gcongr
    linarith
  rcases Nat.even_or_odd n with hev | hodd
  · refine key n (by omega) (by omega) (H n (by omega) g hg ε fun x hx ↦ ?_)
    have h1 := abs_le.1 (hε x hx)
    have h2 := abs_le.1 (hε (-x) (hfrneg x hx))
    rw [hevalneg hg, hevalneg hh, hev.neg_one_pow, hev.add_one.neg_one_pow] at h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · refine key (n + 1) (by omega) le_rfl (H (n + 1) (by omega) h hh ε fun x hx ↦ ?_)
    have h1 := abs_le.1 (hε x hx)
    have h2 := abs_le.1 (hε (-x) (hfrneg x hx))
    rw [hevalneg hg, hevalneg hh, hodd.neg_one_pow, hodd.add_one.neg_one_pow] at h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The main theorems -/

/-- The uniform norm of `1 - g - h` on the set `S`. -/
noncomputable def uniformError {d : ℕ} (S : Set (Fin d → ℝ)) (g h : MvPolynomial (Fin d) ℝ) : ℝ :=
  ⨆ x : S, |1 - MvPolynomial.eval (x : Fin d → ℝ) g - MvPolynomial.eval (x : Fin d → ℝ) h|

lemma le_uniformError {d : ℕ} {S : Set (Fin d → ℝ)} (hS : IsCompact S)
    (g h : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (hx : x ∈ S) :
    |1 - MvPolynomial.eval x g - MvPolynomial.eval x h| ≤ uniformError S g h := by
  have hcont : Continuous fun x : Fin d → ℝ ↦
      |1 - MvPolynomial.eval x g - MvPolynomial.eval x h| :=
    ((continuous_const.sub (MvPolynomial.continuous_eval g)).sub
      (MvPolynomial.continuous_eval h)).abs
  have hb : BddAbove (range fun x : S ↦
      |1 - MvPolynomial.eval (x : Fin d → ℝ) g - MvPolynomial.eval (x : Fin d → ℝ) h|) := by
    have := (hS.image hcont).bddAbove
    rwa [image_eq_range] at this
  exact le_ciSup hb ⟨x, hx⟩

/-- **Main theorem.** Let `K = -K` be a convex body in `ℝ ^ d` with a boundary point that has more
than one supporting hyperplane. Then the error of approximating `1` on the boundary of `K` by
`g + h`, with `g` and `h` homogeneous of degrees `n` and `n + 1`, is at least `c / log n`, where
`c > 0` depends only on `K`. -/
theorem log_lower_bound {d : ℕ} (K : Set (Fin d → ℝ)) (hK : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hcorner : HasCorner K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ g h : MvPolynomial (Fin d) ℝ,
      g.IsHomogeneous n → h.IsHomogeneous (n + 1) →
        c / Real.log n ≤ uniformError (frontier K) g h := by
  obtain ⟨c, hc, H⟩ := pointwise_lower_bound K hK hcomp hint hsymm hcorner
  have hfr : IsCompact (frontier K) :=
    hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset
  exact ⟨c, hc, fun n hn g h hg hh ↦ H n hn g h hg hh _ (le_uniformError hfr g h)⟩

/-- A convex polytope with nonempty interior in dimension at least two has a corner. -/
theorem polytope_hasCorner {d : ℕ} (hd : 2 ≤ d) (s : Set (Fin d → ℝ)) (hs : s.Finite)
    (hint : (interior (convexHull ℝ s)).Nonempty) : HasCorner (convexHull ℝ s) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := (hs.isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty
    (hint.mono interior_subset)
  have hvs : v ∈ s := extremePoints_convexHull_subset hv
  have hvT : v ∉ convexHull ℝ (s \ {v}) := by
    have h1 := ((convex_convexHull ℝ s).mem_extremePoints_iff_convex_sdiff.1 hv).2
    have h2 : convexHull ℝ (s \ {v}) ⊆ convexHull ℝ s \ {v} :=
      convexHull_min (sdiff_subset_sdiff_left (subset_convexHull ℝ s)) h1
    exact fun h ↦ (h2 h).2 rfl
  obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (s \ {v}))
    (hs.sdiff.isCompact_convexHull (𝕜 := ℝ)).isClosed hvT
  have hlt : ∀ x ∈ s \ {v}, l x < l v := fun x hx ↦ (hl x (subset_convexHull ℝ _ hx)).trans hu
  have hsupp : ∀ m : (Fin d → ℝ) →L[ℝ] ℝ, (∀ x ∈ s \ {v}, m x < m v) →
      ∀ x ∈ convexHull ℝ s, m x ≤ m v := by
    intro m hm
    refine convexHull_min (t := {x | m x ≤ m v}) (fun x hx ↦ ?_)
      (convex_halfSpace_le m.toLinearMap.isLinear _)
    by_cases h : x = v
    · simp [h]
    · exact (hm x ⟨hx, h⟩).le
  have hl0 : l ≠ 0 := by
    rintro rfl
    have h1 : s ⊆ {v} := fun x hx ↦ by
      by_contra h
      exact absurd (hlt x ⟨hx, h⟩) (by simp)
    have h2 : convexHull ℝ s ⊆ {v} := convexHull_min h1 (convex_singleton v)
    have h3 := hint.mono (interior_mono h2)
    rw [interior_singleton] at h3
    exact h3.ne_empty rfl
  obtain ⟨w, hw, hw0⟩ : ∃ w : Fin d → ℝ, l w = 0 ∧ w ≠ 0 := by
    have : LinearMap.ker l.toLinearMap ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simp; omega
    obtain ⟨w, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨w, by simpa using h1, h2⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw0
  set m : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k with hm
  have hev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ s \ {v}, (l + δ • m) x < (l + δ • m) v := by
    rw [hs.sdiff.eventually_all]
    intro x hx
    have h1 : Continuous fun δ : ℝ ↦ (l + δ • m) x := by
      simp only [_root_.add_apply, _root_.smul_apply]; fun_prop
    have h2 : Continuous fun δ : ℝ ↦ (l + δ • m) v := by
      simp only [_root_.add_apply, _root_.smul_apply]; fun_prop
    exact h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hlt x hx)
  obtain ⟨δ, hδ, hδ0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hδ0' : 0 < δ := hδ0
  have hw' : (l + δ • m) w ≠ 0 := by
    have : (l + δ • m) w = δ * w k := by simp [hw, hm]
    rw [this]
    exact mul_ne_zero hδ0'.ne' hk
  refine ⟨v, mem_frontier_of_support (subset_convexHull ℝ s hvs) l hl0 (hsupp l hlt),
    _, _, ?_, ⟨l, hl0, hsupp l hlt, rfl⟩,
    ⟨l + δ • m, fun h ↦ hw' (by rw [h]; rfl), hsupp _ hδ, rfl⟩⟩
  intro h
  have h1 : v + w ∈ {x | l x = l v} := by simp [hw]
  rw [h, mem_ofPred_eq, map_add] at h1
  exact hw' (by linarith)

/-- **Problem 4 of Kroó's survey.** The bound for every polytope `K = -K` with nonempty interior in
dimension `d ≥ 2`. A polytope is the convex hull of a finite set. -/
theorem kroo_problem_four {d : ℕ} (hd : 2 ≤ d) (s : Set (Fin d → ℝ)) (hs : s.Finite)
    (hint : (interior (convexHull ℝ s)).Nonempty) (hsymm : -convexHull ℝ s = convexHull ℝ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ g h : MvPolynomial (Fin d) ℝ,
      g.IsHomogeneous n → h.IsHomogeneous (n + 1) →
        c / Real.log n ≤ uniformError (frontier (convexHull ℝ s)) g h :=
  log_lower_bound _ (convex_convexHull ℝ s) (hs.isCompact_convexHull (𝕜 := ℝ)) hint hsymm
    (polytope_hasCorner hd s hs hint)

/-- **Problem 3 of Kroó's survey.** The bound on the boundary `|x| + |y| = 1` of the square. -/
theorem kroo_problem_three : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ g h : MvPolynomial (Fin 2) ℝ, g.IsHomogeneous n → h.IsHomogeneous (n + 1) →
      c / Real.log n ≤ uniformError {x : Fin 2 → ℝ | |x 0| + |x 1| = 1} g h := by
  set K : Set (Fin 2 → ℝ) := {x | |x 0| + |x 1| ≤ 1} with hKdef
  have hcont : Continuous fun x : Fin 2 → ℝ ↦ |x 0| + |x 1| := by fun_prop
  have hbound : ∀ S : Set (Fin 2 → ℝ), IsClosed S → S ⊆ K → IsCompact S := by
    intro S hS hSK
    refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hS fun x hx ↦ ?_
    have hx' : |x 0| + |x 1| ≤ 1 := hSK hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have hx' : |x 0| + |x 1| ≤ 1 := hx
    have hy' : |y 0| + |y 1| ≤ 1 := hy
    have h1 : ∀ i, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
      intro i
      refine (abs_add_le _ _).trans ?_
      simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    change |(a • x + b • y) 0| + |(a • x + b • y) 1| ≤ 1
    nlinarith [h1 0, h1 1]
  have hint : (interior K).Nonempty := by
    refine ⟨0, interior_maximal (s := K) (t := {x | |x 0| + |x 1| < 1}) (fun x hx ↦ ?_)
      (isOpen_lt hcont continuous_const) (by simp)⟩
    exact le_of_lt (α := ℝ) hx
  have hsymm : -K = K := by ext x; simp [hKdef]
  have hcorner : HasCorner K := by
    let π : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
    set l₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := π 0 + π 1
    set l₂ : (Fin 2 → ℝ) →L[ℝ] ℝ := π 0 - π 1
    have h₁ : ∀ x, l₁ x = x 0 + x 1 := fun x ↦ rfl
    have h₂ : ∀ x, l₂ x = x 0 - x 1 := fun x ↦ rfl
    have s₁ : ∀ x ∈ K, l₁ x ≤ l₁ ![1, 0] := fun x hx ↦ by
      have hx' : |x 0| + |x 1| ≤ 1 := hx
      rw [h₁, h₁]; simp; linarith [le_abs_self (x 0), le_abs_self (x 1)]
    have s₂ : ∀ x ∈ K, l₂ x ≤ l₂ ![1, 0] := fun x hx ↦ by
      have hx' : |x 0| + |x 1| ≤ 1 := hx
      rw [h₂, h₂]; simp; linarith [le_abs_self (x 0), neg_abs_le (x 1)]
    have n₁ : l₁ ≠ 0 := fun h ↦ by simpa [h₁] using DFunLike.congr_fun h ![1, 0]
    have n₂ : l₂ ≠ 0 := fun h ↦ by simpa [h₂] using DFunLike.congr_fun h ![1, 0]
    refine ⟨![1, 0], mem_frontier_of_support (by simp [hKdef]) l₁ n₁ s₁, _, _, ?_,
      ⟨l₁, n₁, s₁, rfl⟩, ⟨l₂, n₂, s₂, rfl⟩⟩
    intro h
    have h3 : (![0, 1] : Fin 2 → ℝ) ∈ {x | l₁ x = l₁ ![1, 0]} := by simp [h₁]
    rw [h] at h3
    norm_num [h₂] at h3
  obtain ⟨c, hc, H⟩ := pointwise_lower_bound K hconv
    (hbound K (isClosed_le hcont continuous_const) subset_rfl) hint hsymm hcorner
  refine ⟨c, hc, fun n hn g h hg hh ↦ H n hn g h hg hh _ fun x hx ↦ ?_⟩
  exact le_uniformError (hbound _ (isClosed_eq hcont continuous_const) fun y hy ↦ le_of_eq hy) g h x
    (frontier_le_subset_eq hcont continuous_const hx)

/-- In dimension one no set has a corner, so `log_lower_bound` is vacuous there. -/
theorem not_hasCorner_of_dim_one (K : Set (Fin 1 → ℝ)) : ¬ HasCorner K := by
  rintro ⟨v, -, H₁, H₂, hne, ⟨l, hl, -, rfl⟩, ⟨m, hm, -, rfl⟩⟩
  have key : ∀ l : (Fin 1 → ℝ) →L[ℝ] ℝ, l ≠ 0 → {x | l x = l v} = {v} := by
    intro l hl
    have hx : ∀ x : Fin 1 → ℝ, l x = x 0 * l ![1] := by
      intro x
      have : x = x 0 • ![1] := by
        ext i; rw [Subsingleton.elim i 0, Pi.smul_apply]; exact (mul_one (x 0)).symm
      conv_lhs => rw [this]
      rw [map_smul, smul_eq_mul]
    have h1 : l ![1] ≠ 0 := by
      intro h
      exact hl (ContinuousLinearMap.ext fun x ↦ by rw [hx x, h, mul_zero]; rfl)
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    rw [hx x, hx v] at h
    ext i; fin_cases i
    exact mul_right_cancel₀ h1 h
  exact hne (by rw [key l hl, key m hm])

/-- The error `c / log n` is reached at a point of the boundary. -/
theorem exists_boundary_point_error {d : ℕ} (K : Set (Fin d → ℝ)) (hK : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) (hsymm : -K = K)
    (hcorner : HasCorner K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ g h : MvPolynomial (Fin d) ℝ,
      g.IsHomogeneous n → h.IsHomogeneous (n + 1) → ∃ x ∈ frontier K,
        c / Real.log n ≤ |1 - MvPolynomial.eval x g - MvPolynomial.eval x h| := by
  obtain ⟨c, hc, H⟩ := pointwise_lower_bound K hK hcomp hint hsymm hcorner
  obtain ⟨v, hv, -⟩ := hcorner
  refine ⟨c, hc, fun n hn g h hg hh ↦ ?_⟩
  have hfr : IsCompact (frontier K) :=
    hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset
  have hcont : Continuous fun x : Fin d → ℝ ↦
      |1 - MvPolynomial.eval x g - MvPolynomial.eval x h| :=
    ((continuous_const.sub (MvPolynomial.continuous_eval g)).sub
      (MvPolynomial.continuous_eval h)).abs
  obtain ⟨x, hx, hmax⟩ := hfr.exists_isMaxOn ⟨v, hv⟩ hcont.continuousOn
  exact ⟨x, hx, H n hn g h hg hh _ fun y hy ↦ hmax hy⟩

end KrooCornerLowerBound
