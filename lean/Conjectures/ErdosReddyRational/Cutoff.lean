import Conjectures.ErdosReddyRational.LocalApprox
import Conjectures.ErdosReddyRational.Bernstein
import Conjectures.ErdosReddyRational.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The smooth cutoff

Taylor tails of an entire function on the ray, and the cutoffs `chi` and `psi` of Section 5 with
the telescoping sum behind (15).
-/

open Set MeasureTheory Polynomial Finset Filter
open scoped ContDiff Topology

namespace ErdosReddyRational

/-- Real parts commute with derivatives along the real line. -/
lemma iteratedDeriv_re {G : ℂ → ℂ} (hG : Differentiable ℂ G) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => (G t).re) x = (iteratedDeriv n G x).re := by
  induction n generalizing G x with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun t : ℝ => (G t).re) = fun t : ℝ => (deriv G t).re :=
      funext fun t => (hG t).hasDerivAt.real_of_complex.deriv
    have hG' : Differentiable ℂ (deriv G) := fun z => (hG.analyticAt z).deriv.differentiableAt
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd]
    exact ih hG' x

lemma contDiff_re {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ContDiff ℝ ∞ (fun t : ℝ => (G t).re) := by
  have h : ContDiff ℂ ∞ G := hG.contDiff
  exact Complex.reCLM.contDiff.comp ((h.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

/-- The Taylor coefficients of an entire function bounded on a circle, and the tail bound. -/
lemma taylor_tail {G : ℂ → ℂ} (hG : Differentiable ℂ G) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖G z‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ j, ‖a j‖ ≤ M / r ^ j) ∧ ∀ (m : ℕ) (z : ℂ), ‖z‖ ≤ r / 4 →
      ‖G z - ∑ j ∈ range (m + 1), a j * z ^ j‖ ≤ M * (1 / 4) ^ m := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM r (by simp [abs_of_pos hr]))
  set a : ℕ → ℂ := fun j => (j.factorial : ℂ)⁻¹ * iteratedDeriv j G 0 with ha
  have hcoef : ∀ j, ‖a j‖ ≤ M / r ^ j := by
    intro j
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
      hG.diffContOnCl (c := 0) (C := M) (fun z hz => hM z (by simpa using hz))
    have hf : (0 : ℝ) < j.factorial := Nat.cast_pos.2 j.factorial_pos
    rw [ha]
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hf, ← mul_div_assoc]
    exact h
  refine ⟨a, hcoef, fun m z hz => ?_⟩
  have hs : HasSum (fun j => a j * z ^ j) (G z) := by
    have h := Complex.hasSum_taylorSeries_of_entire hG 0 z
    refine h.congr_fun fun j => ?_
    simp only [ha, sub_zero, smul_eq_mul]
    ring
  have htail := (hasSum_nat_add_iff' (m + 1)).2 hs
  have hg : HasSum (fun j => M * (1 / 4) ^ (m + 1) * (1 / 4 : ℝ) ^ j)
      (M * (1 / 4) ^ (m + 1) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb : ∀ j, ‖a (j + (m + 1)) * z ^ (j + (m + 1))‖
      ≤ M * (1 / 4) ^ (m + 1) * (1 / 4) ^ j := by
    intro j
    rw [norm_mul, norm_pow, mul_assoc, ← pow_add, add_comm (m + 1)]
    set i := j + (m + 1)
    refine (mul_le_mul (hcoef i) (pow_le_pow_left₀ (norm_nonneg _) hz i)
      (pow_nonneg (norm_nonneg _) _) (div_nonneg hM0 (pow_nonneg hr.le _))).trans (le_of_eq ?_)
    rw [div_pow, div_pow, one_pow]
    have := (pow_pos hr i).ne'
    field_simp
  have h := tsum_of_norm_bounded hg hb
  rw [htail.tsum_eq] at h
  refine h.trans ?_
  rw [pow_succ]
  have : 0 ≤ M * (1 / 4) ^ m := mul_nonneg hM0 (by positivity)
  nlinarith

/-- The real polynomial formed by the real parts of the coefficients. -/
noncomputable def truncPoly (a : ℕ → ℂ) (m : ℕ) : ℝ[X] :=
  ∑ j ∈ range (m + 1), C (a j).re * X ^ j

lemma natDegree_truncPoly_le (a : ℕ → ℂ) (m : ℕ) : (truncPoly a m).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

/-- The complex polynomial with the same real parts on the real line. -/
lemma re_sub_truncPoly (G : ℂ → ℂ) (a : ℕ → ℂ) (m : ℕ) (x : ℝ) :
    (G x - ∑ j ∈ range (m + 1), a j * (x : ℂ) ^ j).re = (G x).re - (truncPoly a m).eval x := by
  rw [Complex.sub_re, Complex.re_sum, truncPoly, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, eval_mul, eval_C, eval_pow, eval_X]

/-- The cutoff `χ`, equal to `0` left of `1/2` and to `1` right of `3/4`. -/
noncomputable def chi (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 2)

/-- The dyadic partition function `ψ`. -/
noncomputable def psi (s : ℝ) : ℝ := chi s - chi (s / 2)

lemma chi_of_le {s : ℝ} (h : s ≤ 1 / 2) : chi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma chi_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : chi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma psi_of_le {s : ℝ} (h : s ≤ 1 / 2) : psi s = 0 := by
  rw [psi, chi_of_le h, chi_of_le (by linarith), sub_zero]

lemma psi_of_ge {s : ℝ} (h : 3 / 2 ≤ s) : psi s = 0 := by
  rw [psi, chi_of_ge (by linarith), chi_of_ge (by linarith), sub_self]

lemma contDiff_chi : ContDiff ℝ ∞ chi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma contDiff_psi : ContDiff ℝ ∞ psi :=
  contDiff_chi.sub (contDiff_chi.comp (contDiff_id.div_const _))

lemma iteratedDeriv_psi_eq_zero {s : ℝ} (h : s < 1 / 2 ∨ 3 / 2 < s) (i : ℕ) :
    iteratedDeriv i psi s = 0 := by
  have h0 : psi =ᶠ[𝓝 s] fun _ => 0 := by
    rcases h with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy using psi_of_le (le_of_lt hy)
    · filter_upwards [Ioi_mem_nhds h] with y hy using psi_of_ge (le_of_lt hy)
  rw [h0.iteratedDeriv_eq i, iteratedDeriv_const]
  simp

lemma exists_psi_bound (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |iteratedDeriv i psi s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (continuous_iteratedDeriv' contDiff_psi i).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun s => ?_⟩
  by_cases h : s ∈ Icc (1 / 2 : ℝ) (3 / 2)
  · exact (hB s h).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    rw [iteratedDeriv_psi_eq_zero h, abs_zero]
    exact le_max_right _ _

/-- Telescoping of the dyadic partition. -/
lemma sum_psi (x R : ℝ) (J : ℕ) :
    ∑ j ∈ range J, psi (x / (2 ^ j * R)) = chi (x / R) - chi (x / (2 ^ J * R)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have e : x / (2 ^ J * R) / 2 = x / (2 ^ (J + 1) * R) := by
      rw [div_div]; ring_nf
    rw [Finset.sum_range_succ, ih, psi, e]
    ring

end ErdosReddyRational
