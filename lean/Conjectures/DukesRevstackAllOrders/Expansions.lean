import Conjectures.DukesRevstackLogistic
import Conjectures.RossiPermutohedronNearSeries
import Conjectures.RossiPermutohedronNearestPoles
import Conjectures.RossiPermutohedronReflection
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! Expansions of the signed logistic derivatives `S_m`.

The Eulerian polynomials used for Dukes's formula and for Rossi's
permutohedron conjecture satisfy the same recurrence, so the geometric series,
the expansion over the odd imaginary poles and the reflection proved in the
`RossiPermutohedron` modules apply to `S_m`. The pole expansion is extended
here to `t = 0` by continuity. -/

open Polynomial Complex
open scoped Nat

namespace DukesRevstackAllOrders

open DukesRevstack RossiPermutohedron

/-- `S_m`, the `m`-th derivative of the logistic function with the sign `(-1)^m`. -/
noncomputable abbrev S (m : ℕ) (t : ℝ) : ℝ := signedLogisticDerivative m t

theorem eulerian_eq_rec (n : ℕ) : (eulerian (R := ℝ) n) = eulerianRec n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerian_succ, ih]; rfl

theorem S_eq_rational (m : ℕ) (t : ℝ) :
    S m t = -(rationalEulerian m (-(Real.exp (-t) : ℂ))).re := by
  rw [rationalEulerian_negExp_cast, Complex.ofReal_re]
  unfold S signedLogisticDerivative negativeExp
  rw [eulerian_eq_rec]
  simp only [neg_neg, sub_neg_eq_add]
  ring

theorem S_continuous (m : ℕ) : Continuous (S m) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_signedLogisticDerivative m t).continuousAt

/-- Reflection: `S_m(-t) = (-1)^(m-1) S_m(t)` for `m ≥ 1`. -/
theorem S_neg (m : ℕ) (t : ℝ) : S (m + 1) (-t) = (-1) ^ m * S (m + 1) t := by
  have h0 : (-(Real.exp (-t) : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have h1 : (-(Real.exp (-t) : ℂ)) ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    change -Real.exp (-t) = 1 at hr
    linarith [Real.exp_pos (-t)]
  have h := rationalEulerian_inversion_succ m h0 h1
  rw [negativeExp_inv] at h
  rw [S_eq_rational, S_eq_rational, neg_neg, h]
  have hc : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  ring

/-- The alternating exponential series for `t > 0` and `m ≥ 1`. -/
theorem S_series (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    S m t = ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * nearTerm m t k := by
  let q : ℂ := -(Real.exp (-t) : ℂ)
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hs : Summable fun k : ℕ => eulerianGeometricTerm m k q :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℂ) ^ m * q ^ k) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one m hq)
  have hsum : Summable fun k : ℕ => (-1 : ℝ) ^ (k + 1) * nearTerm m t k :=
    Summable.of_norm_bounded (nearTerm_summable m ht) fun k => by
      have : 0 ≤ nearTerm m t k := by unfold nearTerm; positivity
      simp [abs_of_nonneg this]
  rw [hsum.tsum_eq_zero_add]
  have h0 : nearTerm m t 0 = 0 := by
    simp [nearTerm, show m ≠ 0 by omega]
  rw [h0, mul_zero, zero_add, S_eq_rational, rationalEulerian_geometric m hq,
    Complex.re_tsum hs, ← tsum_neg]
  refine tsum_congr fun k => ?_
  rw [signed_geometric_term]
  ring

/-! ### The pole expansion -/

theorem oddPole_norm_pos (t : ℝ) (k : ℤ) : 0 < ‖oddPole t k‖ := by
  apply norm_pos_iff.mpr
  intro h
  have h1 := oddPole_normSq t k
  rw [h, map_zero] at h1
  have h2 : (2 * (k : ℝ) + 1) * Real.pi ≠ 0 := by
    refine mul_ne_zero ?_ Real.pi_ne_zero
    exact_mod_cast (show (2 * k + 1 : ℤ) ≠ 0 by omega)
  nlinarith [sq_nonneg t, sq_pos_of_ne_zero h2]

theorem oddPole_normSq_nat (t : ℝ) (k : ℕ) :
    ‖oddPole t (k : ℤ)‖ ^ 2 = t ^ 2 + ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 := by
  rw [Complex.sq_norm, oddPole_normSq]
  push_cast
  rfl

theorem summable_inv_sq : Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) 1).mpr
    (Real.summable_nat_pow_inv.mpr (by norm_num))
  simpa using h

/-- `w_k^j`, where `w_k` is the reciprocal of the `k`-th odd pole seen from `t`. -/
noncomputable def poleW (j : ℕ) (t : ℝ) (k : ℕ) : ℂ := ((oddPole t (k : ℤ))⁻¹) ^ j

theorem poleW_norm (j : ℕ) (t : ℝ) (k : ℕ) :
    ‖poleW j t k‖ = (‖oddPole t (k : ℤ)‖⁻¹) ^ j := by
  simp [poleW]

theorem inv_oddPole_le (t : ℝ) (k : ℕ) : ‖oddPole t (k : ℤ)‖⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine inv_anti₀ hk ?_
  refine (sq_le_sq₀ hk.le (norm_nonneg _)).mp ?_
  rw [oddPole_normSq_nat]
  have h1 : (k : ℝ) + 1 ≤ (2 * (k : ℝ) + 1) * Real.pi := by
    nlinarith [Real.pi_gt_three, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  nlinarith [sq_nonneg t, pow_le_pow_left₀ hk.le h1 2]

theorem poleW_norm_le {j : ℕ} (hj : 2 ≤ j) (t : ℝ) (k : ℕ) :
    ‖poleW j t k‖ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have h0 : 0 ≤ ‖oddPole t (k : ℤ)‖⁻¹ := by positivity
  have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [poleW_norm, ← inv_pow]
  exact (pow_le_pow_of_le_one h0 ((inv_oddPole_le t k).trans h1) hj).trans
    (pow_le_pow_left₀ h0 (inv_oddPole_le t k) 2)

theorem poleW_summable {j : ℕ} (hj : 2 ≤ j) (t : ℝ) : Summable (poleW j t) :=
  Summable.of_norm_bounded summable_inv_sq (poleW_norm_le hj t)

theorem poleW_continuous (j k : ℕ) : Continuous fun t => poleW j t k := by
  unfold poleW
  refine Continuous.pow (Continuous.inv₀ ?_ fun t => norm_pos_iff.mp (oddPole_norm_pos t k)) j
  unfold oddPole
  fun_prop

theorem S_poles_pos (m : ℕ) {t : ℝ} (ht : 0 < t) :
    S (m + 1) t = -2 * ((m + 1)! : ℝ) * ∑' k : ℕ, (poleW (m + 2) t k).re := by
  have hs := poleW_summable (show 2 ≤ m + 2 by omega) t
  let f : ℤ → ℂ := fun k => 1 / (oddPole t k) ^ (m + 2)
  have h1 : (fun k : ℕ => f k) = poleW (m + 2) t := by
    funext k; simp [f, poleW]
  have h2 : (fun k : ℕ => f (-((k : ℤ) + 1))) = fun k => star (poleW (m + 2) t k) := by
    funext k
    have h : -((k : ℤ) + 1) = -(k : ℤ) - 1 := by ring
    simp only [f, h, oddPole_conj]
    simp [poleW]
  have hf : HasSum f ((∑' k, poleW (m + 2) t k) + star (∑' k, poleW (m + 2) t k)) := by
    apply HasSum.of_nat_of_neg_add_one
    · rw [h1]; exact hs.hasSum
    · rw [h2]; exact hs.hasSum.star
  have hr := rationalEulerian_odd_poles m ht
  rw [cotQ_at_point, show (∑' k : ℤ, 1 / (oddPole t k) ^ (m + 2)) = _ from hf.tsum_eq] at hr
  rw [S_eq_rational, hr, ← Complex.re_tsum hs]
  have hc : (((m + 1)! : ℕ) : ℂ) = (((m + 1)! : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- The expansion over the odd poles, for every order at least one and every `t ≥ 0`. -/
theorem S_poles (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    S (m + 1) t = -2 * ((m + 1)! : ℝ) * ∑' k : ℕ, (poleW (m + 2) t k).re := by
  have hc : Continuous fun t : ℝ => ∑' k : ℕ, (poleW (m + 2) t k).re :=
    continuous_tsum (fun k => Complex.continuous_re.comp (poleW_continuous _ k)) summable_inv_sq
      fun k t => (Complex.abs_re_le_norm _).trans (poleW_norm_le (by omega) t k)
  have h : Set.EqOn (S (m + 1))
      (fun t => -2 * ((m + 1)! : ℝ) * ∑' k : ℕ, (poleW (m + 2) t k).re) (Set.Ioi 0) :=
    fun t ht => S_poles_pos m ht
  have h2 := h.closure (S_continuous _) (continuous_const.mul hc)
  rw [closure_Ioi] at h2
  exact h2 ht

end DukesRevstackAllOrders
