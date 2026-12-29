import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Cast
import Conjectures.BukhZeroSumSphere.Haar

/-!
# Moments of a coordinate and averages over a perpendicular sphere

The moments of a linear functional under the uniform probability, and the explicit average over the
unit vectors perpendicular to a given one.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_of_bound {f : E → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, ‖x‖ = 1 → |f x| ≤ C) : Integrable f (sph E) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_norm.mono fun x hx => h x hx)

theorem integrable_of_continuous {f : E → ℝ} (hf : Continuous f) : Integrable f (sph E) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact integrable_of_bound hf.measurable C fun x hx => hC x (by simpa using hx)

theorem integral_act (k : O E) (f : E → ℝ) : ∫ x, f (act k x) ∂sph E = ∫ x, f x ∂sph E := by
  let e : E ≃ᵐ E := (Unitary.linearIsometryEquiv k).toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving e (sph E) (sph E) := mp_sph k
  exact h.integral_comp' f

/-- The moments of a coordinate on the unit sphere of an `m`-dimensional space. -/
def mom (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | i + 2 => (i + 1) / (m + i) * mom m i

theorem integral_inner_pow_unit {b b' : E} (hb : ‖b‖ = ‖b'‖) (i : ℕ) :
    ∫ x, ⟪b, x⟫ ^ i ∂sph E = ∫ x, ⟪b', x⟫ ^ i ∂sph E := by
  obtain ⟨k, hk, -⟩ := exists_act_eq hb
  rw [← integral_act k fun x => ⟪b', x⟫ ^ i]
  simp [← hk, inner_act]

theorem integral_inner_pow_odd (b : E) {i : ℕ} (hi : Odd i) : ∫ x, ⟪b, x⟫ ^ i ∂sph E = 0 := by
  have h := integral_inner_pow_unit (b := -b) (b' := b) (norm_neg b) i
  simp only [inner_neg_left, hi.neg_pow, integral_neg] at h
  linarith

theorem integral_inner_pow_smul (b : E) (i : ℕ) :
    ∫ x, ⟪b, x⟫ ^ i ∂sph E = ‖b‖ ^ i * ∫ x, ⟪pole E, x⟫ ^ i ∂sph E := by
  rw [integral_inner_pow_unit (b' := ‖b‖ • pole E) (by simp [norm_smul, norm_pole]),
    ← integral_const_mul]
  simp [inner_smul_left, mul_pow]

theorem integral_mixed {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) (l : ℕ) :
    (2 * l + 1) * ∫ x, ⟪e, x⟫ ^ (2 * l) * ⟪f, x⟫ ^ 2 ∂sph E = ∫ x, ⟪pole E, x⟫ ^ (2 * l + 2) ∂sph E := by
  set M := ∫ x, ⟪pole E, x⟫ ^ (2 * l + 2) ∂sph E with hM
  let A : ℕ → ℝ := fun k => ∫ x, ⟪e, x⟫ ^ (2 * l + 2 - k) * ⟪f, x⟫ ^ k ∂sph E
  open Polynomial in
  have h : (∑ k ∈ Finset.range (2 * l + 2 + 1), C (((2 * l + 2).choose k : ℝ) * A k) * X ^ k) =
      C M * (1 + X ^ 2) ^ (l + 1) := by
    refine Polynomial.funext fun t => ?_
    have h1 := integral_inner_pow_smul (t • f + e) (2 * l + 2)
    have h2 : ‖t • f + e‖ ^ (2 * l + 2) = (1 + t ^ 2) ^ (l + 1) := by
      rw [show 2 * l + 2 = 2 * (l + 1) by ring, pow_mul, norm_add_sq_real, norm_smul, he, hf,
        inner_smul_left, real_inner_comm, hef]
      simp; ring
    rw [h2, ← hM] at h1
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
    rw [mul_comm M, ← h1]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, add_pow]
    rw [integral_finsetSum _ fun k _ => integrable_of_continuous (by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A]
    rw [mul_right_comm, ← integral_const_mul]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans rfl
    simp only [mul_pow]; ring
  have h3 := congrArg (fun p => Polynomial.coeff p 2) h
  have h4 : ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (l + 1)).coeff 2 = l + 1 := by
    have : (1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ (l + 1) =
        Polynomial.expand ℝ 2 ((1 + Polynomial.X) ^ (l + 1)) := by simp
    rw [this, show (2 : ℕ) = 1 * 2 by norm_num, Polynomial.coeff_expand_mul (by norm_num),
      Polynomial.coeff_one_add_X_pow]
    simp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, h4] at h3
  rw [Finset.sum_eq_single 2 (by intro b _ hb; simp [hb.symm])
    (by intro h; simp at h)] at h3
  have h5 : ((2 * l + 2).choose 2 : ℝ) = (l + 1) * (2 * l + 1) := by
    rw [Nat.cast_choose_two]; push_cast; ring
  simp only [ite_true, mul_one, h5, A, Nat.add_sub_cancel] at h3
  have : (0 : ℝ) < l + 1 := by positivity
  apply mul_left_cancel₀ this.ne'
  linarith

theorem integral_pole_rec (l : ℕ) :
    ∫ x, ⟪pole E, x⟫ ^ (2 * l + 2) ∂sph E =
      (2 * l + 1) / (finrank ℝ E + 2 * l) * ∫ x, ⟪pole E, x⟫ ^ (2 * l) ∂sph E := by
  set M := ∫ x, ⟪pole E, x⟫ ^ (2 * l + 2) ∂sph E with hM
  let b := stdOrthonormalBasis ℝ E
  have hpos : 0 < finrank ℝ E := finrank_pos
  let o : Fin (finrank ℝ E) := ⟨0, hpos⟩
  have h1 : ∫ x, ⟪pole E, x⟫ ^ (2 * l) ∂sph E =
      ∑ k, ∫ x, ⟪b o, x⟫ ^ (2 * l) * ⟪b k, x⟫ ^ 2 ∂sph E := by
    rw [← integral_finsetSum _ fun k _ => integrable_of_continuous (by fun_prop),
      integral_inner_pow_unit (b' := b o) (by rw [norm_pole, b.orthonormal.1])]
    refine integral_congr_ae (ae_norm.mono fun x hx => ?_)
    simp only
    rw [← Finset.mul_sum]
    have := b.sum_sq_norm_inner_right x
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this, hx]; simp
  have h2 : ∀ k, k ≠ o → ∫ x, ⟪b o, x⟫ ^ (2 * l) * ⟪b k, x⟫ ^ 2 ∂sph E = M / (2 * l + 1) :=
    fun k hk => by
      rw [eq_div_iff (by positivity), mul_comm]
      exact integral_mixed (b.orthonormal.1 _) (b.orthonormal.1 _) (b.orthonormal.2 hk.symm) l
  have h3 : ∫ x, ⟪b o, x⟫ ^ (2 * l) * ⟪b o, x⟫ ^ 2 ∂sph E = M := by
    simp only [← pow_add]
    exact integral_inner_pow_unit (by rw [norm_pole, b.orthonormal.1]) _
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), h3,
    Finset.sum_congr rfl fun k hk => h2 k (Finset.ne_of_mem_erase hk)]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hpos]
  have : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hpos
  field_simp
  push_cast; ring

/-- The moments of a linear functional on the uniform sphere. -/
theorem integral_inner_pow (b : E) (i : ℕ) :
    ∫ x, ⟪b, x⟫ ^ i ∂sph E = mom (finrank ℝ E) i * ‖b‖ ^ i := by
  rw [integral_inner_pow_smul, mul_comm]
  congr 1
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [mom]
    | 1 => rw [integral_inner_pow_odd _ odd_one]; rfl
    | i + 2 =>
      rw [mom, ← ih i (by lia)]
      rcases Nat.even_or_odd i with hi | hi
      · obtain ⟨l, rfl⟩ := hi.two_dvd
        rw [integral_pole_rec]
        push_cast; rfl
      · rw [integral_inner_pow_odd _ hi, integral_inner_pow_odd _ (by simpa [parity_simps] using hi),
          mul_zero]

end BukhZeroSumSphere
