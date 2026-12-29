import Conjectures.BukhZeroSumSphere.Scalars

/-!
# Closed forms for the moments and the eigenvalues

The formulas for the moments of a coordinate, for the eigenvalues as expectations of complex powers
and for the eigenvalues in degrees two and four at inner product `1 / 2`.
-/

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

/-- The even moments of a coordinate on the unit sphere of an `m`-dimensional space. -/
theorem mom_even (m l : ℕ) :
    mom m (2 * l) = ∏ i ∈ Finset.range l, ((2 * i + 1 : ℝ) / (m + 2 * i)) := by
  induction l with
  | zero => simp [mom]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, mom, ih, Finset.prod_range_succ]
    push_cast; ring

/-- The eigenvalue is the mean of a power of a complex number. The coordinate is taken on the unit
sphere of `F`, whose dimension is one less than that of the space on which the average acts. -/
theorem qev_eq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F] {b : F}
    (hb : ‖b‖ = 1) {t : ℝ} (ht : |t| ≤ 1) (j : ℕ) :
    ((qev (finrank ℝ F) t j : ℝ) : ℂ) =
      ∫ x, ((t : ℂ) + Complex.I * (√(1 - t ^ 2) : ℝ) * (⟪b, x⟫ : ℝ)) ^ j ∂sph F := by
  have hs : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by nlinarith [abs_le.mp ht])
  have h1 (x : F) : ((t : ℂ) + Complex.I * (√(1 - t ^ 2) : ℝ) * (⟪b, x⟫ : ℝ)) ^ j =
      ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℂ) * (t : ℂ) ^ (j - i) *
        (Complex.I * (√(1 - t ^ 2) : ℝ)) ^ i) * ((⟪b, x⟫ ^ i : ℝ) : ℂ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hi (i : ℕ) : Integrable (fun x : F => ((⟪b, x⟫ ^ i : ℝ) : ℂ)) (sph F) :=
    (integrable_of_continuous (f := fun x : F => ⟪b, x⟫ ^ i) (by fun_prop)).ofReal
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _, qev, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_complex_ofReal, integral_inner_pow, hb, one_pow, mul_one]
  push_cast
  rcases Nat.even_or_odd i with hi | hi
  · obtain ⟨l, rfl⟩ := hi
    have h2 : (Complex.I * (√(1 - t ^ 2) : ℝ)) ^ (l + l) = (-(1 - (t : ℂ) ^ 2)) ^ l := by
      rw [← two_mul, pow_mul, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs]
      push_cast; ring
    rw [h2, show (l + l) / 2 = l by lia]
  · simp [mom_odd _ hi]

theorem qev_two_half {d : ℕ} (hd : 2 ≤ d) :
    qev (d - 1) (1 / 2) 2 = (d - 4) / (4 * (d - 1)) := by
  rw [qev_two (by lia)]
  have h : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  push_cast [show 1 ≤ d by lia]
  field_simp; ring

theorem qev_four_half {d : ℕ} (hd : 2 ≤ d) :
    qev (d - 1) (1 / 2) 4 = (d ^ 2 - 18 * d + 8) / (16 * (d ^ 2 - 1)) := by
  have h : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : (0 : ℝ) < d + 1 := by linarith
  have h2 : (d : ℝ) ^ 2 - 1 = (d - 1) * (d + 1) := by ring
  rw [qev, h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  norm_num [mom]
  push_cast [show 1 ≤ d by lia]
  rw [show (d : ℝ) - 1 + 2 = d + 1 by ring]
  field_simp; ring

end BukhZeroSumSphere
