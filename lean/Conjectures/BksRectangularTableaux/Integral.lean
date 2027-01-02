-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Poly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rectangular tableaux: the tilt and the coefficient integral (R2)

For `t > 0` and `r = e^{-t}`, the tilted distribution puts mass `f_j r^j / F(r)` at `j`.
* `exists_tilt`: for `1 ≤ k ≤ ⌊D/2⌋` there is `t > 0` whose tilted mean is `k - 1/2`.
* `tiltIntegral_eq`: the integral `𝓘` of (R2) equals a nonnegative multiple of `f_k - f_{k-1}`,
  so `𝓘 > 0` gives `f_{k-1} < f_k` (`count_lt_of_tiltIntegral_pos`).
-/

open Polynomial

namespace BksRectangularTableaux

/-- The tilted mass `F(e^{-t}) = ∑_j f_j e^{-t j}`. -/
noncomputable def mass (d L : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (topDeg d L + 1), (count d L j : ℝ) * Real.exp (-t * j)

/-- The tilted mean. -/
noncomputable def mean (d L : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (topDeg d L + 1), (j : ℝ) * count d L j * Real.exp (-t * j)) / mass d L t

/-- The tilted variance `V = σ^2`. -/
noncomputable def variance (d L : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (topDeg d L + 1), (j : ℝ) ^ 2 * count d L j * Real.exp (-t * j)) /
    mass d L t - mean d L t ^ 2

/-- `F(z) = ∑_k f_k z^k` at a complex number. -/
noncomputable def Fc (d L : ℕ) (z : ℂ) : ℂ := aeval z (shifted d L)

/-- `φ(θ) = e^{-i(k-1/2)θ} F(r e^{iθ}) / F(r)` with `r = e^{-t}`. -/
noncomputable def phi (d L k : ℕ) (t θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((k : ℂ) - 1 / 2) * θ) *
    Fc d L (Real.exp (-t) * Complex.exp (Complex.I * θ)) / Fc d L (Real.exp (-t))

/-- `M(θ) = cos(θ/2) - i coth(t/2) sin(θ/2)`. -/
noncomputable def Mfac (t θ : ℝ) : ℂ :=
  Complex.cos ((θ : ℂ) / 2) - Complex.I * ((Real.cosh (t / 2) / Real.sinh (t / 2) : ℝ) : ℂ) *
    Complex.sin ((θ : ℂ) / 2)

/-- The integral (R2): `𝓘 = σ / √(2π) ∫_{-π}^{π} M(θ) φ(θ) dθ`. -/
noncomputable def tiltIntegral (d L k : ℕ) (t : ℝ) : ℂ :=
  ((Real.sqrt (variance d L t) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ θ in (-Real.pi)..Real.pi, Mfac t θ * phi d L k t θ

/-! ## The mass and the mean -/

lemma mass_pos {d L : ℕ} (t : ℝ) : 0 < mass d L t := by
  unfold mass
  rw [Finset.sum_range_succ']
  have h0 := count_zero d L
  have : 0 ≤ ∑ j ∈ Finset.range (topDeg d L), (count d L (j + 1) : ℝ) * Real.exp (-t * ↑(j + 1)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Real.exp_pos _).le
  simp only [h0, Nat.cast_one, CharP.cast_eq_zero, mul_zero, Real.exp_zero, mul_one]
  linarith

lemma Fc_real {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (t : ℝ) :
    Fc d L (Real.exp (-t)) = (mass d L t : ℂ) := by
  rw [Fc, aeval_eq_sum_range' (n := topDeg d L + 1) (by rw [natDegree_shifted hd hL]; omega),
    mass]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_shifted, zsmul_eq_mul]
  push_cast
  rw [← Complex.exp_nat_mul]; ring_nf

/-- The sum of `j f_j` is `D/2` times the sum of `f_j`, by symmetry. -/
lemma sum_mul_count {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    2 * ∑ j ∈ Finset.range (topDeg d L + 1), (j : ℝ) * count d L j =
      topDeg d L * ∑ j ∈ Finset.range (topDeg d L + 1), (count d L j : ℝ) := by
  set D := topDeg d L
  have h1 : ∑ j ∈ Finset.range (D + 1), (j : ℝ) * count d L j =
      ∑ j ∈ Finset.range (D + 1), ((D - j : ℕ) : ℝ) * count d L (D - j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show D + 1 - 1 - j = D - j by omega]
  have h2 : ∀ j ∈ Finset.range (D + 1), count d L (D - j) = count d L j := fun j hj => by
    rw [Finset.mem_range] at hj
    rw [count_symm hd hL (by omega : D - j ≤ topDeg d L), show D - (D - j) = j by omega]
  rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj] : ∀ j ∈ Finset.range (D + 1),
    ((D - j : ℕ) : ℝ) * count d L (D - j) = ((D - j : ℕ) : ℝ) * count d L j)] at h1
  have h3 : ∑ j ∈ Finset.range (D + 1), ((D - j : ℕ) : ℝ) * count d L j =
      ∑ j ∈ Finset.range (D + 1), ((D : ℝ) * count d L j - (j : ℝ) * count d L j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega)]; ring
  rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  linarith

lemma mean_zero {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) : mean d L 0 = topDeg d L / 2 := by
  have hm := mass_pos (d := d) (L := L) 0
  rw [mean, div_eq_iff hm.ne']
  have h := sum_mul_count hd hL
  simp only [mass, neg_zero, zero_mul, Real.exp_zero, mul_one] at hm ⊢
  linarith

lemma continuous_mean (d L : ℕ) : Continuous (mean d L) := by
  unfold mean
  refine Continuous.div (by fun_prop) (by unfold mass; fun_prop) fun t => (mass_pos t).ne'

/-- For large `t` the tilted mean is below `1/2`. -/
lemma mean_small (d L : ℕ) : ∃ T : ℝ, 0 < T ∧ mean d L T < 1 / 2 := by
  set S := ∑ j ∈ Finset.range (topDeg d L + 1), (j : ℝ) * count d L j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨Real.log (2 * S + 2), Real.log_pos (by linarith), ?_⟩
  set T := Real.log (2 * S + 2)
  have hT : Real.exp (-T) = 1 / (2 * S + 2) := by
    rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hm : 1 ≤ mass d L T := by
    unfold mass
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ j ∈ Finset.range (topDeg d L), (count d L (j + 1) : ℝ) * Real.exp (-T * ↑(j + 1)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Real.exp_pos _).le
    simp only [count_zero, Nat.cast_one, CharP.cast_eq_zero, mul_zero, Real.exp_zero, mul_one]
    linarith
  have hnum : ∑ j ∈ Finset.range (topDeg d L + 1), (j : ℝ) * count d L j * Real.exp (-T * j) ≤
      S * Real.exp (-T) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      have : (1 : ℝ) ≤ j := by exact_mod_cast h
      have hT0 : 0 ≤ T := Real.log_nonneg (by linarith)
      nlinarith
  rw [mean, div_lt_iff₀ (by linarith)]
  rw [hT] at hnum
  have : S * (1 / (2 * S + 2)) < 1 / 2 := by
    rw [mul_one_div, div_lt_iff₀ (by linarith)]; linarith
  nlinarith

/-- For `1 ≤ k ≤ ⌊D/2⌋` there is a tilt `t > 0` with mean `k - 1/2`. -/
theorem exists_tilt {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ topDeg d L / 2) : ∃ t : ℝ, 0 < t ∧ mean d L t = k - 1 / 2 := by
  obtain ⟨T, hT, hTm⟩ := mean_small d L
  have hk' : (k : ℝ) - 1 / 2 < topDeg d L / 2 := by
    have : 2 * k ≤ topDeg d L := by omega
    have : (2 * k : ℝ) ≤ topDeg d L := by exact_mod_cast this
    linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hmem : (k : ℝ) - 1 / 2 ∈ Set.Icc (mean d L T) (mean d L 0) := by
    rw [mean_zero hd hL]; constructor <;> linarith
  obtain ⟨t, ⟨ht0, _⟩, ht⟩ :=
    intermediate_value_Icc' hT.le (continuous_mean d L).continuousOn hmem
  refine ⟨t, lt_of_le_of_ne ht0 ?_, ht⟩
  rintro rfl
  rw [mean_zero hd hL] at ht
  linarith

/-! ## The integral -/

lemma coth_eq {t : ℝ} (ht : 0 < t) :
    Real.cosh (t / 2) / Real.sinh (t / 2) = (1 + Real.exp (-t)) / (1 - Real.exp (-t)) := by
  have ha := Real.exp_pos (t / 2)
  have ha1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have he : Real.exp (-t) = (Real.exp (t / 2))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
  rw [Real.cosh_eq, Real.sinh_eq, he, Real.exp_neg]
  have h1 : Real.exp (t / 2) - (Real.exp (t / 2))⁻¹ ≠ 0 := by
    have : (Real.exp (t / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
    linarith
  have h2 : 1 - (Real.exp (t / 2))⁻¹ ^ 2 ≠ 0 := by
    have : (Real.exp (t / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
    have : 0 < (Real.exp (t / 2))⁻¹ := inv_pos.2 ha
    nlinarith
  field_simp

/-- The half-integral centering: `e^{-i(k-1/2)θ} M(θ) = e^{-ikθ} (1 - r e^{iθ}) / (1 - r)`. -/
lemma exp_mul_Mfac {t : ℝ} (ht : 0 < t) (k : ℕ) (θ : ℝ) :
    Complex.exp (-Complex.I * ((k : ℂ) - 1 / 2) * θ) * Mfac t θ =
      Complex.exp (-Complex.I * k * θ) * (1 - Real.exp (-t) * Complex.exp (Complex.I * θ)) /
        (1 - Real.exp (-t)) := by
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr : (1 - (Real.exp (-t) : ℂ)) ≠ 0 := by
    intro h
    have : (1 - Real.exp (-t) : ℝ) = 0 := by exact_mod_cast h
    linarith
  have hw : Complex.exp (Complex.I * θ / 2) =
      Complex.cos ((θ : ℂ) / 2) + Complex.sin ((θ : ℂ) / 2) * Complex.I := by
    rw [← Complex.exp_mul_I]; congr 1; ring
  have hCS := Complex.cos_sq_add_sin_sq ((θ : ℂ) / 2)
  have hsplit : Complex.exp (-Complex.I * ((k : ℂ) - 1 / 2) * θ) =
      Complex.exp (-Complex.I * k * θ) * Complex.exp (Complex.I * θ / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hw2 : Complex.exp (Complex.I * θ) = Complex.exp (Complex.I * θ / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : ((Real.cosh (t / 2) / Real.sinh (t / 2) : ℝ) : ℂ) * (1 - (Real.exp (-t) : ℂ)) =
      1 + (Real.exp (-t) : ℂ) := by
    rw [coth_eq ht]
    have : (1 - Real.exp (-t) : ℝ) ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ this]
  rw [hsplit, hw2, Mfac, hw, eq_div_iff hr]
  have hI := Complex.I_sq
  generalize Complex.cos ((θ : ℂ) / 2) = C at *
  generalize Complex.sin ((θ : ℂ) / 2) = S at *
  generalize ((Real.cosh (t / 2) / Real.sinh (t / 2) : ℝ) : ℂ) = c at *
  generalize ((Real.exp (-t) : ℝ) : ℂ) = r at *
  generalize Complex.exp (-Complex.I * k * θ) = E
  linear_combination (-E * (C + S * Complex.I) * Complex.I * S) * hc + E * hCS - E * S ^ 2 * hI

lemma integral_exp_int (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * Complex.I * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℝ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have h2 := Complex.exp_int_mul_two_pi_mul_I m
      rw [show (m : ℂ) * Complex.I * (Real.pi : ℝ) =
        (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + m * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, h2, mul_one]
    rw [this, sub_self, zero_div]; simp

lemma coeff_one_sub_X_mul (p : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) :
    ((1 - X) * p).coeff k = p.coeff k - p.coeff (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [sub_mul, one_mul, coeff_sub, coeff_X_mul, Nat.add_sub_cancel]

/-- The coefficient extraction behind (R2). -/
lemma integral_M_phi {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) :
    ∫ θ in (-Real.pi)..Real.pi, Mfac t θ * phi d L k t θ =
      ((2 * Real.pi * Real.exp (-t) ^ k * ((count d L k : ℝ) - count d L (k - 1)) /
        ((1 - Real.exp (-t)) * mass d L t) : ℝ) : ℂ) := by
  set r := Real.exp (-t) with hr_def
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hm := mass_pos (d := d) (L := L) t
  set P : ℤ[X] := (1 - X) * shifted d L
  set N := max (P.natDegree + 1) (k + 1)
  have hN : P.natDegree < N := by omega
  have hkN : k ∈ Finset.range N := Finset.mem_range.2 (by omega)
  have hpt : ∀ θ : ℝ, Mfac t θ * phi d L k t θ =
      (1 / ((1 - (r : ℂ)) * (mass d L t : ℂ))) *
        ∑ j ∈ Finset.range N, ((P.coeff j : ℂ) * (r : ℂ) ^ j) *
          Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * Complex.I * θ) := by
    intro θ
    have hr : (1 - (r : ℂ)) ≠ 0 := by
      intro h
      have : (1 - r : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hmc : (mass d L t : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have h1 := exp_mul_Mfac ht k θ
    rw [← hr_def] at h1
    have hP : aeval ((r : ℂ) * Complex.exp (Complex.I * θ)) P =
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          Fc d L ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
      simp [P, Fc, map_mul, map_sub]
    rw [aeval_eq_sum_range' hN] at hP
    have hsum : ∑ j ∈ Finset.range N, ((P.coeff j : ℂ) * (r : ℂ) ^ j) *
        Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * Complex.I * θ) =
        Complex.exp (-Complex.I * k * θ) * ∑ j ∈ Finset.range N,
          P.coeff j • ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * Complex.I * θ) =
          Complex.exp (-Complex.I * k * θ) * Complex.exp ((j : ℂ) * (Complex.I * θ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [hsum, hP, phi, Fc_real hd hL]
    rw [show Mfac t θ * (Complex.exp (-Complex.I * (↑k - 1 / 2) * ↑θ) *
        Fc d L (↑r * Complex.exp (Complex.I * ↑θ)) / ↑(mass d L t)) =
        (Complex.exp (-Complex.I * (↑k - 1 / 2) * ↑θ) * Mfac t θ) *
        Fc d L (↑r * Complex.exp (Complex.I * ↑θ)) / ↑(mass d L t) by ring, h1]
    field_simp
  rw [intervalIntegral.integral_congr (fun θ _ => hpt θ), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_exp_int]
  rw [Finset.sum_eq_single_of_mem k hkN (fun j _ hj => by
    have : ((j : ℤ) - k) ≠ 0 := by omega
    simp [this])]
  simp only [sub_self, ↓reduceIte]
  rw [coeff_one_sub_X_mul _ hk, coeff_shifted, coeff_shifted]
  push_cast
  field_simp

/-- (R2): `𝓘` is `σ / √(2π)` times `2π r^k (f_k - f_{k-1}) / ((1 - r) F(r))`. -/
theorem tiltIntegral_eq {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) :
    tiltIntegral d L k t =
      ((Real.sqrt (variance d L t) / Real.sqrt (2 * Real.pi) *
        (2 * Real.pi * Real.exp (-t) ^ k * ((count d L k : ℝ) - count d L (k - 1)) /
          ((1 - Real.exp (-t)) * mass d L t)) : ℝ) : ℂ) := by
  rw [tiltIntegral, integral_M_phi hd hL hk ht]; push_cast; ring

/-- The sign of `f_k - f_{k-1}` is that of `𝓘`: a positive integral gives `f_{k-1} < f_k`. -/
theorem count_lt_of_tiltIntegral_pos {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) (hI : 0 < (tiltIntegral d L k t).re) : count d L (k - 1) < count d L k := by
  rw [tiltIntegral_eq hd hL hk ht, Complex.ofReal_re] at hI
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hm := mass_pos (d := d) (L := L) t
  have hA : 0 ≤ Real.sqrt (variance d L t) / Real.sqrt (2 * Real.pi) := by positivity
  have hB : 0 < 2 * Real.pi * Real.exp (-t) ^ k := by positivity
  have hC : 0 < (1 - Real.exp (-t)) * mass d L t := mul_pos (by linarith) hm
  by_contra hle
  push Not at hle
  have hle' : (count d L k : ℝ) - count d L (k - 1) ≤ 0 := by
    have : (count d L k : ℝ) ≤ count d L (k - 1) := by exact_mod_cast hle
    linarith
  have : 2 * Real.pi * Real.exp (-t) ^ k * ((count d L k : ℝ) - count d L (k - 1)) /
      ((1 - Real.exp (-t)) * mass d L t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.le hle') hC.le
  have := mul_nonpos_of_nonneg_of_nonpos hA this
  linarith

end BksRectangularTableaux
