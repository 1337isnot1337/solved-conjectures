import Conjectures.ChowYuIndependentBases.Basic
import Conjectures.ChowYuIndependentBases.DigitFactor
import Conjectures.ChowYuIndependentBases.Fourier
import Conjectures.ChowYuIndependentBases.Dyadic
import Conjectures.ChowYuIndependentBases.Words
import Conjectures.ChowYuIndependentBases.Matveev
import Conjectures.ChowYuIndependentBases.Visits
import Conjectures.ChowYuIndependentBases.Variance
import Conjectures.ChowYuIndependentBases.AlmostSure
import Conjectures.ChowYuIndependentBases.Correlation
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Chow–Yu problems in independent bases: partial formalization

Written proof: `results/chow-yu-independent-bases` (`PROOF.md`, `DIGITS.md`, `FOURIER.md`,
`TARGETS.md`, `LIMIT.md`).  This module collects the checked components.  It does **not** prove
the three main results of `PROOF.md` (moving-target visits, the Fourier sum, the central limit
theorem and almost sure orbit bounds), nor the digit-sum estimate (1) of `DIGITS.md`.

Proved unconditionally:

* multiplicative independence (`MulIndep`, `mulIndep_iff_irrational`), the divisibility criterion
  `pow_dvd_iff_forall_prime_div` (`DIGITS.md` (4)), the valuation estimate
  `padicValNat_pow_sub_pow_le` and the identity `shifted_prefix_identity` (`DIGITS.md` §2–§3);
* `pow_eq_bound`: the "`W = 1` forces `r - T, s - T = O(T)`" step of `DIGITS.md` §2;
* `card_sparse_words_le`: the word count of `DIGITS.md` §5 (first inequality);
* `DigitLaw.factor_gap`, `dist_int_of_mark` and `DigitLaw.norm_fourier_le`: the Fourier bound
  `FOURIER.md` (1) for every finite integer digit law with full affine span;
* `summable_of_dyadic_bound`: the dyadic summation of `FOURIER.md` §3, from a dyadic bound;
* `abs_correlation_le`: `r(h) = O(p^{-h})` for Lipschitz test functions (`LIMIT.md` §1);
* `abs_blockSum_sub_le`, `integral_sq_sum_eq_blockSum`: the variance expansion `LIMIT.md` (3) for
  an abstract correlation sequence, and `lebesgue_second_moment` for the actual orbit sums of a
  Lipschitz function;
* `ae_tendsto_ratio_of_variance`, `ae_bounded_of_mean` (`TARGETS.md` §4) and
  `ae_orbit_sum_bound` (`LIMIT.md` §2) from explicit mean, variance and second-moment hypotheses.

Conditional on one cited theorem: `matveev_three` assumes `MatveevRational`, Matveev's lower
bound for linear forms in logarithms over the rationals (Bugeaud–Mignotte–Siksek, Theorem 9.4).
-/

namespace ChowYuIndependentBases

open MeasureTheory

/-- Formula (4) of `DIGITS.md` as a minimum: if `q ^ w` is the largest power of `q ≥ 2` dividing
`p ^ v * U`, with `p, U ≥ 1`, then `w = min_{r ∣ q} ⌊(v_r(U) + v v_r(p)) / v_r(q)⌋`. -/
theorem exact_pow_eq_inf' {p q U v w : ℕ} (hp : p ≠ 0) (hq : 2 ≤ q) (hU : U ≠ 0)
    (hw : q ^ w ∣ p ^ v * U) (hw' : ¬ q ^ (w + 1) ∣ p ^ v * U) :
    w = q.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hq) fun r =>
      (U.factorization r + v * p.factorization r) / q.factorization r := by
  have hN : p ^ v * U ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) hU
  have hval : ∀ r, (p ^ v * U).factorization r = U.factorization r + v * p.factorization r := by
    intro r
    rw [Nat.factorization_mul (pow_ne_zero _ hp) hU, Nat.factorization_pow]
    simp [add_comm]
  have key : ∀ j, q ^ j ∣ p ^ v * U ↔
      j ≤ q.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hq) fun r =>
        (U.factorization r + v * p.factorization r) / q.factorization r := by
    intro j
    rw [pow_dvd_iff_forall_prime_div hq hN, Finset.le_inf'_iff]
    simp only [hval]
  have h1 := (key w).mp hw
  have h2 := mt (key (w + 1)).mpr hw'
  omega

/-- The valuation estimate of `DIGITS.md` §3 for a positive rational `P ≠ 1` whose `r`-adic
valuation is zero: `v_r(P ^ j - 1) ≤ C + v_r(j)` for all `j ≥ 1`. -/
theorem padicValRat_pow_sub_one_le {r : ℕ} (hr : r.Prime) {P : ℚ} (hP : 0 < P) (hP1 : P ≠ 1)
    (hval : padicValRat r P = 0) :
    ∃ C : ℕ, ∀ j : ℕ, 0 < j → padicValRat r (P ^ j - 1) ≤ C + padicValNat r j := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, P.num = x := ⟨P.num.toNat, by
    rw [Int.toNat_of_nonneg (Rat.num_pos.mpr hP).le]⟩
  set y : ℕ := P.den with hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := Rat.num_pos.mpr hP
    simp [hx] at this
  have hy0 : y ≠ 0 := P.den_ne_zero
  have hPxy : P = (x : ℚ) / y := by
    rw [← Rat.num_div_den P, hx]; simp [hy]
  have hcop : Nat.Coprime x y := by
    have := P.reduced
    rwa [hx, Int.natAbs_natCast] at this
  have hxy : x ≠ y := by
    rintro h
    apply hP1
    rw [hPxy, h, div_self (by exact_mod_cast hy0)]
  have hv : padicValNat r x = padicValNat r y := by
    rw [hPxy, padicValRat.div (by exact_mod_cast hx0) (by exact_mod_cast hy0),
      padicValRat.of_nat, padicValRat.of_nat] at hval
    omega
  have hnd : ¬ r ∣ x ∧ ¬ r ∣ y := by
    by_contra h
    have hor : r ∣ x ∨ r ∣ y := by tauto
    have hb : r ∣ x ∧ r ∣ y := by
      rcases hor with h1 | h1
      · refine ⟨h1, dvd_of_one_le_padicValNat ?_⟩
        rw [← hv]; exact one_le_padicValNat_of_dvd hx0 h1
      · refine ⟨dvd_of_one_le_padicValNat ?_, h1⟩
        rw [hv]; exact one_le_padicValNat_of_dvd hy0 h1
    exact hr.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hb.1 hb.2))
  -- the valuation of the denominator `y ^ j` vanishes
  have hden : ∀ j, padicValNat r (y ^ j) = 0 := fun j =>
    padicValNat.eq_zero_of_not_dvd fun h => hnd.2 (hr.dvd_of_dvd_pow h)
  have hyj : ∀ j, ((y ^ j : ℕ) : ℚ) ≠ 0 := fun j => by exact_mod_cast pow_ne_zero j hy0
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · obtain ⟨C, hC⟩ := padicValNat_pow_sub_pow_le hr hlt hnd.2 hnd.1
    refine ⟨C, fun j hj => ?_⟩
    have hltj : x ^ j < y ^ j := Nat.pow_lt_pow_left hlt hj.ne'
    have e : P ^ j - 1 = -(((y ^ j - x ^ j : ℕ) : ℚ) / ((y ^ j : ℕ) : ℚ)) := by
      have := hyj j
      rw [Nat.cast_sub hltj.le, hPxy, div_pow]
      push_cast at this ⊢
      field_simp
      ring
    rw [e, padicValRat.neg, padicValRat.div (by exact_mod_cast Nat.sub_ne_zero_of_lt hltj) (hyj j),
      padicValRat.of_nat, padicValRat.of_nat, hden]
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_add]
    exact Int.ofNat_le.mpr (hC j hj)
  · obtain ⟨C, hC⟩ := padicValNat_pow_sub_pow_le hr hlt hnd.1 hnd.2
    refine ⟨C, fun j hj => ?_⟩
    have hltj : y ^ j < x ^ j := Nat.pow_lt_pow_left hlt hj.ne'
    have e : P ^ j - 1 = ((x ^ j - y ^ j : ℕ) : ℚ) / ((y ^ j : ℕ) : ℚ) := by
      have := hyj j
      rw [Nat.cast_sub hltj.le, hPxy, div_pow]
      push_cast at this ⊢
      field_simp
    rw [e, padicValRat.div (by exact_mod_cast Nat.sub_ne_zero_of_lt hltj) (hyj j),
      padicValRat.of_nat, padicValRat.of_nat, hden]
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_add]
    exact Int.ofNat_le.mpr (hC j hj)

/-- Lebesgue measure on the circle is invariant under multiplication by an integer `M ≥ 1`. -/
theorem integral_comp_nat_mul_of_periodic {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g 1) {M : ℕ} (hM : 1 ≤ M) :
    ∫ z in (0 : ℝ)..1, g (M * z) = ∫ z in (0 : ℝ)..1, g z := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [intervalIntegral.integral_comp_mul_left g hM0, mul_zero, mul_one]
  have h := hper.intervalIntegral_add_zsmul_eq (M : ℤ) 0
    fun _ _ => hg.intervalIntegrable _ _
  simp only [zero_add, zsmul_eq_mul, mul_one, Int.cast_natCast] at h
  rw [h, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM0, one_mul]

/-- The correlation `r(h) = ∫_0^1 f(z) f(p^h z) dz` of `LIMIT.md`. -/
noncomputable def corr (f : ℝ → ℝ) (p h : ℕ) : ℝ :=
  ∫ z in (0 : ℝ)..1, f z * f ((p : ℝ) ^ h * z)

/-- Stationarity under Lebesgue measure: `∫ f(p^i z) f(p^j z) dz = r(|i - j|)`. -/
theorem integral_orbit_mul_eq_corr {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1) {p : ℕ} (hp : 1 ≤ p) (i j : ℕ) :
    ∫ z in (0 : ℝ)..1, f ((p : ℝ) ^ i * z) * f ((p : ℝ) ^ j * z) = corr f p (Nat.dist i j) := by
  have main : ∀ i k : ℕ, ∫ z in (0 : ℝ)..1, f ((p : ℝ) ^ i * z) * f ((p : ℝ) ^ (i + k) * z) =
      corr f p k := by
    intro i k
    have hg : Function.Periodic (fun z => f z * f ((p : ℝ) ^ k * z)) 1 := by
      intro z
      simp only [hper z]
      rw [mul_add, show (p : ℝ) ^ k * 1 = ((p ^ k : ℕ) : ℝ) * 1 by push_cast; ring,
        (hper.nat_mul (p ^ k)) _]
    have h := integral_comp_nat_mul_of_periodic (by fun_prop) hg (Nat.one_le_pow i p hp)
    rw [corr, ← h]
    refine intervalIntegral.integral_congr fun z _ => ?_
    push_cast
    rw [pow_add, ← mul_assoc, mul_comm ((p : ℝ) ^ k)]
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [main, Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_eq_sub_of_le_right h, Nat.add_sub_cancel_left, ← main j k]
    exact intervalIntegral.integral_congr fun z _ => mul_comm _ _

/-- `∑ h |r(h)| < ∞` for a centered periodic Lipschitz function and `p ≥ 2`. -/
theorem summable_mul_abs_corr {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (hper : Function.Periodic f 1) (hf0 : ∫ z in (0 : ℝ)..1, f z = 0) {p : ℕ} (hp : 2 ≤ p) :
    Summable fun h : ℕ => (h : ℝ) * |corr f p h| := by
  obtain ⟨G, hG⟩ : ∃ G, ∀ z, |f z| ≤ G := by
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨G, fun z => ?_⟩
    have h1 := hG (Int.fract z) ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
    have h2 : f (Int.fract z) = f z := by
      have := hper.sub_int_mul_eq (x := z) ⌊z⌋
      rwa [mul_one] at this
    rwa [h2, Real.norm_eq_abs] at h1
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hs : Summable fun h : ℕ => (h : ℝ) * ((p : ℝ)⁻¹) ^ h := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (p : ℝ)⁻¹) (by
      rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ hpR)
    simpa using this
  refine Summable.of_nonneg_of_le (fun h => by positivity) (fun h => ?_) (hs.mul_left (G * L))
  have := abs_correlation_le f L hf hper hf0 G hG p h (by omega)
  calc (h : ℝ) * |corr f p h| ≤ h * (G * L / (p : ℝ) ^ h) := by
        gcongr; exact this
    _ = G * L * (h * ((p : ℝ)⁻¹) ^ h) := by rw [inv_pow]; ring

/-- The second moment of the orbit sum under Lebesgue measure. -/
theorem integral_orbit_sum_sq_eq {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1) {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    ∫ z in (0 : ℝ)..1, (∑ k ∈ Finset.range m, f ((p : ℝ) ^ k * z)) ^ 2 =
      blockSum (corr f p) m := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_sq_sum_eq_blockSum _ (fun k z => f ((p : ℝ) ^ k * z)) _ (fun i j => ?_)
    (fun i j => ?_) m
  · have hc : Continuous fun z => f ((p : ℝ) ^ i * z) * f ((p : ℝ) ^ j * z) := by fun_prop
    exact (hc.intervalIntegrable 0 1).1
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_orbit_mul_eq_corr hf hper hp i j

/-- Equation (3) of `LIMIT.md` for the actual orbit sums: for a centered `1`-periodic Lipschitz
`f` and `p ≥ 2`, `∫_0^1 S_m^2 = m σ² + O(1)`, where `S_m(z) = ∑_{k<m} f(p^k z)` and
`σ² = r(0) + 2 ∑_{h ≥ 1} r(h)`; moreover `σ² ≥ 0`. -/
theorem lebesgue_second_moment {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (hper : Function.Periodic f 1) (hf0 : ∫ z in (0 : ℝ)..1, f z = 0) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ sigmaSq (corr f p) ∧ ∀ m : ℕ,
      |(∫ z in (0 : ℝ)..1, (∑ k ∈ Finset.range m, f ((p : ℝ) ^ k * z)) ^ 2) -
        m * sigmaSq (corr f p)| ≤ 2 * ∑' h : ℕ, (h : ℝ) * |corr f p h| := by
  have hs := summable_mul_abs_corr hf hper hf0 hp
  have he := integral_orbit_sum_sq_eq hf.continuous hper (show 1 ≤ p by omega)
  refine ⟨sigmaSq_nonneg _ hs fun m => ?_, fun m => ?_⟩
  · rw [← he m]
    exact intervalIntegral.integral_nonneg zero_le_one fun z _ => sq_nonneg _
  · rw [he m]
    exact abs_blockSum_sub_le _ hs m

end ChowYuIndependentBases
