import Mathlib.Tactic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The polynomial obstruction for the return-path case

If `0 < a < 7/16` is an algebraic integer, then `-a` is not a root of
`L(z) = 1 + 2z - z^2 - (1+z)(z^(m+1) + z^(n+1)) + 2 z^(m+n+3)` for `1 ≤ m < n`.
The proof bounds the Mahler measure of `L` above by the `ℓ²` norm of its
coefficients and below by `2/a`.
-/

namespace LetacUnfairDice

open Polynomial

/-- The path polynomial `L(z)`, written out in monomials. -/
noncomputable def Lpoly (m n : ℕ) : ℤ[X] :=
  1 + C 2 * X - X ^ 2 - X ^ (m + 1) - X ^ (m + 2) - X ^ (n + 1) - X ^ (n + 2)
    + C 2 * X ^ (m + n + 3)

lemma Lpoly_coeff (m n k : ℕ) : (Lpoly m n).coeff k =
    (if k = 0 then 1 else 0) + (if k = 1 then 2 else 0) - (if k = 2 then 1 else 0)
    - (if k = m + 1 then 1 else 0) - (if k = m + 2 then 1 else 0)
    - (if k = n + 1 then 1 else 0) - (if k = n + 2 then 1 else 0)
    + (if k = m + n + 3 then 2 else 0) := by
  simp only [Lpoly, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  split_ifs <;> omega

lemma Lpoly_coeff_bound (m n k : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ((Lpoly m n).coeff k : ℝ) ^ 2 ≤ 2 * ((if k = 0 then 1 else 0) + (if k = 1 then 2 else 0)
      + (if k = 2 then 1 else 0) + (if k = m + 1 then 1 else 0) + (if k = m + 2 then 1 else 0)
      + (if k = n + 1 then 1 else 0) + (if k = n + 2 then 1 else 0)
      + (if k = m + n + 3 then 2 else 0) : ℝ) := by
  rw [Lpoly_coeff]
  set I : ℤ := (if k = 0 then 1 else 0) + (if k = 1 then 2 else 0)
      + (if k = 2 then 1 else 0) + (if k = m + 1 then 1 else 0) + (if k = m + 2 then 1 else 0)
      + (if k = n + 1 then 1 else 0) + (if k = n + 2 then 1 else 0)
      + (if k = m + n + 3 then 2 else 0) with hI
  set c : ℤ := (if k = 0 then 1 else 0) + (if k = 1 then 2 else 0) - (if k = 2 then 1 else 0)
    - (if k = m + 1 then 1 else 0) - (if k = m + 2 then 1 else 0)
    - (if k = n + 1 then 1 else 0) - (if k = n + 2 then 1 else 0)
    + (if k = m + n + 3 then 2 else 0) with hc
  have h1 : |c| ≤ I := by rw [hc, hI, abs_le]; constructor <;> split_ifs <;> omega
  have h2 : |c| ≤ 2 := by rw [hc, abs_le]; constructor <;> split_ifs <;> omega
  have h3 : c ^ 2 ≤ 2 * I := by
    have : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    nlinarith [abs_nonneg c]
  have h4 : ((c ^ 2 : ℤ) : ℝ) ≤ ((2 * I : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast [hI] at h4
  convert h4 using 2

lemma Lpoly_natDegree (m n : ℕ) (hmn : m < n) : (Lpoly m n).natDegree = m + n + 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk' : m + n + 3 < k := by exact_mod_cast hk
    rw [Lpoly_coeff]; split_ifs <;> omega
  · rw [Lpoly_coeff]; split_ifs <;> omega

lemma Lpoly_leadingCoeff (m n : ℕ) (hmn : m < n) : (Lpoly m n).leadingCoeff = 2 := by
  rw [leadingCoeff, Lpoly_natDegree m n hmn, Lpoly_coeff]
  have h2 : m + n + 3 ≠ 1 := by omega
  have h3 : m + n + 3 ≠ 2 := by omega
  have h4 : m + n + 3 ≠ m + 1 := by omega
  have h5 : m + n + 3 ≠ m + 2 := by omega
  have h6 : m + n + 3 ≠ n + 1 := by omega
  have h7 : m + n + 3 ≠ n + 2 := by omega
  simp [h2, h3, h4, h5, h6, h7]

lemma sum_ite_range (N j : ℕ) (c : ℝ) (hj : j < N) :
    ∑ k ∈ Finset.range N, (if k = j then c else 0) = c := by
  rw [Finset.sum_ite_eq']; simp [hj]

lemma Lpoly_sum_sq (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∑ i ∈ ((Lpoly m n).map (Int.castRingHom ℂ)).support,
      ‖((Lpoly m n).map (Int.castRingHom ℂ)).coeff i‖ ^ 2 ≤ 20 := by
  set N := m + n + 4
  have hsub : ((Lpoly m n).map (Int.castRingHom ℂ)).support ⊆ Finset.range N := by
    intro i hi
    rw [mem_support_iff, coeff_map] at hi
    rw [Finset.mem_range]
    by_contra hge
    apply hi
    rw [Lpoly_coeff]; split_ifs <;> first | omega | simp
  calc ∑ i ∈ ((Lpoly m n).map (Int.castRingHom ℂ)).support,
        ‖((Lpoly m n).map (Int.castRingHom ℂ)).coeff i‖ ^ 2
      ≤ ∑ i ∈ Finset.range N, ‖((Lpoly m n).map (Int.castRingHom ℂ)).coeff i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range N, (((Lpoly m n).coeff i : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [coeff_map, eq_intCast, Complex.norm_intCast, sq_abs]
    _ ≤ ∑ k ∈ Finset.range N, 2 * ((if k = 0 then 1 else 0) + (if k = 1 then 2 else 0)
      + (if k = 2 then 1 else 0) + (if k = m + 1 then 1 else 0) + (if k = m + 2 then 1 else 0)
      + (if k = n + 1 then 1 else 0) + (if k = n + 2 then 1 else 0)
      + (if k = m + n + 3 then 2 else 0) : ℝ) :=
        Finset.sum_le_sum (fun k _ => Lpoly_coeff_bound m n k hm hmn)
    _ = 20 := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        rw [sum_ite_range N 0 1 (by omega), sum_ite_range N 1 2 (by omega),
          sum_ite_range N 2 1 (by omega), sum_ite_range N (m+1) 1 (by omega),
          sum_ite_range N (m+2) 1 (by omega), sum_ite_range N (n+1) 1 (by omega),
          sum_ite_range N (n+2) 1 (by omega), sum_ite_range N (m+n+3) 2 (by omega)]
        norm_num

lemma minpoly_coeff_zero_ne_zero (x : ℝ) (hx : IsIntegral ℤ x) (h : x ≠ 0) :
    (minpoly ℤ x).coeff 0 ≠ 0 := by
  intro h0
  have hdvd : X ∣ minpoly ℤ x := X_dvd_iff.mpr h0
  obtain ⟨q, hq⟩ := hdvd
  have hmon := minpoly.monic hx
  have hne : minpoly ℤ x ≠ 0 := hmon.ne_zero
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hne hq
  have haeval : aeval x q = 0 := by
    have := minpoly.aeval ℤ x
    rw [hq, map_mul, aeval_X] at this
    exact (mul_eq_zero.mp this).resolve_left h
  have hd := minpoly.isIntegrallyClosed_dvd hx haeval
  have h1 := natDegree_le_of_dvd hd hq0
  have h2 : (minpoly ℤ x).natDegree = q.natDegree + 1 := by
    rw [hq, natDegree_mul X_ne_zero hq0, natDegree_X]; ring
  omega

/-- The polynomial obstruction. -/
theorem path_obstruction (a : ℝ) (ha : 0 < a) (ha' : a < 7 / 16) (hint : IsIntegral ℤ a)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m < n) (hroot : aeval (-a) (Lpoly m n) = 0) : False := by
  set α : ℝ := -a with hα
  have hαi : IsIntegral ℤ α := hint.neg
  have hα0 : α ≠ 0 := by rw [hα]; linarith
  set μ := minpoly ℤ α with hμ
  obtain ⟨R, hR⟩ := minpoly.isIntegrallyClosed_dvd hαi hroot
  have hmon : μ.Monic := minpoly.monic hαi
  -- leading coefficient of R is 2
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR
    have := Lpoly_leadingCoeff m n hmn
    rw [hR] at this; simp at this
  have hlcR : R.leadingCoeff = 2 := by
    have := congrArg leadingCoeff hR
    rw [Lpoly_leadingCoeff m n hmn, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at this
    exact this.symm
  set φ := Int.castRingHom ℂ
  have hmap : (Lpoly m n).map φ = μ.map φ * R.map φ := by rw [hR, Polynomial.map_mul]
  have hMR : (2 : ℝ) ≤ (R.map φ).mahlerMeasure := by
    have := leadingCoeff_le_mahlerMeasure (R.map φ)
    rw [leadingCoeff_map_of_injective (RingHom.injective_int φ), hlcR] at this
    simpa using this
  -- factor out the root α of μ over ℂ
  have hroot' : IsRoot (μ.map φ) (α : ℂ) := by
    have h := minpoly.aeval ℤ α
    rw [IsRoot, eval_map]
    have e1 : eval₂ φ (α : ℂ) μ = aeval (α : ℂ) μ := by
      rw [aeval_def]; congr 1
    have e2 := aeval_algebraMap_apply ℂ α μ
    rw [e1, show (α : ℂ) = algebraMap ℝ ℂ α from rfl, e2, h, map_zero]
  set ν := (μ.map φ) /ₘ (X - C (α : ℂ))
  have hfac : (X - C (α : ℂ)) * ν = μ.map φ := mul_divByMonic_eq_iff_isRoot.mpr hroot'
  have hMμ : (μ.map φ).mahlerMeasure = ν.mahlerMeasure := by
    rw [← hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
    have : ‖(α : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, hα, abs_neg, abs_of_pos ha]; linarith
    rw [max_eq_left this, one_mul]
  have hν0 : ‖ν.coeff 0‖ ≤ ν.mahlerMeasure := by
    have := norm_coeff_le_choose_mul_mahlerMeasure 0 ν
    simpa using this
  have hμ0 : (μ.map φ).coeff 0 = -(α : ℂ) * ν.coeff 0 := by
    rw [← hfac, mul_coeff_zero]; simp
  have hμ0int : (1 : ℝ) ≤ ‖(μ.map φ).coeff 0‖ := by
    rw [coeff_map, eq_intCast, Complex.norm_intCast]
    have := minpoly_coeff_zero_ne_zero α hαi hα0
    exact_mod_cast Int.one_le_abs this
  have hν : 1 / a ≤ ν.mahlerMeasure := by
    rw [hμ0, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hα, abs_neg,
      abs_of_pos ha] at hμ0int
    rw [div_le_iff₀ ha]
    nlinarith
  have hlow : 2 / a ≤ ((Lpoly m n).map φ).mahlerMeasure := by
    rw [hmap, mahlerMeasure_mul, hMμ]
    have : 2 / a = (1 / a) * 2 := by ring
    rw [this]
    exact mul_le_mul hν hMR (by norm_num) (mahlerMeasure_nonneg _)
  have hup := mahlerMeasure_le_sqrt_sum_sq_norm_coeff ((Lpoly m n).map φ)
  have hsq := Lpoly_sum_sq m n hm hmn
  have hsqrt : √(∑ i ∈ ((Lpoly m n).map φ).support, ‖((Lpoly m n).map φ).coeff i‖ ^ 2)
      ≤ √20 := Real.sqrt_le_sqrt hsq
  have h20 : √20 < 32 / 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2a : 32 / 7 < 2 / a := by
    rw [lt_div_iff₀ ha]; linarith
  linarith

end LetacUnfairDice
