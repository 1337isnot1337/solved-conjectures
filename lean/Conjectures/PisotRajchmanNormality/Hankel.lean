import Conjectures.DiscriminantsAndCapacity.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Hankel determinants and linear recurrences

Integers `a n` with `lam β ^ n - a n` square summable have vanishing large Hankel determinants, and
a sequence with vanishing large Hankel determinants satisfies a linear recurrence.
-/

open Filter Topology Finset Polynomial

namespace PisotRajchmanNormality

/-- Hadamard's bound for the Hankel determinants. -/
lemma hankel_det_tendsto {β lam : ℝ} (hβ : 1 < β) {a : ℕ → ℤ}
    (h : Summable fun n => (lam * β ^ n - a n) ^ 2) :
    Tendsto (fun n : ℕ => (Matrix.of fun i j : Fin (n + 1) => (a (i + j) : ℂ)).det) atTop (𝓝 0) := by
  set e : ℕ → ℝ := fun n => lam * β ^ n - a n with he
  have hβ0 : 0 < β := by linarith
  -- the differences `a (k+1) - β a k`
  let η : ℕ → ℝ := fun k => a (k + 1) - β * a k
  have hηe : ∀ k, η k = β * e k - e (k + 1) := fun k => by simp only [η, he, pow_succ]; ring
  have hη : Summable fun k => η k ^ 2 := by
    have h1 : Summable fun k => 2 * β ^ 2 * e k ^ 2 + 2 * e (k + 1) ^ 2 :=
      (h.mul_left _).add (((summable_nat_add_iff 1).2 h).mul_left 2)
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) h1
    rw [hηe]; nlinarith [sq_nonneg (β * e k + e (k + 1))]
  let R : ℕ → ℝ := fun j => ∑' k, η (k + j) ^ 2
  have hR0 : ∀ j, 0 ≤ R j := fun j => tsum_nonneg fun k => sq_nonneg _
  have hRt : Tendsto R atTop (𝓝 0) := tendsto_sum_nat_add fun k => η k ^ 2
  -- a bound for the first column
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ n, |(a n : ℝ)| ≤ C * β ^ n := by
    obtain ⟨D, hD⟩ := h.tendsto_atTop_zero.bddAbove_range
    have hD' : ∀ n, |e n| ≤ D + 1 := fun n => by
      have h1 : e n ^ 2 ≤ D := hD ⟨n, rfl⟩
      nlinarith [sq_abs (e n), abs_nonneg (e n), sq_nonneg (|e n| - 1)]
    have hD0 : 0 ≤ D + 1 := (abs_nonneg _).trans (hD' 0)
    refine ⟨|lam| + (D + 1) + 1, by positivity, fun n => ?_⟩
    have h1 : (a n : ℝ) = lam * β ^ n - e n := by simp only [he]; ring
    have h2 : 1 ≤ β ^ n := one_le_pow₀ hβ.le
    calc _ ≤ |lam| * β ^ n + (D + 1) := by
          rw [h1]
          refine (abs_sub _ _).trans (add_le_add ?_ (hD' n))
          rw [abs_mul, abs_of_pos (by positivity : 0 < β ^ n)]
      _ ≤ _ := by nlinarith
  let x : ℕ → ℝ := fun n => (n + 1) * ∏ j ∈ range n, (β ^ 2 * R j)
  have hx0 : ∀ n, 0 ≤ x n := fun n =>
    mul_nonneg (by positivity) (prod_nonneg fun j _ => mul_nonneg (by positivity) (hR0 j))
  have hx : Tendsto x atTop (𝓝 0) := by
    refine (summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_).tendsto_atTop_zero
    have h1 : Tendsto (fun j => β ^ 2 * R j) atTop (𝓝 0) := by simpa using hRt.const_mul (β ^ 2)
    filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hn
    rw [Real.norm_of_nonneg (hx0 _), Real.norm_of_nonneg (hx0 _)]
    simp only [x]
    rw [prod_range_succ]
    set w := ∏ j ∈ range n, (β ^ 2 * R j)
    have hw : 0 ≤ w := prod_nonneg fun j _ => mul_nonneg (by positivity) (hR0 j)
    have h2 : w * (β ^ 2 * R n) ≤ w * (1 / 4) := mul_le_mul_of_nonneg_left hn.le hw
    push_cast
    calc _ ≤ ((n : ℝ) + 1 + 1) * (w * (1 / 4)) := by gcongr
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hbound : ∀ n : ℕ, ‖(Matrix.of fun i j : Fin (n + 1) => (a (i + j) : ℂ)).det‖ ^ 2
      ≤ C ^ 2 * x n := by
    intro n
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i =>
      Fin.cons (a i : ℂ) fun j : Fin n => (η (i + j) : ℂ)
    have hdet : (Matrix.of fun i j : Fin (n + 1) => (a (i + j) : ℂ)).det = B.det := by
      refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (β : ℂ)) (fun i => by simp [B])
        fun i j => ?_
      simp only [Matrix.of_apply, Fin.val_succ, B, Fin.cons_succ, Fin.val_castSucc, η]
      push_cast
      rw [show (i : ℕ) + ((j : ℕ) + 1) = i + j + 1 by ring]; ring
    rw [hdet, ← Matrix.det_transpose]
    refine (DiscriminantsAndCapacity.norm_det_sq_le _).trans ?_
    rw [Fin.prod_univ_succ]
    have e1 : ∑ i, ‖B.transpose 0 i‖ ^ 2 ≤ (n + 1) * (C * β ^ n) ^ 2 := by
      calc _ ≤ ∑ _i : Fin (n + 1), (C * β ^ n) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            have h2 : ‖B.transpose 0 i‖ = |(a i : ℝ)| := by
              rw [show B.transpose 0 i = (a i : ℂ) from rfl, Complex.norm_intCast]
            rw [h2]
            have h3 : β ^ (i : ℕ) ≤ β ^ n := pow_le_pow_right₀ hβ.le (by omega)
            have := hC i
            gcongr
            exact this.trans (by gcongr)
        _ = _ := by simp
    have e2 : ∀ j : Fin n, ∑ i, ‖B.transpose j.succ i‖ ^ 2 ≤ R j := by
      intro j
      have h2 : ∀ i, ‖B.transpose j.succ i‖ ^ 2 = η (i + j) ^ 2 := by
        intro i
        rw [show B.transpose j.succ i = (η (i + j) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      simp only [h2]
      rw [Fin.sum_univ_eq_sum_range (fun i => η (i + j) ^ 2) (n + 1)]
      exact ((summable_nat_add_iff (f := fun k => η k ^ 2) (j : ℕ)).2 hη).sum_le_tsum _
        fun k _ => sq_nonneg _
    calc _ ≤ (n + 1) * (C * β ^ n) ^ 2 * ∏ j : Fin n, R j := by
          refine mul_le_mul e1 (prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => by positivity)
            fun j _ => e2 j) (prod_nonneg fun j _ => sum_nonneg fun i _ => by positivity)
            (by positivity)
      _ = _ := by
          rw [Fin.prod_univ_eq_prod_range (fun j => R j) n]
          simp only [x, prod_mul_distrib, prod_const, card_range]
          ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := (squeeze_zero (fun n => by positivity) hbound (by simpa using hx.const_mul (C ^ 2))).sqrt
  simpa using h2

/-- The integers are eventually zero, so the determinants vanish from some point on. -/
lemma hankel_det_eq_zero {β lam : ℝ} (hβ : 1 < β) {a : ℕ → ℤ}
    (h : Summable fun n => (lam * β ^ n - a n) ^ 2) :
    ∃ N, ∀ n, N ≤ n → (Matrix.of fun i j : Fin (n + 1) => (a (i + j) : ℚ)).det = 0 := by
  have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (hankel_det_tendsto hβ h)).eventually
    (gt_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  set D : ℤ := (Matrix.of fun i j : Fin (n + 1) => a (i + j)).det with hD
  have h3 : (Matrix.of fun i j : Fin (n + 1) => (a (i + j) : ℂ)).det = (D : ℂ) := by
    rw [hD]; exact ((Int.castRingHom ℂ).map_det _).symm
  have h4 : (Matrix.of fun i j : Fin (n + 1) => (a (i + j) : ℚ)).det = (D : ℚ) := by
    rw [hD]; exact ((Int.castRingHom ℚ).map_det _).symm
  rw [h3, Complex.norm_intCast] at h2
  have h5 : |D| < 1 := by exact_mod_cast h2
  rw [h4, Int.abs_lt_one_iff.1 h5, Int.cast_zero]

/-- The linear functional with moments `a`. -/
noncomputable def moment (a : ℕ → ℚ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun n => LinearMap.lsmul ℚ ℚ (a n)

lemma moment_mul_X_pow (a : ℕ → ℚ) (Q : ℚ[X]) (j : ℕ) :
    moment a (Q * X ^ j) = ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * a (i + j) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial]
  simp [moment, Polynomial.lsum_apply, mul_comm]

/-- **Kronecker's criterion.** A rational sequence whose Hankel determinants vanish from some point
on satisfies a linear recurrence. -/
theorem exists_recurrence {a : ℕ → ℚ} {N : ℕ}
    (h : ∀ n, N ≤ n → (Matrix.of fun i j : Fin (n + 1) => a (i + j)).det = 0) :
    ∃ P : ℚ[X], P ≠ 0 ∧ ∀ j, ∑ i ∈ range (P.natDegree + 1), P.coeff i * a (i + j) = 0 := by
  classical
  -- nondegeneracy of the moment form below degree `n`
  let ND : ℕ → Prop := fun n => ∀ Q : ℚ[X], Q.degree < n → (∀ j < n, moment a (Q * X ^ j) = 0) →
    Q = 0
  have hdeg : ∀ n, N ≤ n → ¬ ND (n + 1) := by
    intro n hn hND
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (h n hn)
    set Q : ℚ[X] := ∑ i : Fin (n + 1), C (v i) * X ^ (i : ℕ) with hQ
    have hQd : Q.degree < (n + 1 : ℕ) := degree_sum_fin_lt v
    have hQ0 : Q = 0 := by
      refine hND Q hQd fun j hj => ?_
      have h1 := congrFun hv ⟨j, hj⟩
      rw [hQ, sum_mul, map_sum]
      rw [Matrix.mulVec, dotProduct] at h1
      rw [← show _ = (0 : ℚ) from h1]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial]
      simp [moment, Polynomial.lsum_apply, mul_comm, add_comm]
    refine hv0 (funext fun i => ?_)
    have h2 : Q.coeff i = v i := by
      rw [hQ, finsetSum_coeff]
      simp [coeff_C_mul, coeff_X_pow, Fin.val_inj]
    rw [← h2, hQ0]; simp
  have h0 : ND 0 := fun Q hQ _ => by
    rw [Nat.cast_zero] at hQ
    by_contra hne
    exact absurd (zero_le_degree_iff.2 hne) (not_le.2 hQ)
  set d := Nat.findGreatest ND N with hd
  have hdN : ND d := Nat.findGreatest_spec (P := ND) (Nat.zero_le N) h0
  have hgt : ∀ n, d < n → ¬ ND n := by
    intro n hn hND
    by_cases h1 : n ≤ N
    · exact Nat.findGreatest_is_greatest hn h1 hND
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h1)
      exact hdeg (N + k) (Nat.le_add_right _ _) hND
  have h1 := hgt (d + 1) (Nat.lt_succ_self d)
  simp only [ND] at h1
  push Not at h1
  obtain ⟨P, hPd, hP, hP0⟩ := h1
  have hPdeg : P.natDegree = d := by
    have h2 : P.natDegree < d + 1 := (natDegree_lt_iff_degree_lt hP0).2 hPd
    by_contra hne
    exact hP0 (hdN P ((natDegree_lt_iff_degree_lt hP0).1 (by omega)) fun j hj => hP j (by omega))
  refine ⟨P, hP0, fun j => ?_⟩
  rw [← moment_mul_X_pow]
  by_contra hj
  have hex : ∃ j, moment a (P * X ^ j) ≠ 0 := ⟨j, hj⟩
  set k := Nat.find hex with hk
  have hk1 : moment a (P * X ^ k) ≠ 0 := Nat.find_spec hex
  have hk2 : ∀ i < k, moment a (P * X ^ i) = 0 := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hdk : d < k := by
    by_contra hle
    exact hk1 (hP k (by omega))
  have h2 := hgt (k + 1) (by omega)
  simp only [ND] at h2
  push Not at h2
  obtain ⟨Q, hQd, hQ, hQ0⟩ := h2
  have hQk : Q.natDegree ≤ k := by have := (natDegree_lt_iff_degree_lt hQ0).2 hQd; omega
  have hdQ : d ≤ Q.natDegree := by
    by_contra hlt
    exact hQ0 (hdN Q ((natDegree_lt_iff_degree_lt hQ0).1 (by omega)) fun j hj => hQ j (by omega))
  -- division with remainder
  set A := Q / P with hA
  set R := Q % P with hR
  have hdiv : P * A + R = Q := EuclideanDomain.div_add_mod Q P
  have hRd : R.degree < d := by
    have := EuclideanDomain.mod_lt Q hP0
    rw [← hPdeg, ← degree_eq_natDegree hP0]; exact this
  have hA0 : A ≠ 0 := by
    rintro h0
    rw [h0, mul_zero, zero_add] at hdiv
    rw [← hdiv] at hdQ
    by_cases hR0 : R = 0
    · exact hQ0 (by rw [← hdiv, hR0])
    · have := (natDegree_lt_iff_degree_lt hR0).2 hRd; omega
  have hAd : A.natDegree = Q.natDegree - d := by
    have h3 := degree_add_div (p := Q) hP0 (by
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hQ0, hPdeg]; exact_mod_cast hdQ)
    rw [← hA, degree_eq_natDegree hP0, degree_eq_natDegree hA0, degree_eq_natDegree hQ0, hPdeg] at h3
    have h4 : d + A.natDegree = Q.natDegree := by exact_mod_cast h3
    omega
  set f := A.natDegree with hf
  have hexp : ∀ j, moment a (P * A * X ^ j)
      = ∑ i ∈ range (f + 1), A.coeff i * moment a (P * X ^ (i + j)) := by
    intro j
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow, mul_sum, sum_mul, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show P * (C (A.coeff i) * X ^ i) * X ^ j = A.coeff i • (P * X ^ (i + j)) by
      rw [smul_eq_C_mul, pow_add]; ring, map_smul, smul_eq_mul]
  have hR0 : R = 0 := by
    refine hdN R hRd fun j hj => ?_
    have h3 : moment a (R * X ^ j) = moment a (Q * X ^ j) - moment a (P * A * X ^ j) := by
      rw [← map_sub]; congr 1; rw [← hdiv]; ring
    rw [h3, hQ j (by omega), hexp, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [hk2 (i + j) (by omega), mul_zero]
  have h3 := hexp (k - f)
  rw [sum_range_succ, sum_eq_zero fun i hi => by
    rw [mem_range] at hi; rw [hk2 _ (by omega), mul_zero], zero_add,
    show f + (k - f) = k by omega] at h3
  rw [hR0, add_zero] at hdiv
  rw [hdiv, hQ _ (by omega)] at h3
  exact mul_ne_zero (leadingCoeff_ne_zero.2 hA0) hk1 h3.symm

end PisotRajchmanNormality
