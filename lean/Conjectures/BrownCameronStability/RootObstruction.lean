import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse

/-! Deterministic root obstruction: a real polynomial of degree `k ≥ 3` with positive leading
coefficient and all complex zeros in the closed left half-plane satisfies
`a_{k-1} a_{k-2} ≥ a_k a_{k-3}`. -/

open Polynomial

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace BrownCameronStability

/-- The low-coefficient condition preserved under multiplication. -/
def LowGood (Q : ℝ[X]) : Prop :=
  0 ≤ Q.coeff 0 ∧ 0 ≤ Q.coeff 1 ∧ 0 ≤ Q.coeff 2 ∧ 0 ≤ Q.coeff 3 ∧
    Q.coeff 0 * Q.coeff 3 ≤ Q.coeff 1 * Q.coeff 2

lemma coeff_mul_zero' (A B : ℝ[X]) : (A * B).coeff 0 = A.coeff 0 * B.coeff 0 := by
  simp [coeff_mul]

lemma coeff_mul_one' (A B : ℝ[X]) :
    (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.sum_antidiagonal_succ]

lemma coeff_mul_two' (A B : ℝ[X]) :
    (A * B).coeff 2 = A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.sum_antidiagonal_succ]; ring 

lemma coeff_mul_three' (A B : ℝ[X]) :
    (A * B).coeff 3 = A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 + A.coeff 2 * B.coeff 1
      + A.coeff 3 * B.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.sum_antidiagonal_succ]; ring 

lemma LowGood.mul {A B : ℝ[X]} (hA : LowGood A) (hB : LowGood B) : LowGood (A * B) := by
  obtain ⟨a0, a1, a2, a3, ha⟩ := hA
  obtain ⟨b0, b1, b2, b3, hb⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_mul_zero']; positivity
  · rw [coeff_mul_one']; positivity
  · rw [coeff_mul_two']; positivity
  · rw [coeff_mul_three']; positivity
  · rw [coeff_mul_zero', coeff_mul_one', coeff_mul_two', coeff_mul_three']
    have key : (A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0) *
        (A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0) -
        A.coeff 0 * B.coeff 0 * (A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 +
          A.coeff 2 * B.coeff 1 + A.coeff 3 * B.coeff 0) =
        A.coeff 0 ^ 2 * (B.coeff 1 * B.coeff 2 - B.coeff 0 * B.coeff 3) +
        B.coeff 0 ^ 2 * (A.coeff 1 * A.coeff 2 - A.coeff 0 * A.coeff 3) +
        A.coeff 0 * A.coeff 1 * B.coeff 1 ^ 2 + A.coeff 1 ^ 2 * B.coeff 0 * B.coeff 1 := by ring
    have h1 : 0 ≤ A.coeff 0 ^ 2 * (B.coeff 1 * B.coeff 2 - B.coeff 0 * B.coeff 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ B.coeff 0 ^ 2 * (A.coeff 1 * A.coeff 2 - A.coeff 0 * A.coeff 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ A.coeff 0 * A.coeff 1 * B.coeff 1 ^ 2 + A.coeff 1 ^ 2 * B.coeff 0 * B.coeff 1 := by
      positivity
    linarith

/-- Every complex zero of the real polynomial `P` lies in the closed left half-plane. -/
def ClosedLeftRoots (P : ℝ[X]) : Prop := ∀ z : ℂ, aeval z P = 0 → z.re ≤ 0

lemma lowGood_reverse_aux (d : ℕ) : ∀ P : ℝ[X], P.natDegree = d → 0 < P.leadingCoeff →
    ClosedLeftRoots P → LowGood P.reverse := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P hdeg hlead hroots
  have hP0 : P ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlead; exact lt_irrefl _ hlead
  -- generic step: P = D * Q with D monic, LowGood D.reverse, roots of Q are roots of P
  have step : ∀ D Q : ℝ[X], P = D * Q → D.Monic → 0 < D.natDegree → LowGood D.reverse →
      LowGood P.reverse := by
    intro D Q hPDQ hDm hDdeg hDgood
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hPDQ; exact hP0 hPDQ
    have hlc : Q.leadingCoeff = P.leadingCoeff := by
      rw [hPDQ, leadingCoeff_mul, hDm.leadingCoeff, one_mul]
    have hdegQ : Q.natDegree < d := by
      rw [← hdeg, hPDQ, natDegree_mul hDm.ne_zero hQ0]; omega
    have hQgood := ih _ hdegQ Q rfl (hlc ▸ hlead) (by
      intro z hz
      apply hroots z
      rw [hPDQ, map_mul, hz, mul_zero])
    rw [hPDQ, reverse_mul_of_domain]
    exact hDgood.mul hQgood
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- constant polynomial
    subst hd
    rw [eq_C_of_natDegree_eq_zero hdeg] at hlead ⊢
    rw [leadingCoeff_C] at hlead
    have : (C (P.coeff 0)).reverse = C (P.coeff 0) := by
      simp [reverse]
    rw [this]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_C, hlead.le]
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z P = 0 :=
      IsAlgClosed.exists_aeval_eq_zero _ P (by
        rw [degree_eq_natDegree hP0, hdeg]; exact_mod_cast hd.ne')
    have hre := hroots z hz
    by_cases him : z.im = 0
    · -- real root
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hroot : IsRoot P z.re := by
        have : aeval ((z.re : ℂ)) P = ((eval z.re P : ℝ) : ℂ) := aeval_ofReal P z.re
        rw [← hzr, hz] at this
        exact_mod_cast this.symm
      obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
      refine step _ Q hQ (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; norm_num) ?_
      have hd1 : (X - C z.re).natDegree = 1 := natDegree_X_sub_C _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [coeff_reverse, hd1, revAt_le, coeff_X, coeff_C, revAt, hre]
    · obtain ⟨Q, hQ⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero P hz him
      have hw0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      obtain ⟨w, hw⟩ : ∃ w, ‖z‖ ^ 2 = w := ⟨_, rfl⟩
      rw [hw] at hQ hw0
      have hmon : (X ^ 2 - C (2 * z.re) * X + C w : ℝ[X]).Monic := by
        apply Monic.add_of_left
        · apply Monic.sub_of_left (monic_X_pow 2)
          rw [degree_X_pow]
          calc degree (C (2 * z.re) * X) ≤ 1 := degree_C_mul_X_le _
            _ < 2 := by norm_num
        · rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
          · calc degree (C w) ≤ 0 := degree_C_le
              _ < 2 := by norm_num
          · rw [degree_X_pow]
            calc degree (C (2 * z.re) * X) ≤ 1 := degree_C_mul_X_le _
              _ < 2 := by norm_num
      have hd2 : (X ^ 2 - C (2 * z.re) * X + C w : ℝ[X]).natDegree = 2 := by
        have := natDegree_quadratic (R := ℝ) (a := 1) (b := -(2 * z.re)) (c := w) one_ne_zero
        convert this using 2
        simp [sub_eq_add_neg]
      refine step _ Q hQ hmon (by rw [hd2]; norm_num) ?_
      set D : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C w with hD
      have c0 : D.reverse.coeff 0 = 1 := by
        rw [coeff_reverse, hd2, revAt_le (by norm_num)]; simp [hD, coeff_X, coeff_C]
      have c1 : D.reverse.coeff 1 = -(2 * z.re) := by
        rw [coeff_reverse, hd2, revAt_le (by norm_num)]; simp [hD, coeff_X, coeff_C]
      have c2 : D.reverse.coeff 2 = w := by
        rw [coeff_reverse, hd2, revAt_le (by norm_num)]; simp [hD, coeff_X, coeff_C]
      have c3 : D.reverse.coeff 3 = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have := reverse_natDegree_le D
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [c0, c1, c2, c3] <;>
        nlinarith

theorem lowGood_reverse (P : ℝ[X]) (hlead : 0 < P.leadingCoeff) (hroots : ClosedLeftRoots P) :
    LowGood P.reverse :=
  lowGood_reverse_aux _ P rfl hlead hroots

/-- **Deterministic root obstruction.** -/
theorem coeff_ineq_of_closedLeftRoots (P : ℝ[X]) (k : ℕ) (hk : 3 ≤ k) (hdeg : P.natDegree = k)
    (hlead : 0 < P.leadingCoeff) (hroots : ClosedLeftRoots P) :
    P.coeff k * P.coeff (k - 3) ≤ P.coeff (k - 1) * P.coeff (k - 2) := by
  obtain ⟨-, -, -, -, h⟩ := lowGood_reverse P hlead hroots
  simp only [coeff_reverse, hdeg] at h
  rw [revAt_le (by omega), revAt_le (by omega), revAt_le (by omega), revAt_le (by omega)] at h
  simpa using h

/-- Contrapositive form: a strict violation forces a zero with positive real part. -/
theorem exists_root_re_pos_of_coeff_lt (P : ℝ[X]) (k : ℕ) (hk : 3 ≤ k) (hdeg : P.natDegree = k)
    (hlead : 0 < P.leadingCoeff)
    (hlt : P.coeff (k - 1) * P.coeff (k - 2) < P.coeff k * P.coeff (k - 3)) :
    ∃ z : ℂ, aeval z P = 0 ∧ 0 < z.re := by
  by_contra h
  push Not at h
  have := coeff_ineq_of_closedLeftRoots P k hk hdeg hlead (fun z hz => h z hz)
  linarith

end BrownCameronStability
