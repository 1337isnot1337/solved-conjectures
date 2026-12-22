import Mathlib
import Definitions.Def_Prove2MeVishnyakovaWeightedRootDisk

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/VishnyakovaPolarization.lean, VishnyakovaBinomial.lean,
VishnyakovaReflection.lean, VishnyakovaRootRadius.lean, VishnyakovaJacobi.lean and
VishnyakovaDisk.lean, curated by OpenAI Codex and Cinna Davis (investigation issue #182). The
written proof extends the equal-parameter tridiagonal argument of the 7 October 2026 interpolation
report in 10m-u/open-problems-catalog, which it credits. The conjecture is A. Vishnyakova's
outer-radius conjecture for polynomials with totally positive samples. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: imports, `module` and `public section` lines removed and each module wrapped
in a `section`; no other change to the source. The namespace `VishnyakovaBridge` and the final
theorem `solution` are new: they show that evaluating the platform's `interpolation` is the
repository's coefficient pairing with `parameterPolynomial (List.ofFn a)`, then apply
`source_root_disk`.
-/

-- ===== from lean/Conjectures/VishnyakovaPolarization.lean =====
section
/-!
# A polar-derivative stability lemma

The half-plane part of the polarization argument needed for Vishnyakova's
root-radius theorem is proved directly from the roots of a complex polynomial.
No Grace--Walsh--Szegő or Hurwitz theorem is taken as an assumption.
-/


namespace VishnyakovaRootRadius

open Polynomial
open scoped BigOperators

private theorem multiset_sum_square_identity (s : Multiset ℝ) (a b : ℝ) :
    (s.map (fun x => (a * x - b) ^ 2)).sum =
      a ^ 2 * (s.map (fun x => x ^ 2)).sum - 2 * a * b * s.sum +
        (s.card : ℝ) * b ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem multiset_sum_sq_le (s : Multiset ℝ) :
    s.sum ^ 2 ≤ (s.card : ℝ) * (s.map (fun x => x ^ 2)).sum := by
  by_cases hs : s = 0
  · simp [hs]
  have hc : (0 : ℝ) < s.card := by
    exact_mod_cast Multiset.card_pos.mpr hs
  have hn : 0 ≤ (s.map (fun x => ((s.card : ℝ) * x - s.sum) ^ 2)).sum := by
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    positivity
  rw [multiset_sum_square_identity] at hn
  have heq : (s.card : ℝ) ^ 2 * (s.map (fun x => x ^ 2)).sum -
      2 * (s.card : ℝ) * s.sum * s.sum + (s.card : ℝ) * s.sum ^ 2 =
      (s.card : ℝ) * ((s.card : ℝ) * (s.map (fun x => x ^ 2)).sum - s.sum ^ 2) := by
    ring
  rw [heq] at hn
  have := nonneg_of_mul_nonneg_right hn hc
  linarith

/-- Cauchy--Schwarz for a complex multiset, retaining root multiplicities. -/
theorem normSq_multiset_sum_le (s : Multiset ℂ) :
    Complex.normSq s.sum ≤ (s.card : ℝ) * (s.map Complex.normSq).sum := by
  have hre := multiset_sum_sq_le (s.map Complex.re)
  have him := multiset_sum_sq_le (s.map Complex.im)
  have hre' : (s.map Complex.re).sum = s.sum.re :=
    (map_multiset_sum Complex.reAddGroupHom s).symm
  have him' : (s.map Complex.im).sum = s.sum.im :=
    (map_multiset_sum Complex.imAddGroupHom s).symm
  have hnorm : (s.map Complex.normSq).sum =
      (s.map (fun z => z.re ^ 2)).sum + (s.map (fun z => z.im ^ 2)).sum := by
    change (s.map (fun z => Complex.normSq z)).sum = _
    simp only [Complex.normSq_apply, ← pow_two, Multiset.sum_map_add]
  simp only [Multiset.card_map, Multiset.map_map, Function.comp_def, hre', him'] at hre him
  rw [hnorm, Complex.normSq_apply]
  nlinarith

/-- A polynomial has no zeros on the closed upper half-plane. -/
def ClosedUpperStable (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0

theorem ClosedUpperStable.ne_zero {p : ℂ[X]} (hp : ClosedUpperStable p) : p ≠ 0 := by
  intro h
  have := hp 0 (by simp)
  simp [h] at this

theorem ClosedUpperStable.root_im_neg {p : ℂ[X]} (hp : ClosedUpperStable p)
    {r : ℂ} (hr : r ∈ p.roots) : r.im < 0 := by
  by_contra hn
  exact hp r (le_of_not_gt hn) ((Polynomial.mem_roots hp.ne_zero).mp hr)

private theorem inverse_half_plane_bound (z r : ℂ) (hz : 0 ≤ z.im) (hr : r.im < 0) :
    z.im * Complex.normSq (z - r)⁻¹ < -((z - r)⁻¹).im := by
  have hne : z - r ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.zero_im] at h'
    linarith
  have hnorm : 0 < Complex.normSq (z - r) := Complex.normSq_pos.mpr hne
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, neg_div, neg_neg]
  rw [← div_eq_mul_inv]
  exact (div_lt_div_iff_of_pos_right hnorm).mpr (by linarith)

/-- Polar differentiation at a real point preserves nonvanishing on the
closed upper half-plane.  The integer `n` may exceed the polynomial's degree.
This is the special stability statement required to successively specialize
a symmetric multiaffine polynomial at arbitrary real parameters. -/
theorem ClosedUpperStable.polar_derivative {p : ℂ[X]} (hp : ClosedUpperStable p)
    (a : ℝ) (n : ℕ) (hn : 0 < n) (hdeg : p.natDegree ≤ n) :
    ClosedUpperStable (Polynomial.C (n : ℂ) * p +
      (Polynomial.C (a : ℂ) - Polynomial.X) * p.derivative) := by
  intro z hz hzero
  let s : Multiset ℂ := p.roots.map (fun r => (z - r)⁻¹)
  let S : ℂ := s.sum
  have hpz : p.eval z ≠ 0 := hp z hz
  have hder : p.derivative.eval z = p.eval z * S := by
    simpa [S, s, one_div] using
      (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum hpz
  have hmul : (z - (a : ℂ)) * S = (n : ℂ) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X] at hzero
    rw [hder] at hzero
    have hc : p.eval z * ((z - (a : ℂ)) * S - (n : ℂ)) = 0 := by
      linear_combination -hzero
    have h := (mul_eq_zero.mp hc).resolve_left hpz
    exact sub_eq_zero.mp h
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : s ≠ 0 := by
    intro hs
    have hS : S = 0 := by simp [S, hs]
    rw [hS, mul_zero] at hmul
    have h := congrArg Complex.re hmul
    simp only [Complex.zero_re, Complex.natCast_re] at h
    linarith
  have hcard : s.card ≤ n := by
    simpa [s, (IsAlgClosed.splits p).natDegree_eq_card_roots] using hdeg
  have hpoint : ∀ w ∈ s, z.im * Complex.normSq w < -w.im := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    exact inverse_half_plane_bound z r hz (hp.root_im_neg hr)
  have hsum := Multiset.sum_lt_sum_of_nonempty hs hpoint
  have him : (s.map (fun w => -w.im)).sum = -S.im := by
    rw [Multiset.sum_map_neg]
    exact congrArg Neg.neg (map_multiset_sum Complex.imAddGroupHom s).symm
  have hbound : z.im * (s.map Complex.normSq).sum < -S.im := by
    simpa only [Multiset.sum_map_mul_left, him] using hsum
  have hcauchy : Complex.normSq S ≤ (n : ℝ) * (s.map Complex.normSq).sum := by
    apply (normSq_multiset_sum_le s).trans
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hcard
    · apply Multiset.sum_nonneg
      intro w hw
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
      exact Complex.normSq_nonneg r
  have hmulre : (z.re - a) * S.re - z.im * S.im = n := by
    simpa using congrArg Complex.re hmul
  have hmulim : (z.re - a) * S.im + z.im * S.re = 0 := by
    simpa using congrArg Complex.im hmul
  have hid : (n : ℝ) * (-S.im) = z.im * Complex.normSq S := by
    rw [Complex.normSq_apply]
    linear_combination S.im * hmulre - S.re * hmulim
  have hstrict := mul_lt_mul_of_pos_left hbound hnreal
  have hweak := mul_le_mul_of_nonneg_left hcauchy hz
  rw [hid] at hstrict
  nlinarith only [hstrict, hweak]

/-- The diagonal of the symmetric multiaffine polynomial with elementary
symmetric coefficients `c`. -/
noncomputable def diagonalPolynomial (n : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((n.choose k : ℂ) * c k) * Polynomial.X ^ k

theorem diagonalPolynomial_coeff (n : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    (diagonalPolynomial n c).coeff k = (n.choose k : ℂ) * c k := by
  classical
  unfold diagonalPolynomial
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    simp [Ne.symm hjk]
  · intro hk
    have hnk : n < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt hnk]

theorem diagonalPolynomial_natDegree (n : ℕ) (c : ℕ → ℂ) :
    (diagonalPolynomial n c).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [diagonalPolynomial_coeff, Nat.choose_eq_zero_of_lt hk]
  simp

private theorem coeff_X_derivative (p : ℂ[X]) (k : ℕ) :
    (Polynomial.X * p.derivative).coeff k = (k : ℂ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private theorem polar_coefficient (p : ℂ[X]) (a : ℂ) (n k : ℕ) :
    (Polynomial.C (n : ℂ) * p +
      (Polynomial.C a - Polynomial.X) * p.derivative).coeff k =
        ((n : ℂ) - (k : ℂ)) * p.coeff k +
          a * ((k : ℂ) + 1) * p.coeff (k + 1) := by
  rw [sub_mul, ← add_sub_assoc]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, coeff_X_derivative]
  ring

theorem polar_diagonal_identity (n : ℕ) (c : ℕ → ℂ) (a : ℂ) :
    Polynomial.C ((n + 1 : ℕ) : ℂ) * diagonalPolynomial (n + 1) c +
      (Polynomial.C a - Polynomial.X) * (diagonalPolynomial (n + 1) c).derivative =
    Polynomial.C ((n + 1 : ℕ) : ℂ) *
      diagonalPolynomial n (fun k => c k + a * c (k + 1)) := by
  ext k
  rw [polar_coefficient, Polynomial.coeff_C_mul]
  simp only [diagonalPolynomial_coeff]
  by_cases hk : k ≤ n + 1
  · have hA : ((n + 1).choose k : ℂ) * ((n + 1 - k : ℕ) : ℂ) =
        (n.choose k : ℂ) * ((n + 1 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.choose_mul_succ_eq n k).symm
    have hB : ((n + 1).choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (n.choose k : ℂ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    rw [Nat.cast_sub hk] at hA
    push_cast at hA hB ⊢
    linear_combination c k * hA + a * c (k + 1) * hB
  · have hk' : n + 1 < k := lt_of_not_ge hk
    rw [Nat.choose_eq_zero_of_lt hk',
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

/-- Successive real specialization of a symmetric multiaffine polynomial,
written in the elementary symmetric basis. -/
noncomputable def realPolarValue (c : ℕ → ℂ) : List ℝ → ℂ
  | [] => c 0
  | a :: as => realPolarValue (fun k => c k + (a : ℂ) * c (k + 1)) as

/-- A direct special case of polarization: a diagonal with no zeros on the
closed upper half-plane has no zero at any independent real parameter vector.
This proof iterates the proved polar-derivative theorem. -/
theorem realPolarValue_ne_zero (as : List ℝ) (c : ℕ → ℂ)
    (hp : ClosedUpperStable (diagonalPolynomial as.length c)) :
    realPolarValue c as ≠ 0 := by
  induction as generalizing c with
  | nil =>
    have h := hp 0 (by simp)
    simpa [realPolarValue, diagonalPolynomial] using h
  | cons a as ih =>
    have hlen : (a :: as).length = as.length + 1 := rfl
    rw [hlen] at hp
    have hpolar := hp.polar_derivative a (as.length + 1) (by omega)
      (diagonalPolynomial_natDegree (as.length + 1) c)
    rw [polar_diagonal_identity] at hpolar
    apply ih
    intro z hz hzero
    have h := hpolar z hz
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hzero, mul_zero, ne_eq,
      not_true_eq_false] at h

end VishnyakovaRootRadius
end

-- ===== from lean/Conjectures/VishnyakovaBinomial.lean =====
section
/-!
# Binomial algebra for Vishnyakova's transformed polynomials

The finite binomial transform and its three-term recurrence are proved from a
one-step recurrence for the original falling/rising-factorial coefficients.
-/


namespace VishnyakovaRootRadius

open Polynomial
open scoped BigOperators

/-- The binomial transform, defined by the finite operator `(t + shift)^n`. -/
noncomputable def binomialValue (c : ℕ → ℂ) (t : ℂ) : ℕ → ℂ
  | 0 => c 0
  | n + 1 => t * binomialValue c t n + binomialValue (fun k => c (k + 1)) t n

theorem binomialValue_add (c d : ℕ → ℂ) (t : ℂ) (n : ℕ) :
    binomialValue (fun k => c k + d k) t n =
      binomialValue c t n + binomialValue d t n := by
  induction n generalizing c d with
  | zero => simp [binomialValue]
  | succ n ih =>
    simp only [binomialValue, ih]
    ring

theorem binomialValue_mul (a : ℂ) (c : ℕ → ℂ) (t : ℂ) (n : ℕ) :
    binomialValue (fun k => a * c k) t n = a * binomialValue c t n := by
  induction n generalizing c with
  | zero => simp [binomialValue]
  | succ n ih =>
    simp only [binomialValue, ih]
    ring

theorem binomialValue_index_mul (c : ℕ → ℂ) (t : ℂ) (n : ℕ) :
    binomialValue (fun k => (k : ℂ) * c k) t (n + 1) =
      ((n + 1 : ℕ) : ℂ) * binomialValue (fun k => c (k + 1)) t n := by
  induction n generalizing c with
  | zero => simp [binomialValue]
  | succ n ih =>
    have hfun : (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * c (k + 1)) =
        (fun k : ℕ => (k : ℂ) * c (k + 1) + c (k + 1)) := by
      funext k
      push_cast
      ring
    rw [binomialValue, ih, hfun, binomialValue_add, ih]
    rw [binomialValue]
    push_cast
    ring

/-- The three-term recurrence before multiplication by the rising-factorial
normalization.  It holds for every coefficient sequence satisfying the stated
one-step identity. -/
theorem binomial_three_term (beta z t : ℂ) (c : ℕ → ℂ)
    (hc : ∀ k : ℕ, (beta + (k : ℂ)) * c (k + 1) = (z - (k : ℂ)) * c k)
    (n : ℕ) :
    (beta + ((n + 1 : ℕ) : ℂ)) * binomialValue c t (n + 2) =
      (z - ((n + 1 : ℕ) : ℂ) +
        (2 * ((n + 1 : ℕ) : ℂ) + beta) * t) * binomialValue c t (n + 1) +
      t * (1 - t) * ((n + 1 : ℕ) : ℂ) * binomialValue c t n := by
  have hfun : (fun k => z * c k) =
      (fun k => beta * c (k + 1) + (k : ℂ) * c (k + 1) + (k : ℂ) * c k) := by
    funext k
    linear_combination -hc k
  have he : z * binomialValue c t (n + 1) =
      beta * binomialValue (fun k => c (k + 1)) t (n + 1) +
      ((n + 1 : ℕ) : ℂ) * binomialValue (fun k => c (k + 1 + 1)) t n +
      ((n + 1 : ℕ) : ℂ) * binomialValue (fun k => c (k + 1)) t n := by
    rw [← binomialValue_mul, hfun, binomialValue_add, binomialValue_add,
      binomialValue_mul, binomialValue_index_mul, binomialValue_index_mul]
  have h0 : binomialValue c t (n + 1) =
      t * binomialValue c t n + binomialValue (fun k => c (k + 1)) t n := rfl
  have h1 : binomialValue c t (n + 2) =
      t * binomialValue c t (n + 1) +
        binomialValue (fun k => c (k + 1)) t (n + 1) := rfl
  have h2 : binomialValue (fun k => c (k + 1)) t (n + 1) =
      t * binomialValue (fun k => c (k + 1)) t n +
        binomialValue (fun k => c (k + 1 + 1)) t n := rfl
  linear_combination -he + (beta + ((n + 1 : ℕ) : ℂ)) * h1 +
    ((n + 1 : ℕ) : ℂ) * h2 + ((n + 1 : ℕ) : ℂ) * (1 - t) * h0

/-- Apply a prescribed coefficient sequence to a literal polynomial. -/
noncomputable def coefficientPairing (c : ℕ → ℂ) (p : ℂ[X]) : ℂ :=
  p.sum (fun k a => a * c k)

theorem coefficientPairing_add (c : ℕ → ℂ) (p q : ℂ[X]) :
    coefficientPairing c (p + q) = coefficientPairing c p + coefficientPairing c q := by
  unfold coefficientPairing
  apply Polynomial.sum_add_index <;> intros <;> simp [add_mul]

theorem coefficientPairing_monomial (c : ℕ → ℂ) (k : ℕ) (a : ℂ) :
    coefficientPairing c (Polynomial.monomial k a) = a * c k := by
  simp [coefficientPairing]

theorem coefficientPairing_one (c : ℕ → ℂ) : coefficientPairing c 1 = c 0 := by
  simpa only [Polynomial.monomial_zero_left, Polynomial.C_1, one_mul] using
    coefficientPairing_monomial c 0 1

theorem coefficientPairing_C_mul (c : ℕ → ℂ) (p : ℂ[X]) (a : ℂ) :
    coefficientPairing c (Polynomial.C a * p) = a * coefficientPairing c p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, coefficientPairing_add, hp, hq, coefficientPairing_add]; ring
  | monomial k b =>
    rw [Polynomial.C_mul_monomial, coefficientPairing_monomial, coefficientPairing_monomial]
    ring

theorem coefficientPairing_X_mul (c : ℕ → ℂ) (p : ℂ[X]) :
    coefficientPairing c (Polynomial.X * p) =
      coefficientPairing (fun k => c (k + 1)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, coefficientPairing_add, hp, hq, coefficientPairing_add]
  | monomial k b =>
    rw [Polynomial.X_mul_monomial, coefficientPairing_monomial, coefficientPairing_monomial]

theorem coefficientPairing_linear_mul (c : ℕ → ℂ) (p : ℂ[X]) (a : ℂ) :
    coefficientPairing c ((Polynomial.C a + Polynomial.X) * p) =
      a * coefficientPairing c p + coefficientPairing (fun k => c (k + 1)) p := by
  rw [add_mul, coefficientPairing_add, coefficientPairing_C_mul, coefficientPairing_X_mul]

theorem binomialValue_eq_pairing (c : ℕ → ℂ) (t : ℂ) (n : ℕ) :
    binomialValue c t n =
      coefficientPairing c ((Polynomial.C t + Polynomial.X) ^ n) := by
  induction n generalizing c with
  | zero => simp [binomialValue, coefficientPairing_one]
  | succ n ih =>
    rw [binomialValue, ih, ih, pow_succ', coefficientPairing_linear_mul]

theorem coefficientPairing_sum_range (c : ℕ → ℂ) (p : ℂ[X]) (n : ℕ)
    (hdeg : p.natDegree ≤ n) :
    coefficientPairing c p = ∑ k ∈ Finset.range (n + 1), p.coeff k * c k := by
  classical
  apply Polynomial.sum_eq_of_subset
  · intro k; simp
  · intro k hk
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hk)).trans hdeg)

theorem binomialValue_sum (c : ℕ → ℂ) (t : ℂ) (n : ℕ) :
    binomialValue c t n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * c k * t ^ (n - k) := by
  have hdeg : ((Polynomial.C t + Polynomial.X) ^ n : ℂ[X]).natDegree ≤ n := by
    calc
      _ ≤ n * (Polynomial.C t + Polynomial.X : ℂ[X]).natDegree :=
        Polynomial.natDegree_pow_le
      _ = n := by rw [add_comm, Polynomial.natDegree_X_add_C, mul_one]
  rw [binomialValue_eq_pairing, coefficientPairing_sum_range c _ n hdeg]
  apply Finset.sum_congr rfl
  intro k hk
  rw [add_comm (Polynomial.C t), Polynomial.coeff_X_add_C_pow]
  ring

theorem diagonalPolynomial_eval_binomial (c : ℕ → ℂ) (n : ℕ) (t : ℂ) :
    (diagonalPolynomial n (fun k => c (n - k))).eval t = binomialValue c t n := by
  classical
  rw [binomialValue_sum]
  unfold diagonalPolynomial
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have href := Finset.sum_range_reflect
    (fun k => (n.choose k : ℂ) * c k * t ^ (n - k)) (n + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [← href]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]

theorem realPolarValue_add (as : List ℝ) (c d : ℕ → ℂ) :
    realPolarValue (fun k => c k + d k) as =
      realPolarValue c as + realPolarValue d as := by
  induction as generalizing c d with
  | nil => simp [realPolarValue]
  | cons a as ih =>
    simp only [realPolarValue]
    have hfun : (fun k => c k + d k + (a : ℂ) * (c (k + 1) + d (k + 1))) =
        (fun k => (c k + (a : ℂ) * c (k + 1)) + (d k + (a : ℂ) * d (k + 1))) := by
      funext k; ring
    rw [hfun, ih]

theorem realPolarValue_mul (as : List ℝ) (a : ℂ) (c : ℕ → ℂ) :
    realPolarValue (fun k => a * c k) as = a * realPolarValue c as := by
  induction as generalizing c with
  | nil => simp [realPolarValue]
  | cons b as ih =>
    simp only [realPolarValue]
    have hfun : (fun k => a * c k + (b : ℂ) * (a * c (k + 1))) =
        (fun k => a * (c k + (b : ℂ) * c (k + 1))) := by
      funext k; ring
    rw [hfun, ih]

theorem realPolarValue_congr (as : List ℝ) (c d : ℕ → ℂ)
    (hc : ∀ k, k ≤ as.length → c k = d k) :
    realPolarValue c as = realPolarValue d as := by
  induction as generalizing c d with
  | nil => exact hc 0 (by simp)
  | cons a as ih =>
    apply ih
    intro k hk
    rw [hc k (by simp only [List.length_cons]; omega),
      hc (k + 1) (by simp only [List.length_cons]; omega)]

/-- The source's monic polynomial with roots `-a_i`. -/
noncomputable def parameterPolynomial (as : List ℝ) : ℂ[X] :=
  (as.map (fun a => Polynomial.C (a : ℂ) + Polynomial.X)).prod

/-- The recursive specialization is exactly coefficient pairing with the
literal product of linear factors. -/
theorem coefficientPairing_product (as : List ℝ) (c : ℕ → ℂ) :
    coefficientPairing c (parameterPolynomial as) =
      realPolarValue (fun k => c (as.length - k)) as := by
  induction as generalizing c with
  | nil => simp [parameterPolynomial, realPolarValue, coefficientPairing_one]
  | cons a as ih =>
    have hp : parameterPolynomial (a :: as) =
        (Polynomial.C (a : ℂ) + Polynomial.X) * parameterPolynomial as := by
      simp [parameterPolynomial]
    rw [hp, coefficientPairing_linear_mul, ih, ih]
    simp only [List.length_cons, realPolarValue]
    have hfun :
        realPolarValue (fun k => c (as.length + 1 - k) +
          (a : ℂ) * c (as.length + 1 - (k + 1))) as =
        realPolarValue (fun k => c (as.length - k + 1) +
          (a : ℂ) * c (as.length - k)) as := by
      apply realPolarValue_congr
      intro k hk
      rw [show as.length + 1 - k = as.length - k + 1 by omega,
        show as.length + 1 - (k + 1) = as.length - k by omega]
    rw [hfun, realPolarValue_add, realPolarValue_mul]
    ring

/-- Arbitrary independent real parameters inherit the proved diagonal
nonvanishing statement.  All polynomial definitions are literal. -/
theorem coefficientPairing_product_ne_zero (as : List ℝ) (c : ℕ → ℂ)
    (hdiag : ∀ t : ℂ, 0 ≤ t.im → binomialValue c t as.length ≠ 0) :
    coefficientPairing c (parameterPolynomial as) ≠ 0 := by
  rw [coefficientPairing_product]
  apply realPolarValue_ne_zero
  intro t ht
  rw [diagonalPolynomial_eval_binomial]
  exact hdiag t ht

/-- The normalized falling-factorial coefficients in the definition of
`L_beta` from the source. -/
noncomputable def fallingProduct (z : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (z - (k : ℂ))

noncomputable def risingProduct (beta : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (beta + (k : ℝ))

theorem risingProduct_succ (beta : ℝ) (n : ℕ) :
    risingProduct beta (n + 1) = risingProduct beta n * (beta + (n : ℝ)) :=
  Finset.prod_range_succ _ _

theorem fallingProduct_succ (z : ℂ) (n : ℕ) :
    fallingProduct z (n + 1) = fallingProduct z n * (z - (n : ℂ)) :=
  Finset.prod_range_succ _ _

noncomputable def sourceCoefficient (beta : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  fallingProduct z n / (risingProduct beta n : ℂ)

theorem risingProduct_pos (beta : ℝ) (hbeta : 0 < beta) (n : ℕ) :
    0 < risingProduct beta n := by
  apply Finset.prod_pos
  intro k hk
  exact add_pos_of_pos_of_nonneg hbeta (Nat.cast_nonneg k)

theorem risingProduct_one (n : ℕ) : risingProduct 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [risingProduct]
  | succ n ih =>
    rw [risingProduct_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem sourceCoefficient_zero (beta : ℝ) (z : ℂ) : sourceCoefficient beta z 0 = 1 := by
  simp [sourceCoefficient, fallingProduct, risingProduct]

theorem sourceCoefficient_step (beta : ℝ) (hbeta : 0 < beta) (z : ℂ) (n : ℕ) :
    ((beta : ℂ) + (n : ℂ)) * sourceCoefficient beta z (n + 1) =
      (z - (n : ℂ)) * sourceCoefficient beta z n := by
  have hr : (risingProduct beta n : ℂ) ≠ 0 := by
    exact_mod_cast (risingProduct_pos beta hbeta n).ne'
  have hstep : (beta : ℂ) + (n : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < beta + (n : ℝ) :=
      add_pos_of_pos_of_nonneg hbeta (Nat.cast_nonneg n)
    exact_mod_cast h.ne'
  have hf : fallingProduct z (n + 1) = fallingProduct z n * (z - (n : ℂ)) := by
    exact Finset.prod_range_succ _ _
  have hrstep : risingProduct beta (n + 1) = risingProduct beta n * (beta + (n : ℝ)) := by
    exact Finset.prod_range_succ _ _
  unfold sourceCoefficient
  rw [hf, hrstep]
  push_cast
  field_simp [hr, hstep]

theorem source_binomial_three_term (beta : ℝ) (hbeta : 0 < beta) (z t : ℂ) (n : ℕ) :
    ((beta : ℂ) + ((n + 1 : ℕ) : ℂ)) *
        binomialValue (sourceCoefficient beta z) t (n + 2) =
      (z - ((n + 1 : ℕ) : ℂ) +
        (2 * ((n + 1 : ℕ) : ℂ) + (beta : ℂ)) * t) *
          binomialValue (sourceCoefficient beta z) t (n + 1) +
      t * (1 - t) * ((n + 1 : ℕ) : ℂ) *
        binomialValue (sourceCoefficient beta z) t n :=
  binomial_three_term (beta : ℂ) z t (sourceCoefficient beta z)
    (sourceCoefficient_step beta hbeta z) n

/-- The monic diagonal polynomial, evaluated at `z` and `t`. -/
noncomputable def monicDiagonalValue (beta : ℝ) (z t : ℂ) (n : ℕ) : ℂ :=
  (risingProduct beta n : ℂ) * binomialValue (sourceCoefficient beta z) t n

theorem monicDiagonalValue_zero (beta : ℝ) (z t : ℂ) :
    monicDiagonalValue beta z t 0 = 1 := by
  simp [monicDiagonalValue, risingProduct, binomialValue, sourceCoefficient_zero]

theorem monicDiagonalValue_one (beta : ℝ) (hbeta : 0 < beta) (z t : ℂ) :
    monicDiagonalValue beta z t 1 = z + (beta : ℂ) * t := by
  have h := sourceCoefficient_step beta hbeta z 0
  simp only [Nat.cast_zero, add_zero, sub_zero, zero_add, sourceCoefficient_zero,
    mul_one] at h
  simp only [monicDiagonalValue, risingProduct, Finset.prod_range_one,
    Nat.cast_zero, add_zero, binomialValue, sourceCoefficient_zero,
    mul_one]
  linear_combination h

theorem monicDiagonalValue_recurrence (beta : ℝ) (hbeta : 0 < beta) (z t : ℂ) (n : ℕ) :
    monicDiagonalValue beta z t (n + 2) =
      (z - ((n + 1 : ℕ) : ℂ) +
        (2 * ((n + 1 : ℕ) : ℂ) + (beta : ℂ)) * t) *
          monicDiagonalValue beta z t (n + 1) +
      t * (1 - t) * ((n + 1 : ℕ) : ℂ) * ((n : ℂ) + (beta : ℂ)) *
        monicDiagonalValue beta z t n := by
  have h := source_binomial_three_term beta hbeta z t n
  unfold monicDiagonalValue
  simp only [show n + 2 = (n + 1) + 1 by omega, risingProduct_succ,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast]
  linear_combination (risingProduct beta n : ℂ) * ((beta : ℂ) + (n : ℂ)) * h

noncomputable def ascendingProduct (z : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (z + (k : ℂ))

theorem ascendingProduct_succ (z : ℂ) (n : ℕ) :
    ascendingProduct z (n + 1) = ascendingProduct z n * (z + (n : ℂ)) :=
  Finset.prod_range_succ _ _

theorem monicDiagonalValue_at_zero (beta : ℝ) (hbeta : 0 < beta) (z : ℂ) (n : ℕ) :
    monicDiagonalValue beta z 0 n = fallingProduct z n := by
  induction n with
  | zero => simp [monicDiagonalValue_zero, fallingProduct]
  | succ n ih =>
    cases n with
    | zero => simp [monicDiagonalValue_one beta hbeta, fallingProduct]
    | succ n =>
      rw [monicDiagonalValue_recurrence beta hbeta, fallingProduct_succ]
      simp only [mul_zero, add_zero, zero_mul, ih]
      ring

theorem monicDiagonalValue_at_one (beta : ℝ) (hbeta : 0 < beta) (z : ℂ) (n : ℕ) :
    monicDiagonalValue beta z 1 n = ascendingProduct (z + (beta : ℂ)) n := by
  induction n with
  | zero => simp [monicDiagonalValue_zero, ascendingProduct]
  | succ n ih =>
    cases n with
    | zero => simp [monicDiagonalValue_one beta hbeta, ascendingProduct]
    | succ n =>
      rw [monicDiagonalValue_recurrence beta hbeta, ascendingProduct_succ]
      simp only [sub_self, mul_zero, zero_mul, add_zero, mul_one, ih]
      ring

theorem fallingProduct_ne_zero (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) :
    fallingProduct z n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk h
  apply hz
  simpa using congrArg Complex.im h

theorem ascendingProduct_ne_zero (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) :
    ascendingProduct z n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk h
  apply hz
  simpa using congrArg Complex.im h

end VishnyakovaRootRadius
end

-- ===== from lean/Conjectures/VishnyakovaReflection.lean =====
section
/-!
# Reflection and the real roots of the factorial transform

This file proves the source's reflection formula by finite binomial algebra.
Positivity on the nonnegative orthant then excludes the two exterior real
intervals for parameters in `[0,1]`.
-/


namespace VishnyakovaRootRadius

open Polynomial
open scoped BigOperators

theorem coefficientPairing_coeff_add (c d : ℕ → ℂ) (p : ℂ[X]) :
    coefficientPairing (fun k => c k + d k) p =
      coefficientPairing c p + coefficientPairing d p := by
  classical
  simp [coefficientPairing, Polynomial.sum, mul_add, Finset.sum_add_distrib]

theorem coefficientPairing_coeff_mul (a : ℂ) (c : ℕ → ℂ) (p : ℂ[X]) :
    coefficientPairing (fun k => a * c k) p = a * coefficientPairing c p := by
  classical
  simp only [coefficientPairing, Polynomial.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem coefficientPairing_coeff_neg (c : ℕ → ℂ) (p : ℂ[X]) :
    coefficientPairing (fun k => -c k) p = -coefficientPairing c p := by
  simpa using coefficientPairing_coeff_mul (-1) c p

theorem parameterPolynomial_nil : parameterPolynomial [] = 1 := by
  simp [parameterPolynomial]

theorem parameterPolynomial_cons (a : ℝ) (as : List ℝ) :
    parameterPolynomial (a :: as) =
      (Polynomial.C (a : ℂ) + Polynomial.X) * parameterPolynomial as := by
  simp [parameterPolynomial]

theorem parameterPolynomial_eq_map (as : List ℝ) :
    parameterPolynomial as =
      (as.map (fun a : ℝ => Polynomial.C (a : ℂ) + Polynomial.X)).prod := by
  induction as with
  | nil => rw [parameterPolynomial_nil]; rfl
  | cons a as ih => rw [parameterPolynomial_cons, List.map_cons, List.prod_cons, ih]

/-- Finite binomial duality under independent parameter complementation. -/
theorem coefficientPairing_parameter_reflect (as : List ℝ) (c d : ℕ → ℂ)
    (h : ∀ k, k ≤ as.length → binomialValue d 1 k = (-1 : ℂ) ^ k * c k) :
    coefficientPairing d (parameterPolynomial (as.map (fun a => 1 - a))) =
      (-1 : ℂ) ^ as.length * coefficientPairing c (parameterPolynomial as) := by
  induction as generalizing c d with
  | nil =>
    have h0 := h 0 (by simp)
    simpa [parameterPolynomial, coefficientPairing_one, binomialValue] using h0
  | cons a as ih =>
    have h0 : ∀ k, k ≤ as.length →
        binomialValue d 1 k = (-1 : ℂ) ^ k * c k := by
      intro k hk
      exact h k (by simp only [List.length_cons]; omega)
    have h1 : ∀ k, k ≤ as.length →
        binomialValue (fun j => d (j + 1)) 1 k =
          (-1 : ℂ) ^ k * (-c k - c (k + 1)) := by
      intro k hk
      have hk0 := h0 k hk
      have hk1 := h (k + 1) (by simp only [List.length_cons]; omega)
      rw [binomialValue, one_mul, pow_succ] at hk1
      linear_combination hk1 - hk0
    simp only [List.map_cons, List.length_cons, parameterPolynomial_cons,
      coefficientPairing_linear_mul]
    rw [ih c d h0, ih (fun k => -c k - c (k + 1)) (fun k => d (k + 1)) h1]
    have hfun : (fun k => -c k - c (k + 1)) =
        (fun k => (-c k) + (-c (k + 1))) := by
      funext k
      ring
    rw [hfun, coefficientPairing_coeff_add, coefficientPairing_coeff_neg,
      coefficientPairing_coeff_neg, pow_succ]
    push_cast
    ring

theorem ascendingProduct_neg (z : ℂ) (n : ℕ) :
    ascendingProduct (-z) n = (-1 : ℂ) ^ n * fallingProduct z n := by
  induction n with
  | zero => simp [ascendingProduct, fallingProduct]
  | succ n ih =>
    rw [ascendingProduct_succ, fallingProduct_succ, ih, pow_succ]
    ring

/-- The Chu--Vandermonde identity needed by reflection, obtained from the
proved diagonal three-term recurrence at `t = 1`. -/
theorem sourceCoefficient_reflected_binomial (beta : ℝ) (hbeta : 0 < beta)
    (z : ℂ) (n : ℕ) :
    binomialValue (sourceCoefficient beta (-z - (beta : ℂ))) 1 n =
      (-1 : ℂ) ^ n * sourceCoefficient beta z n := by
  have hr : (risingProduct beta n : ℂ) ≠ 0 := by
    exact_mod_cast (risingProduct_pos beta hbeta n).ne'
  have h := monicDiagonalValue_at_one beta hbeta (-z - (beta : ℂ)) n
  have hz : -z - (beta : ℂ) + (beta : ℂ) = -z := by ring
  rw [hz, ascendingProduct_neg] at h
  unfold monicDiagonalValue at h
  apply mul_left_cancel₀ hr
  rw [h]
  unfold sourceCoefficient
  field_simp [hr]

/-- Exact reflection for the literal polynomial with roots `-a_i`. -/
theorem source_reflection (beta : ℝ) (hbeta : 0 < beta) (z : ℂ) (as : List ℝ) :
    coefficientPairing (sourceCoefficient beta (-z - (beta : ℂ)))
        (parameterPolynomial (as.map (fun a => 1 - a))) =
      (-1 : ℂ) ^ as.length *
        coefficientPairing (sourceCoefficient beta z) (parameterPolynomial as) := by
  apply coefficientPairing_parameter_reflect
  intro k hk
  exact sourceCoefficient_reflected_binomial beta hbeta z k

theorem coefficientPairing_product_re_nonneg (as : List ℝ) (c : ℕ → ℂ)
    (ha : ∀ a ∈ as, 0 ≤ a) (hc : ∀ k, k ≤ as.length → 0 ≤ (c k).re) :
    0 ≤ (coefficientPairing c (parameterPolynomial as)).re := by
  induction as generalizing c with
  | nil =>
    simpa [parameterPolynomial, coefficientPairing_one] using hc 0 (by simp)
  | cons a as ih =>
    have ha0 : 0 ≤ a := ha a (by simp)
    have ha' : ∀ b ∈ as, 0 ≤ b := by
      intro b hb
      exact ha b (by simp [hb])
    have hc0 : ∀ k, k ≤ as.length → 0 ≤ (c k).re := by
      intro k hk
      exact hc k (by simp only [List.length_cons]; omega)
    have hc1 : ∀ k, k ≤ as.length → 0 ≤ (c (k + 1)).re := by
      intro k hk
      exact hc (k + 1) (by simp only [List.length_cons]; omega)
    rw [parameterPolynomial_cons, coefficientPairing_linear_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_nonneg (mul_nonneg ha0 (ih c ha' hc0)) (ih _ ha' hc1)

theorem coefficientPairing_product_re_pos (as : List ℝ) (c : ℕ → ℂ)
    (ha : ∀ a ∈ as, 0 ≤ a) (hc : ∀ k, k ≤ as.length → 0 ≤ (c k).re)
    (hlast : 0 < (c as.length).re) :
    0 < (coefficientPairing c (parameterPolynomial as)).re := by
  induction as generalizing c with
  | nil =>
    simpa [parameterPolynomial, coefficientPairing_one] using hlast
  | cons a as ih =>
    have ha0 : 0 ≤ a := ha a (by simp)
    have ha' : ∀ b ∈ as, 0 ≤ b := by
      intro b hb
      exact ha b (by simp [hb])
    have hc0 : ∀ k, k ≤ as.length → 0 ≤ (c k).re := by
      intro k hk
      exact hc k (by simp only [List.length_cons]; omega)
    have hc1 : ∀ k, k ≤ as.length → 0 ≤ (c (k + 1)).re := by
      intro k hk
      exact hc (k + 1) (by simp only [List.length_cons]; omega)
    rw [parameterPolynomial_cons, coefficientPairing_linear_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg ha0 (coefficientPairing_product_re_nonneg as c ha' hc0)
    · exact ih _ ha' hc1 hlast

theorem sourceCoefficient_real_pos (beta : ℝ) (hbeta : 0 < beta) (x : ℝ) (n : ℕ)
    (hx : ∀ k, k < n → (k : ℝ) < x) :
    0 < (sourceCoefficient beta (x : ℂ) n).re := by
  have hp : 0 < ∏ k ∈ Finset.range n, (x - (k : ℝ)) := by
    apply Finset.prod_pos
    intro k hk
    exact sub_pos.mpr (hx k (Finset.mem_range.mp hk))
  have heq : fallingProduct (x : ℂ) n =
      ((∏ k ∈ Finset.range n, (x - (k : ℝ)) : ℝ) : ℂ) := by
    simp [fallingProduct]
  unfold sourceCoefficient
  rw [heq, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos hp (risingProduct_pos beta hbeta n)

/-- There is no real root to the right of `n-1` for nonnegative parameters. -/
theorem source_real_upper_nonzero (beta : ℝ) (hbeta : 0 < beta) (as : List ℝ)
    (ha : ∀ a ∈ as, 0 ≤ a) (x : ℝ) (hx : (as.length : ℝ) - 1 < x) :
    coefficientPairing (sourceCoefficient beta (x : ℂ)) (parameterPolynomial as) ≠ 0 := by
  have hcoeff : ∀ k, k ≤ as.length → 0 < (sourceCoefficient beta (x : ℂ) k).re := by
    intro k hk
    apply sourceCoefficient_real_pos beta hbeta x k
    intro j hj
    have hjn : j + 1 ≤ as.length := (Nat.succ_le_iff.mpr hj).trans hk
    have hjn' : (j : ℝ) + 1 ≤ as.length := by exact_mod_cast hjn
    linarith
  have hp := coefficientPairing_product_re_pos as (sourceCoefficient beta (x : ℂ)) ha
    (fun k hk => (hcoeff k hk).le) (hcoeff as.length le_rfl)
  intro heq
  rw [heq, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- Parameter complementation excludes real roots to the left of
`-beta-n+1` whenever all parameters are at most one. -/
theorem source_real_lower_nonzero (beta : ℝ) (hbeta : 0 < beta) (as : List ℝ)
    (ha : ∀ a ∈ as, a ≤ 1) (x : ℝ) (hx : x < -beta - (as.length : ℝ) + 1) :
    coefficientPairing (sourceCoefficient beta (x : ℂ)) (parameterPolynomial as) ≠ 0 := by
  have ha' : ∀ a ∈ as.map (fun b => 1 - b), 0 ≤ a := by
    intro a ha0
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha0
    exact sub_nonneg.mpr (ha b hb)
  have hx' : ((as.map (fun b => 1 - b)).length : ℝ) - 1 < -x - beta := by
    simp only [List.length_map]
    linarith
  have hn := source_real_upper_nonzero beta hbeta _ ha' (-x - beta) hx'
  have href := source_reflection beta hbeta (x : ℂ) as
  push_cast at hn
  rw [href] at hn
  intro hz
  exact hn (by rw [hz, mul_zero])

/-- Every real root for parameters in `[0,1]` lies in the source interval. -/
theorem source_real_root_interval (beta : ℝ) (hbeta : 0 < beta) (as : List ℝ)
    (ha : ∀ a ∈ as, 0 ≤ a ∧ a ≤ 1) (x : ℝ)
    (hx : coefficientPairing (sourceCoefficient beta (x : ℂ)) (parameterPolynomial as) = 0) :
    -beta - (as.length : ℝ) + 1 ≤ x ∧ x ≤ (as.length : ℝ) - 1 := by
  constructor
  · by_contra h
    exact source_real_lower_nonzero beta hbeta as (fun a ha0 => (ha a ha0).2) x
      (lt_of_not_ge h) hx
  · by_contra h
    exact source_real_upper_nonzero beta hbeta as (fun a ha0 => (ha a ha0).1) x
      (lt_of_not_ge h) hx

theorem parameterPolynomial_replicate (a : ℝ) (n : ℕ) :
    parameterPolynomial (List.replicate n a) = (Polynomial.C (a : ℂ) + Polynomial.X) ^ n := by
  induction n with
  | zero => simp [parameterPolynomial_nil]
  | succ n ih => rw [List.replicate_succ, parameterPolynomial_cons, ih, pow_succ']

/-- The extremal endpoint is attained by the source polynomial `(1+w)^n`. -/
theorem source_extremal_zero (beta : ℝ) (hbeta : 0 < beta) (n : ℕ) (hn : 0 < n) :
    coefficientPairing (sourceCoefficient beta (-(beta : ℂ) - (n - 1 : ℕ)))
      (parameterPolynomial (List.replicate n 1)) = 0 := by
  rw [parameterPolynomial_replicate, ← binomialValue_eq_pairing]
  have hr : (risingProduct beta n : ℂ) ≠ 0 := by
    exact_mod_cast (risingProduct_pos beta hbeta n).ne'
  have h := monicDiagonalValue_at_one beta hbeta (-(beta : ℂ) - (n - 1 : ℕ)) n
  have hz : -(beta : ℂ) - (n - 1 : ℕ) + (beta : ℂ) = -((n - 1 : ℕ) : ℂ) := by ring
  rw [hz] at h
  have hzprod : ascendingProduct (-((n - 1 : ℕ) : ℂ)) n = 0 := by
    unfold ascendingProduct
    apply Finset.prod_eq_zero (i := n - 1)
    · exact Finset.mem_range.mpr (Nat.sub_lt hn (by decide : 0 < (1 : ℕ)))
    · simp
  rw [hzprod] at h
  exact (mul_eq_zero.mp h).resolve_left hr

end VishnyakovaRootRadius
end

-- ===== from lean/Conjectures/VishnyakovaRootRadius.lean =====
section
/-!
# The reciprocal-segment argument for Vishnyakova's root-radius problem

This file proves the geometric zero-exclusion step used in Sections 2--3 of
`results/vishnyakova-root-radius/PROOF.md`.  In particular, it does not assume
the Grace--Walsh--Szegő theorem or any asymptotic or root-location assertion.
The bridge from the original transformed polynomials to this geometry is a
separate obligation.
-/


namespace VishnyakovaRootRadius

private theorem reciprocal_coordinates (x y u v : ℝ)
    (hre : x * u - y * v = 1) (him : x * v + y * u = 0) :
    0 < x ^ 2 + y ^ 2 ∧
    (x ^ 2 + y ^ 2) * u = x ∧
    (x ^ 2 + y ^ 2) * v = -y ∧
    (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) = 1 := by
  have hprod : (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) = 1 := by
    calc
      (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) =
          (x * u - y * v) ^ 2 + (x * v + y * u) ^ 2 := by ring
      _ = 1 := by rw [hre, him]; norm_num
  refine ⟨?_, ?_, ?_, hprod⟩
  · have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hne : x ^ 2 + y ^ 2 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hprod
      norm_num at hprod
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  · linear_combination x * hre + y * him
  · linear_combination x * him - y * hre

private theorem reciprocal_segment_positive_endpoint (x y u v t : ℝ)
    (hre : x * u - y * v = 1) (him : x * v + y * u = 0)
    (hy : 0 < y) (hmean : y + v ≤ 0)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hw : 0 < t * y + (1 - t) * v) :
    (t * x + (1 - t) * u) ^ 2 + (t * y + (1 - t) * v) ^ 2 ≤ 1 ∧
    (y + v < 0 →
      (t * x + (1 - t) * u) ^ 2 + (t * y + (1 - t) * v) ^ 2 < 1) := by
  obtain ⟨hR, hRu, hRv, hRS⟩ := reciprocal_coordinates x y u v hre him
  let R : ℝ := x ^ 2 + y ^ 2
  let A : ℝ := t * (R + 1) - 1
  let N : ℝ := (t * x + (1 - t) * u) ^ 2 + (t * y + (1 - t) * v) ^ 2
  have hRpos : 0 < R := hR
  have hRle : R ≤ 1 := by
    have h := mul_nonpos_of_nonneg_of_nonpos hRpos.le hmean
    change R * v = -y at hRv
    have h' : y * (R - 1) ≤ 0 := by nlinarith only [h, hRv]
    exact le_of_not_gt (fun hlt => (not_lt_of_ge h') (mul_pos hy (by linarith)))
  have hApos : 0 < A := by
    have h := mul_pos hRpos hw
    have heq : R * (t * y + (1 - t) * v) = y * A := by
      dsimp [A]
      linear_combination (1 - t) * hRv
    rw [heq] at h
    exact pos_of_mul_pos_right h hy.le
  have hcross : R * (x * u + y * v) = x ^ 2 - y ^ 2 := by
    linear_combination x * hRu + y * hRv
  have hidentity : R * (1 - N) =
      (1 - R) * A + t * (1 - t) * ((1 - R) ^ 2 + 4 * y ^ 2) := by
    dsimp [N, A]
    linear_combination -(1 - t) ^ 2 * hRS - 2 * t * (1 - t) * hcross
  have hlast : 0 ≤ t * (1 - t) * ((1 - R) ^ 2 + 4 * y ^ 2) := by
    apply mul_nonneg
    · exact mul_nonneg ht0 (by linarith)
    · positivity
  have hfirst : 0 ≤ (1 - R) * A := mul_nonneg (by linarith) hApos.le
  constructor
  · have h : 0 ≤ R * (1 - N) := by rw [hidentity]; positivity
    have : 0 ≤ 1 - N := nonneg_of_mul_nonneg_right h hRpos
    change N ≤ 1
    linarith
  · intro hstrict
    have h := mul_neg_of_pos_of_neg hRpos hstrict
    have hRlt : R < 1 := by
      have h' : y * (R - 1) < 0 := by nlinarith only [h, hRv]
      have : R - 1 < 0 := neg_of_mul_neg_right h' hy.le
      linarith
    have hfirst' : 0 < (1 - R) * A := mul_pos (by linarith) hApos
    have h : 0 < R * (1 - N) := by rw [hidentity]; linarith
    have : 0 < 1 - N := pos_of_mul_pos_right h hRpos.le
    change N < 1
    linarith

/-- A point above the real axis on the segment between reciprocal complex
numbers whose midpoint lies on or below that axis belongs to the closed unit
disk.  If the midpoint is strictly below the axis, the point is in the open
unit disk. -/
theorem reciprocal_segment (r s : ℂ) (hrs : r * s = 1)
    (hmean : r.im + s.im ≤ 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hw : 0 < ((t : ℂ) * r + (1 - (t : ℂ)) * s).im) :
    ‖(t : ℂ) * r + (1 - (t : ℂ)) * s‖ ≤ 1 ∧
    (r.im + s.im < 0 → ‖(t : ℂ) * r + (1 - (t : ℂ)) * s‖ < 1) := by
  have hre : r.re * s.re - r.im * s.im = 1 := by
    simpa using congrArg Complex.re hrs
  have him : r.re * s.im + r.im * s.re = 0 := by
    simpa using congrArg Complex.im hrs
  have hw' : 0 < t * r.im + (1 - t) * s.im := by simpa using hw
  have hcoord :
      (t * r.re + (1 - t) * s.re) ^ 2 +
        (t * r.im + (1 - t) * s.im) ^ 2 ≤ 1 ∧
      (r.im + s.im < 0 →
        (t * r.re + (1 - t) * s.re) ^ 2 +
          (t * r.im + (1 - t) * s.im) ^ 2 < 1) := by
    by_cases hr : 0 < r.im
    · exact reciprocal_segment_positive_endpoint r.re r.im s.re s.im t
        hre him hr hmean ht0 ht1 hw'
    · have hs : 0 < s.im := by
        by_contra hs
        have h1 := mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_gt hr)
        have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - t)
          (le_of_not_gt hs)
        linarith
      have h := reciprocal_segment_positive_endpoint s.re s.im r.re r.im (1 - t)
        (by nlinarith only [hre]) (by nlinarith only [him]) hs (by linarith)
        (by linarith) (by linarith) (by nlinarith only [hw'])
      convert h using 1 <;> ring_nf
  have hn : ‖(t : ℂ) * r + (1 - (t : ℂ)) * s‖ ^ 2 =
      (t * r.re + (1 - t) * s.re) ^ 2 +
        (t * r.im + (1 - t) * s.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  constructor
  · nlinarith only [hn, hcoord.1, norm_nonneg ((t : ℂ) * r + (1 - (t : ℂ)) * s)]
  · intro hmean'
    nlinarith only [hn, hcoord.2 hmean', norm_nonneg ((t : ℂ) * r + (1 - (t : ℂ)) * s)]

/-- The reciprocal-segment lemma in the square-root form used by the written
proof.  The equality for `v` permits either square root. -/
theorem reciprocal_segment_sqrt (u v : ℂ) (hv : v ^ 2 = 1 - u ^ 2)
    (hu : u.im ≤ 0) (k : ℝ) (hk0 : -1 ≤ k) (hk1 : k ≤ 1)
    (hw : 0 < (u + Complex.I * (k : ℂ) * v).im) :
    ‖u + Complex.I * (k : ℂ) * v‖ ≤ 1 ∧
    (u.im < 0 → ‖u + Complex.I * (k : ℂ) * v‖ < 1) := by
  let r := u + Complex.I * v
  let s := u - Complex.I * v
  have hrs : r * s = 1 := by
    dsimp [r, s]
    calc
      (u + Complex.I * v) * (u - Complex.I * v) =
          u ^ 2 - Complex.I ^ 2 * v ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq, hv]; ring
  have hmean : r.im + s.im = 2 * u.im := by simp [r, s]; ring
  have heq : (((1 + k) / 2 : ℝ) : ℂ) * r +
      (1 - (((1 + k) / 2 : ℝ) : ℂ)) * s = u + Complex.I * (k : ℂ) * v := by
    dsimp [r, s]
    push_cast
    ring
  have h := reciprocal_segment r s hrs (by rw [hmean]; linarith)
    ((1 + k) / 2) (by linarith) (by linarith) (by rw [heq]; exact hw)
  rw [heq] at h
  exact ⟨h.1, fun hstrict => h.2 (by rw [hmean]; linarith)⟩

/-- The scalar Rayleigh-quotient estimate.  Its assumptions are exactly the
quadratic-form bounds used in Section 3; the tridiagonal-matrix bridge is not
assumed to have been formalized by this lemma. -/
theorem rayleigh_disk_bound (beta d R k : ℝ) (hbeta : 0 < beta)
    (hd : 0 ≤ d) (hdR : d ≤ R) (hk : |k| ≤ 2 * d + beta)
    (t s z : ℂ) (hs : s ^ 2 = t * (1 - t)) (ht : 0 ≤ t.im)
    (hz : 0 < z.im)
    (heigen : z = (d : ℂ) - t * ((2 * d + beta : ℝ) : ℂ) +
      Complex.I * s * (k : ℂ)) :
    ‖z + ((beta / 2 : ℝ) : ℂ)‖ ≤ R + beta / 2 ∧
    (0 < t.im → ‖z + ((beta / 2 : ℝ) : ℂ)‖ < R + beta / 2) := by
  let c : ℝ := d + beta / 2
  let u : ℂ := 1 - 2 * t
  let v : ℂ := 2 * s
  let q : ℝ := k / (2 * d + beta)
  have hc : 0 < c := by dsimp [c]; linarith
  have hden : 0 < 2 * d + beta := by linarith
  have hv : v ^ 2 = 1 - u ^ 2 := by
    dsimp [u, v]
    calc
      (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      _ = 1 - (1 - 2 * t) ^ 2 := by rw [hs]; ring
  have hu : u.im ≤ 0 := by simp [u]; linarith
  have hq0 : -1 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ hden]
    have := (abs_le.mp hk).1
    linarith
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_iff₀ hden]
    have := (abs_le.mp hk).2
    linarith
  have hcq : c * q * 2 = k := by
    dsimp [c, q]
    field_simp [hden.ne']
  have hcqC : (c : ℂ) * (q : ℂ) * 2 = (k : ℂ) := by exact_mod_cast hcq
  have heq : (c : ℂ) * (u + Complex.I * (q : ℂ) * v) =
      z + ((beta / 2 : ℝ) : ℂ) := by
    rw [heigen]
    dsimp [c, u, v] at *
    push_cast at *
    linear_combination (Complex.I * s) * hcqC
  have hw : 0 < (u + Complex.I * (q : ℂ) * v).im := by
    have him : c * (u + Complex.I * (q : ℂ) * v).im = z.im := by
      simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.add_im] using
        congrArg Complex.im heq
    have hprod : 0 < c * (u + Complex.I * (q : ℂ) * v).im := by rw [him]; exact hz
    exact pos_of_mul_pos_right hprod hc.le
  have hgeom := reciprocal_segment_sqrt u v hv hu q hq0 hq1 hw
  have hnorm : ‖z + ((beta / 2 : ℝ) : ℂ)‖ =
      c * ‖u + Complex.I * (q : ℂ) * v‖ := by
    rw [← heq, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hcR : c ≤ R + beta / 2 := by dsimp [c]; linarith
  constructor
  · rw [hnorm]
    calc
      c * ‖u + Complex.I * (q : ℂ) * v‖ ≤ c * 1 :=
        mul_le_mul_of_nonneg_left hgeom.1 hc.le
      _ ≤ R + beta / 2 := by simpa using hcR
  · intro htpos
    have hup : u.im < 0 := by simp [u]; linarith
    rw [hnorm]
    calc
      c * ‖u + Complex.I * (q : ℂ) * v‖ < c * 1 :=
        mul_lt_mul_of_pos_left (hgeom.2 hup) hc
      _ ≤ R + beta / 2 := by simpa using hcR

end VishnyakovaRootRadius
end

-- ===== from lean/Conjectures/VishnyakovaJacobi.lean =====
section
/-!
# The weighted Jacobi estimate

The tridiagonal argument is expressed through a finite recurrence and a
positive weighted inner product.  This avoids an unproved determinant or
spectral-parameter correspondence.  The off-diagonal coefficients are `j`
and `beta+j`; their positive weights make the quadratic form real.
-/


namespace VishnyakovaRootRadius

open scoped BigOperators ComplexConjugate

noncomputable def jacobiWeight (beta : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => jacobiWeight beta n * (beta + (n : ℝ)) / ((n : ℝ) + 1)

theorem jacobiWeight_pos (beta : ℝ) (hbeta : 0 < beta) (n : ℕ) :
    0 < jacobiWeight beta n := by
  induction n with
  | zero => simp [jacobiWeight]
  | succ n ih =>
    exact div_pos (mul_pos ih (by positivity)) (by positivity)

theorem jacobiWeight_step (beta : ℝ) (n : ℕ) :
    jacobiWeight beta (n + 1) * ((n : ℝ) + 1) =
      jacobiWeight beta n * (beta + (n : ℝ)) := by
  rw [jacobiWeight, div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

noncomputable def jacobiMass (beta : ℝ) (q : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, jacobiWeight beta j * Complex.normSq (q j)

noncomputable def jacobiMoment (beta : ℝ) (q : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, jacobiWeight beta j * (j : ℝ) * Complex.normSq (q j)

noncomputable def jacobiCross (beta : ℝ) (q : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n,
    jacobiWeight beta j * (beta + (j : ℝ)) * (2 * (q (j + 1) * conj (q j)).re)

private theorem cross_term_bound (a b : ℂ) :
    |2 * (b * conj a).re| ≤ Complex.normSq a + Complex.normSq b := by
  have hp := Complex.normSq_nonneg (a + b)
  have hm := Complex.normSq_nonneg (a - b)
  rw [abs_le]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im] at hp hm ⊢
  constructor <;> nlinarith

private theorem jacobi_edge_norm_identity (beta : ℝ) (q : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, jacobiWeight beta j * (beta + (j : ℝ)) *
      (Complex.normSq (q j) + Complex.normSq (q (j + 1)))) +
      jacobiWeight beta n * (beta + (n : ℝ)) * Complex.normSq (q n) =
      2 * jacobiMoment beta q (n + 1) + beta * jacobiMass beta q (n + 1) := by
  induction n with
  | zero => simp [jacobiMoment, jacobiMass, jacobiWeight]
  | succ n ih =>
    have hw := jacobiWeight_step beta n
    simp only [jacobiMoment, jacobiMass, Finset.sum_range_succ, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linear_combination ih - Complex.normSq (q (n + 1)) * hw

theorem jacobiCross_bound (beta : ℝ) (hbeta : 0 < beta) (q : ℕ → ℂ) (n : ℕ) :
    |jacobiCross beta q n| ≤
      2 * jacobiMoment beta q (n + 1) + beta * jacobiMass beta q (n + 1) := by
  have hpos (j : ℕ) : 0 ≤ jacobiWeight beta j * (beta + (j : ℝ)) :=
    mul_nonneg (jacobiWeight_pos beta hbeta j).le (by positivity)
  calc
    |jacobiCross beta q n| ≤
        ∑ j ∈ Finset.range n,
          |jacobiWeight beta j * (beta + (j : ℝ)) *
            (2 * (q (j + 1) * conj (q j)).re)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, jacobiWeight beta j * (beta + (j : ℝ)) *
        (Complex.normSq (q j) + Complex.normSq (q (j + 1))) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hpos j)]
      exact mul_le_mul_of_nonneg_left (cross_term_bound (q j) (q (j + 1))) (hpos j)
    _ ≤ (∑ j ∈ Finset.range n, jacobiWeight beta j * (beta + (j : ℝ)) *
        (Complex.normSq (q j) + Complex.normSq (q (j + 1)))) +
          jacobiWeight beta n * (beta + (n : ℝ)) * Complex.normSq (q n) :=
      le_add_of_nonneg_right (mul_nonneg (hpos n) (Complex.normSq_nonneg _))
    _ = _ := jacobi_edge_norm_identity beta q n

private theorem jacobi_neighbor_sum (beta : ℝ) (q : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (jacobiWeight beta j : ℂ) *
      (((beta : ℂ) + (j : ℂ)) * q (j + 1) + (j : ℂ) * q (j - 1)) * conj (q j)) =
      (jacobiCross beta q n : ℂ) +
        (jacobiWeight beta n : ℂ) * ((beta : ℂ) + (n : ℂ)) * q (n + 1) * conj (q n) := by
  induction n with
  | zero => simp [jacobiCross, mul_assoc]
  | succ n ih =>
    have hw : (jacobiWeight beta (n + 1) : ℂ) * ((n : ℂ) + 1) =
        (jacobiWeight beta n : ℂ) * ((beta : ℂ) + (n : ℂ)) := by
      exact_mod_cast jacobiWeight_step beta n
    have hc : q (n + 1) * conj (q n) + q n * conj (q (n + 1)) =
        ((2 * (q (n + 1) * conj (q n)).re : ℝ) : ℂ) := by
      simpa [map_mul, mul_comm] using Complex.add_conj (q (n + 1) * conj (q n))
    rw [Finset.sum_range_succ, ih]
    simp only [jacobiCross, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, Complex.ofReal_add, Complex.ofReal_mul]
    push_cast at hc ⊢
    linear_combination (q n * conj (q (n + 1))) * hw +
      ((jacobiWeight beta n : ℂ) * ((beta : ℂ) + (n : ℂ))) * hc

private theorem jacobi_diagonal_sum (beta : ℝ) (q : ℕ → ℂ) (z t : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (jacobiWeight beta j : ℂ) *
      (z - (j : ℂ) + (2 * (j : ℂ) + (beta : ℂ)) * t) * q j * conj (q j)) =
      z * (jacobiMass beta q n : ℂ) - (jacobiMoment beta q n : ℂ) +
        t * (2 * (jacobiMoment beta q n : ℂ) + (beta : ℂ) * (jacobiMass beta q n : ℂ)) := by
  induction n with
  | zero => simp [jacobiMass, jacobiMoment]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hnorm := Complex.mul_conj (q n)
    simp only [jacobiMass, jacobiMoment, Finset.sum_range_succ,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
    linear_combination ((jacobiWeight beta n : ℂ) *
      (z - (n : ℂ) + (2 * (n : ℂ) + (beta : ℂ)) * t)) * hnorm

/-- A nonzero finite Jacobi vector gives the real scalar Rayleigh identity.
The vanishing terminal coordinate removes the boundary term. -/
theorem jacobi_rayleigh_identity (beta : ℝ) (q : ℕ → ℂ) (z t s : ℂ) (n : ℕ)
    (hqn : q (n + 1) = 0)
    (hrec : ∀ j, j < n + 1 →
      (z - (j : ℂ) + (2 * (j : ℂ) + (beta : ℂ)) * t) * q j =
        Complex.I * s *
          (((beta : ℂ) + (j : ℂ)) * q (j + 1) + (j : ℂ) * q (j - 1))) :
    z * (jacobiMass beta q (n + 1) : ℂ) =
      (jacobiMoment beta q (n + 1) : ℂ) -
        t * (2 * (jacobiMoment beta q (n + 1) : ℂ) +
          (beta : ℂ) * (jacobiMass beta q (n + 1) : ℂ)) +
        Complex.I * s * (jacobiCross beta q n : ℂ) := by
  have hsum :
      (∑ j ∈ Finset.range (n + 1), (jacobiWeight beta j : ℂ) *
        (z - (j : ℂ) + (2 * (j : ℂ) + (beta : ℂ)) * t) * q j * conj (q j)) =
      Complex.I * s *
        (∑ j ∈ Finset.range (n + 1), (jacobiWeight beta j : ℂ) *
          (((beta : ℂ) + (j : ℂ)) * q (j + 1) + (j : ℂ) * q (j - 1)) * conj (q j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    linear_combination (jacobiWeight beta j : ℂ) * conj (q j) * hrec j (Finset.mem_range.mp hj)
  rw [jacobi_diagonal_sum, jacobi_neighbor_sum, hqn] at hsum
  simp only [mul_zero, zero_mul, add_zero] at hsum
  linear_combination hsum

theorem jacobiMass_pos (beta : ℝ) (hbeta : 0 < beta) (q : ℕ → ℂ) (hq0 : q 0 ≠ 0)
    (n : ℕ) : 0 < jacobiMass beta q (n + 1) := by
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (jacobiWeight_pos beta hbeta j).le (Complex.normSq_nonneg _)
  · refine ⟨0, by simp, ?_⟩
    exact mul_pos (jacobiWeight_pos beta hbeta 0) (Complex.normSq_pos.mpr hq0)

theorem jacobiMoment_bounds (beta : ℝ) (hbeta : 0 < beta) (q : ℕ → ℂ) (n : ℕ) :
    0 ≤ jacobiMoment beta q (n + 1) ∧
      jacobiMoment beta q (n + 1) ≤ (n : ℝ) * jacobiMass beta q (n + 1) := by
  constructor
  · apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (jacobiWeight_pos beta hbeta j).le
      (Nat.cast_nonneg j)) (Complex.normSq_nonneg _)
  · unfold jacobiMoment jacobiMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjn : (j : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hw := mul_nonneg (jacobiWeight_pos beta hbeta j).le (Complex.normSq_nonneg (q j))
    calc
      jacobiWeight beta j * (j : ℝ) * Complex.normSq (q j) =
          (j : ℝ) * (jacobiWeight beta j * Complex.normSq (q j)) := by ring
      _ ≤ (n : ℝ) * (jacobiWeight beta j * Complex.normSq (q j)) :=
        mul_le_mul_of_nonneg_right hjn hw

/-- The full disk estimate for a finite Jacobi recurrence. -/
theorem jacobi_disk_bound (beta : ℝ) (hbeta : 0 < beta) (q : ℕ → ℂ)
    (hq0 : q 0 ≠ 0) (z t s : ℂ) (n : ℕ)
    (hs : s ^ 2 = t * (1 - t)) (ht : 0 ≤ t.im) (hz : 0 < z.im)
    (hqn : q (n + 1) = 0)
    (hrec : ∀ j, j < n + 1 →
      (z - (j : ℂ) + (2 * (j : ℂ) + (beta : ℂ)) * t) * q j =
        Complex.I * s *
          (((beta : ℂ) + (j : ℂ)) * q (j + 1) + (j : ℂ) * q (j - 1))) :
    ‖z + ((beta / 2 : ℝ) : ℂ)‖ ≤ (n : ℝ) + beta / 2 := by
  let N := jacobiMass beta q (n + 1)
  let D := jacobiMoment beta q (n + 1)
  let K := jacobiCross beta q n
  have hN : 0 < N := jacobiMass_pos beta hbeta q hq0 n
  have hD : 0 ≤ D ∧ D ≤ (n : ℝ) * N := jacobiMoment_bounds beta hbeta q n
  have hK : |K| ≤ 2 * D + beta * N := jacobiCross_bound beta hbeta q n
  have hd : 0 ≤ D / N := div_nonneg hD.1 hN.le
  have hdR : D / N ≤ (n : ℝ) := (div_le_iff₀ hN).mpr hD.2
  have hk : |K / N| ≤ 2 * (D / N) + beta := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc
      |K| ≤ 2 * D + beta * N := hK
      _ = (2 * (D / N) + beta) * N := by field_simp [hN.ne']
  have henergy : z * (N : ℂ) = (D : ℂ) -
      t * (2 * (D : ℂ) + (beta : ℂ) * (N : ℂ)) + Complex.I * s * (K : ℂ) :=
    jacobi_rayleigh_identity beta q z t s n hqn hrec
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have heigen : z = ((D / N : ℝ) : ℂ) -
      t * ((2 * (D / N) + beta : ℝ) : ℂ) + Complex.I * s * ((K / N : ℝ) : ℂ) := by
    push_cast
    field_simp [hNc]
    linear_combination henergy
  exact (rayleigh_disk_bound beta (D / N) (n : ℝ) (K / N) hbeta hd hdR hk
    t s z hs ht hz heigen).1

end VishnyakovaRootRadius
end

-- ===== from lean/Conjectures/VishnyakovaDisk.lean =====
section
/-!
# Disk exclusion for the literal factorial transform

The source coefficient recurrence supplies a finite Jacobi vector whenever a
diagonal value vanishes.  The proved weighted estimate excludes that zero;
polar differentiation then transfers exclusion to independent real
parameters.  Reflection supplies the remaining real-root bounds.
-/


namespace VishnyakovaRootRadius

open Polynomial
open scoped BigOperators ComplexConjugate

theorem binomial_jacobi_relation (beta z t r : ℂ) (hr : r ≠ 0)
    (hr2 : r ^ 2 = -t * (1 - t)) (c : ℕ → ℂ)
    (hc : ∀ k : ℕ, (beta + (k : ℂ)) * c (k + 1) = (z - (k : ℂ)) * c k)
    (j : ℕ) :
    (z - (j : ℂ) + (2 * (j : ℂ) + beta) * t) *
        (binomialValue c t j / r ^ j) =
      r * ((beta + (j : ℂ)) * (binomialValue c t (j + 1) / r ^ (j + 1)) +
        (j : ℂ) * (binomialValue c t (j - 1) / r ^ (j - 1))) := by
  cases j with
  | zero =>
    have h0 : (z + beta * t) * binomialValue c t 0 = beta * binomialValue c t 1 := by
      have h := hc 0
      simp only [Nat.cast_zero, add_zero, sub_zero] at h
      simp only [binomialValue]
      linear_combination -h
    simp only [Nat.cast_zero, sub_zero, zero_mul, mul_zero, zero_add, add_zero, pow_zero,
      div_one, pow_one]
    calc
      (z + beta * t) * binomialValue c t 0 = beta * binomialValue c t 1 := h0
      _ = r * (beta * (binomialValue c t 1 / r)) := by field_simp [hr]
  | succ j =>
    have hrec :
        (z - ((j + 1 : ℕ) : ℂ) + (2 * ((j + 1 : ℕ) : ℂ) + beta) * t) *
            binomialValue c t (j + 1) =
          (beta + ((j + 1 : ℕ) : ℂ)) * binomialValue c t (j + 2) +
            ((j + 1 : ℕ) : ℂ) * r ^ 2 * binomialValue c t j := by
      rw [hr2]
      linear_combination -(binomial_three_term beta z t c hc j)
    simp only [Nat.add_sub_cancel]
    calc
      _ = ((z - ((j + 1 : ℕ) : ℂ) + (2 * ((j + 1 : ℕ) : ℂ) + beta) * t) *
          binomialValue c t (j + 1)) / r ^ (j + 1) := by ring
      _ = ((beta + ((j + 1 : ℕ) : ℂ)) * binomialValue c t (j + 2) +
          ((j + 1 : ℕ) : ℂ) * r ^ 2 * binomialValue c t j) / r ^ (j + 1) := by rw [hrec]
      _ = _ := by
        simp only [show j + 2 = (j + 1) + 1 by omega, pow_succ]
        field_simp [hr]

/-- A zero of a nondegenerate diagonal produces the precise weighted Jacobi
recurrence used in the disk estimate. -/
theorem source_diagonal_root_disk (beta : ℝ) (hbeta : 0 < beta) (z t : ℂ)
    (n : ℕ) (ht : 0 ≤ t.im) (hz : 0 < z.im)
    (hzero : binomialValue (sourceCoefficient beta z) t (n + 1) = 0) :
    ‖z + ((beta / 2 : ℝ) : ℂ)‖ ≤ (n : ℝ) + beta / 2 := by
  by_cases ht0 : t = 0
  · have hn : monicDiagonalValue beta z t (n + 1) ≠ 0 := by
      rw [ht0, monicDiagonalValue_at_zero beta hbeta]
      exact fallingProduct_ne_zero z hz.ne' _
    exact False.elim (hn (by simp [monicDiagonalValue, hzero]))
  by_cases ht1 : t = 1
  · have hn : monicDiagonalValue beta z t (n + 1) ≠ 0 := by
      rw [ht1, monicDiagonalValue_at_one beta hbeta]
      apply ascendingProduct_ne_zero
      simpa using hz.ne'
    exact False.elim (hn (by simp [monicDiagonalValue, hzero]))
  have hprod : t * (1 - t) ≠ 0 :=
    mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t * (1 - t)) (by decide : 0 < (2 : ℕ))
  have hs0 : s ≠ 0 := by
    intro h
    exact hprod (by simpa [h] using hs.symm)
  let r : ℂ := Complex.I * s
  have hr : r ≠ 0 := mul_ne_zero Complex.I_ne_zero hs0
  have hr2 : r ^ 2 = -t * (1 - t) := by
    dsimp [r]
    rw [mul_pow, Complex.I_sq, hs]
    ring
  let q : ℕ → ℂ := fun j => binomialValue (sourceCoefficient beta z) t j / r ^ j
  have hq0 : q 0 ≠ 0 := by simp [q, binomialValue, sourceCoefficient_zero]
  have hqn : q (n + 1) = 0 := by simp [q, hzero]
  apply jacobi_disk_bound beta hbeta q hq0 z t s n hs ht hz hqn
  intro j hj
  exact binomial_jacobi_relation (beta : ℂ) z t r hr hr2
    (sourceCoefficient beta z) (sourceCoefficient_step beta hbeta z) j

theorem source_diagonal_nonzero (beta : ℝ) (hbeta : 0 < beta) (z t : ℂ)
    (n : ℕ) (hn : 0 < n) (ht : 0 ≤ t.im) (hz : 0 < z.im)
    (houtside : (n : ℝ) - 1 + beta / 2 < ‖z + ((beta / 2 : ℝ) : ℂ)‖) :
    binomialValue (sourceCoefficient beta z) t n ≠ 0 := by
  cases n with
  | zero => omega
  | succ n =>
    intro hzero
    have h := source_diagonal_root_disk beta hbeta z t n ht hz hzero
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at houtside
    exact not_lt_of_ge h houtside

/-- Independent real parameters satisfy the upper-half-plane disk bound. -/
theorem source_upper_root_disk (beta : ℝ) (hbeta : 0 < beta) (as : List ℝ)
    (hn : 0 < as.length) (z : ℂ) (hz : 0 < z.im)
    (hzero : coefficientPairing (sourceCoefficient beta z) (parameterPolynomial as) = 0) :
    ‖z + ((beta / 2 : ℝ) : ℂ)‖ ≤ (as.length : ℝ) - 1 + beta / 2 := by
  by_contra h
  apply coefficientPairing_product_ne_zero as (sourceCoefficient beta z) _ hzero
  intro t ht
  exact source_diagonal_nonzero beta hbeta z t as.length hn ht hz (lt_of_not_ge h)

theorem sourceCoefficient_conj (beta : ℝ) (z : ℂ) (n : ℕ) :
    sourceCoefficient beta (conj z) n = conj (sourceCoefficient beta z n) := by
  simp [sourceCoefficient, fallingProduct, map_prod]

theorem coefficientPairing_product_conj (as : List ℝ) (c : ℕ → ℂ) :
    coefficientPairing (fun k => conj (c k)) (parameterPolynomial as) =
      conj (coefficientPairing c (parameterPolynomial as)) := by
  induction as generalizing c with
  | nil => simp [parameterPolynomial, coefficientPairing_one]
  | cons a as ih =>
    simp only [parameterPolynomial_cons, coefficientPairing_linear_mul, ih,
      map_add, map_mul, Complex.conj_ofReal]

theorem source_product_conj (beta : ℝ) (z : ℂ) (as : List ℝ) :
    coefficientPairing (sourceCoefficient beta (conj z)) (parameterPolynomial as) =
      conj (coefficientPairing (sourceCoefficient beta z) (parameterPolynomial as)) := by
  have heq : sourceCoefficient beta (conj z) = fun k => conj (sourceCoefficient beta z k) :=
    funext (sourceCoefficient_conj beta z)
  rw [heq, coefficientPairing_product_conj]

/-- The stronger disk theorem for every finite independent parameter vector
in `[0,1]`, using the source's literal factorial coefficients. -/
theorem source_root_disk (beta : ℝ) (hbeta : 0 < beta) (as : List ℝ)
    (hn : 0 < as.length) (ha : ∀ a ∈ as, 0 ≤ a ∧ a ≤ 1) (z : ℂ)
    (hzero : coefficientPairing (sourceCoefficient beta z) (parameterPolynomial as) = 0) :
    ‖z + ((beta / 2 : ℝ) : ℂ)‖ ≤ (as.length : ℝ) - 1 + beta / 2 := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hconj : coefficientPairing (sourceCoefficient beta (conj z))
        (parameterPolynomial as) = 0 := by rw [source_product_conj, hzero, map_zero]
    have him : 0 < (conj z).im := by simpa using neg_pos.mpr hz
    have h := source_upper_root_disk beta hbeta as hn (conj z) him hconj
    have heq : conj z + ((beta / 2 : ℝ) : ℂ) = conj (z + ((beta / 2 : ℝ) : ℂ)) := by
      rw [map_add, Complex.conj_ofReal]
    simpa only [heq, Complex.norm_conj] using h
  · have heq : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hz]
    rw [heq] at hzero ⊢
    have hinterval := source_real_root_interval beta hbeta as ha z.re hzero
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · exact source_upper_root_disk beta hbeta as hn z hz hzero

theorem source_root_modulus (beta : ℝ) (hbeta : 0 < beta) (as : List ℝ)
    (hn : 0 < as.length) (ha : ∀ a ∈ as, 0 ≤ a ∧ a ≤ 1) (z : ℂ)
    (hzero : coefficientPairing (sourceCoefficient beta z) (parameterPolynomial as) = 0) :
    ‖z‖ ≤ (as.length : ℝ) - 1 + beta := by
  have h := source_root_disk beta hbeta as hn ha z hzero
  have hnorm : ‖((beta / 2 : ℝ) : ℂ)‖ = beta / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri := norm_sub_le (z + ((beta / 2 : ℝ) : ℂ)) ((beta / 2 : ℝ) : ℂ)
  rw [add_sub_cancel_right, hnorm] at htri
  linarith

end VishnyakovaRootRadius
end

open Prove2MeVishnyakovaWeightedRootDisk

open scoped BigOperators

/-! Bridge (new for this port): evaluation of the platform's `interpolation b a` at `z` is the
repository's coefficient pairing of `sourceCoefficient b z` with `parameterPolynomial (List.ofFn a)`. -/
namespace VishnyakovaBridge

open Polynomial

theorem param_eq {n : ℕ} (a : Fin n → ℝ) :
    VishnyakovaRootRadius.parameterPolynomial (List.ofFn a) =
      (transformed a).map Complex.ofRealHom := by
  rw [VishnyakovaRootRadius.parameterPolynomial_eq_map, List.map_ofFn, List.prod_ofFn]
  unfold transformed
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [add_comm]

theorem transformed_natDegree_le {n : ℕ} (a : Fin n → ℝ) : (transformed a).natDegree ≤ n := by
  unfold transformed
  calc (∏ i, (X + C (a i))).natDegree ≤ ∑ i, (X + C (a i)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = ∑ _i : Fin n, (1 : ℕ) := Finset.sum_congr rfl (fun i _ => natDegree_X_add_C (a i))
    _ = n := by simp

theorem eval_falling (k : ℕ) (z : ℂ) :
    (falling k).eval z = VishnyakovaRootRadius.fallingProduct z k := by
  simp [falling, VishnyakovaRootRadius.fallingProduct, eval_prod]

theorem eval_interpolation {n : ℕ} (b : ℝ) (a : Fin n → ℝ) (z : ℂ) :
    (interpolation b a).eval z =
      VishnyakovaRootRadius.coefficientPairing (VishnyakovaRootRadius.sourceCoefficient b z)
        (VishnyakovaRootRadius.parameterPolynomial (List.ofFn a)) := by
  rw [param_eq]
  unfold VishnyakovaRootRadius.coefficientPairing
  have hdeg : ((transformed a).map Complex.ofRealHom).natDegree < n + 1 := by
    rw [natDegree_map]
    exact Nat.lt_succ_of_le (transformed_natDegree_le a)
  rw [Polynomial.sum_over_range' (f := fun k a => a * VishnyakovaRootRadius.sourceCoefficient b z k)
    _ (fun k => zero_mul _) (n + 1) hdeg]
  unfold interpolation
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, eval_falling, coeff_map]
  unfold VishnyakovaRootRadius.sourceCoefficient rising
  simp only [Complex.ofRealHom_eq_coe]
  push_cast
  unfold VishnyakovaRootRadius.risingProduct
  push_cast
  ring

end VishnyakovaBridge

theorem solution (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b)
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (z : ℂ) (hz : (interpolation b a).eval z = 0) :
    ‖z + (b : ℂ) / 2‖ ≤ (n : ℝ) - 1 + b / 2 := by
  rw [VishnyakovaBridge.eval_interpolation] at hz
  have hlen : (List.ofFn a).length = n := List.length_ofFn
  have h := VishnyakovaRootRadius.source_root_disk b hb (List.ofFn a) (by omega)
    (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ha i)
    z hz
  rw [hlen] at h
  have he : ((b / 2 : ℝ) : ℂ) = (b : ℂ) / 2 := by push_cast; ring
  rw [he] at h
  exact h
