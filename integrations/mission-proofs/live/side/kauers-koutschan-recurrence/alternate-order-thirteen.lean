import Mathlib
import Definitions.Def_Prove2MeKauersKoutschan

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
the modules lean/Conjectures/KauersKoutschan*.lean in the import closure of
KauersKoutschanSupplement.lean (https://github.com/1337isnot1337/solved-conjectures), curated by
OpenAI Codex and Cinna Davis (research issue #218). The order-thirteen operator is the one
published by Spahn and Zeilberger for OEIS A189281 (factorization due to Mark van Hoeij); the
order-eight recurrence is Conjecture 10 of Kauers and Koutschan (arXiv:2202.07966). Used under the MIT License:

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

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `set_option autoImplicit false` added; backports
`ite_eq_left h` -> `if_pos h`, `ite_eq_right h` -> `if_neg h`,
`MvPolynomial.monomial_mul_monomial` -> `MvPolynomial.monomial_mul`; the local list `c` in the
certificate modules renamed `cc` (with all of Mathlib imported, `c[...]` is cycle notation); and
the second private `bit_le_one` (KauersKoutschanMaskExpansion) renamed `bit_le_one'` because two
modules declare a private lemma of that name. The source's seven `decide +kernel` checks are
unchanged (no `native_decide`). New: the namespace `KauersKoutschanBridge` (the platform's
`Allowed`/`count` agree with the source's `avoidsStepTwo`/`permutationCount`, and its `b`, `c`
with the source's `zeilbergerB`, `zeilbergerC`) and the final `solution`, which unfolds the
source's `orderThirteen` in `permutationCount_orderThirteen`.
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/KauersKoutschanTracePolynomials.lean =====
section
/-! The two-variable trace identity supplies an elementary antiderivative
for the Schur moment in the written proof. -/

namespace KauersKoutschan

open Polynomial

variable {R : Type*} [CommRing R]

/-- Complete homogeneous characters in the trace, with determinant fixed. -/
noncomputable def traceComplete (d : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * traceComplete d (n + 1) - C d * traceComplete d n

/-- The sum of the two powers of the roots of the characteristic polynomial. -/
noncomputable def tracePower (d : R) : ℕ → R[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * tracePower d (n + 1) - C d * tracePower d n

theorem tracePower_eval (a b : R) (n : ℕ) :
    (tracePower (a * b) n).eval (a + b) = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tracePower]
  | one => simp [tracePower]
  | more n ih₀ ih₁ =>
    rw [tracePower, eval_sub, eval_mul, eval_mul, eval_X, eval_C, ih₀, ih₁]
    simp only [pow_succ]
    ring

theorem traceComplete_eval_mul_difference (a b : R) (n : ℕ) :
    (a - b) * (traceComplete (a * b) n).eval (a + b) = a ^ (n + 1) - b ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [traceComplete]
  | one => simp [traceComplete, pow_succ]; ring
  | more n ih₀ ih₁ =>
    rw [traceComplete, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
    simp only [pow_succ] at ih₀ ih₁ ⊢
    linear_combination (a + b) * ih₁ - a * b * ih₀

theorem tracePower_eq_complete_difference (d : R) (n : ℕ) :
    tracePower d (n + 2) = traceComplete d (n + 2) - C d * traceComplete d n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePower, traceComplete]; ring
  | one => simp [tracePower, traceComplete]; ring
  | more n ih₀ ih₁ =>
    change X * tracePower d (n + 3) - C d * tracePower d (n + 2) =
      traceComplete d (n + 4) - C d * traceComplete d (n + 2)
    rw [show traceComplete d (n + 4) =
      X * traceComplete d (n + 3) - C d * traceComplete d (n + 2) by rfl, ih₁, ih₀]
    have hc : traceComplete d (n + 2) =
        X * traceComplete d (n + 1) - C d * traceComplete d n := rfl
    linear_combination C d * hc

/-- Holding the determinant fixed, the derivative of the next power sum is
the degree times the complete homogeneous character. -/
theorem derivative_tracePower (d : R) (n : ℕ) :
    derivative (tracePower d (n + 1)) = ((n + 1 : ℕ) : R[X]) * traceComplete d n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePower, traceComplete]
  | one => simp [tracePower, traceComplete, derivative_mul]; ring
  | more n ih₀ ih₁ =>
    rw [show tracePower d (n + 2 + 1) =
      X * tracePower d (n + 2) - C d * tracePower d (n + 1) by rfl]
    rw [derivative_sub, derivative_mul, derivative_mul, derivative_X, derivative_C, ih₁, ih₀]
    rw [tracePower_eq_complete_difference]
    rw [show traceComplete d (n + 2) =
        X * traceComplete d (n + 1) - C d * traceComplete d n by rfl]
    push_cast
    ring

theorem map_eval_traceComplete {S : Type*} [CommRing S] (f : R →+* S) (d t : R) (n : ℕ) :
    f ((traceComplete d n).eval t) = (traceComplete (f d) n).eval (f t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [traceComplete]
  | one => simp [traceComplete]
  | more n h₀ h₁ =>
    simp only [traceComplete, eval_sub, eval_mul, eval_X, eval_C, map_sub, map_mul, h₀, h₁]

theorem traceComplete_eval_scale (d t c : R) (n : ℕ) :
    (traceComplete (c ^ 2 * d) n).eval (c * t) = c ^ n * (traceComplete d n).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [traceComplete]
  | one => simp [traceComplete]
  | more n h₀ h₁ =>
    simp only [traceComplete, eval_sub, eval_mul, eval_X, eval_C]
    rw [h₀, h₁]
    simp only [pow_succ]
    ring

theorem traceComplete_eval_equal_roots (a : R) (n : ℕ) :
    (traceComplete (a * a) n).eval (a + a) = ((n + 1 : ℕ) : R) * a ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [traceComplete]
  | one => simp [traceComplete]; ring
  | more n h₀ h₁ =>
    simp only [traceComplete, eval_sub, eval_mul, eval_X, eval_C, h₀, h₁, pow_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanAffineTraceMoment.lean =====
section
/-! The normalized two-coordinate Schur moment can be integrated along the trace
using the characteristic power sum, with the determinant fixed. -/

namespace KauersKoutschan

open Polynomial MeasureTheory

theorem affine_trace_integral (d u v : ℝ) (n : ℕ) :
    (↑(n + 1 : ℕ) : ℝ) * (v - u) *
      (∫ t in (0 : ℝ)..1, (traceComplete d n).eval (u + (v - u) * t)) =
      (tracePower d (n + 1)).eval v - (tracePower d (n + 1)).eval u := by
  let f (t : ℝ) := (tracePower d (n + 1)).eval (u + (v - u) * t)
  have hf (t : ℝ) :
      HasDerivAt f ((↑(n + 1 : ℕ) : ℝ) * (v - u) *
        (traceComplete d n).eval (u + (v - u) * t)) t := by
    have ha : HasDerivAt (fun x : ℝ => u + (v - u) * x) (v - u) t := by
      have ha' : HasDerivAt (fun x : ℝ => u + (v - u) * x) (0 + (v - u) * 1) t :=
        (hasDerivAt_const t u).add ((hasDerivAt_id t).const_mul (v - u))
      simpa only [zero_add, mul_one] using ha'
    have hg := ((tracePower d (n + 1)).hasDerivAt (u + (v - u) * t)).comp t ha
    rw [derivative_tracePower, eval_mul, eval_natCast] at hg
    have hh : (↑(n + 1 : ℕ) : ℝ) * (v - u) * (traceComplete d n).eval (u + (v - u) * t) =
        (↑(n + 1 : ℕ) : ℝ) * (traceComplete d n).eval (u + (v - u) * t) * (v - u) := by ring
    rw [hh]
    exact hg
  have hc : Continuous (fun t : ℝ => (↑(n + 1 : ℕ) : ℝ) * (v - u) *
      (traceComplete d n).eval (u + (v - u) * t)) :=
    continuous_const.mul ((traceComplete d n).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hf t) (hc.intervalIntegrable 0 1)
  rw [← intervalIntegral.integral_const_mul, hi]
  simp only [f, mul_one, mul_zero, add_zero]
  rw [show u + (v - u) = v by ring]

/-- With positive radius and distinct scalings, the normalized uniform
coordinate integral is the product of the two complete characters. -/
theorem normalized_trace_moment (a b radius : ℝ) (n : ℕ)
    (hr : 0 < radius) (hab : a ≠ b) :
    let d := (1 - radius) * a * b
    let u := -a + (radius - 1) * b
    let v := (radius - 1) * a - b
    (↑(n + 1 : ℕ) : ℝ) * (∫ t in (0 : ℝ)..1, (traceComplete d n).eval (u + (v - u) * t)) =
      (traceComplete (a * b) n).eval (a + b) *
        (traceComplete (1 - radius) n).eval (radius - 2) := by
  dsimp only
  let d := (1 - radius) * a * b
  let u := -a + (radius - 1) * b
  let v := (radius - 1) * a - b
  have hU : (tracePower d (n + 1)).eval u = (-a) ^ (n + 1) + ((radius - 1) * b) ^ (n + 1) := by
    rw [show d = (-a) * ((radius - 1) * b) by dsimp [d]; ring]
    exact tracePower_eval (-a) ((radius - 1) * b) (n + 1)
  have hV : (tracePower d (n + 1)).eval v = ((radius - 1) * a) ^ (n + 1) + (-b) ^ (n + 1) := by
    rw [show d = ((radius - 1) * a) * (-b) by dsimp [d]; ring]
    exact tracePower_eval ((radius - 1) * a) (-b) (n + 1)
  have hA := traceComplete_eval_mul_difference a b n
  have hR : radius * (traceComplete (1 - radius) n).eval (radius - 2) =
      (radius - 1) ^ (n + 1) - (-1 : ℝ) ^ (n + 1) := by
    have he := traceComplete_eval_mul_difference (radius - 1) (-1 : ℝ) n
    rw [show radius - 1 - -1 = radius by ring,
      show (radius - 1) * -1 = 1 - radius by ring,
      show radius - 1 + -1 = radius - 2 by ring] at he
    exact he
  have hdifference : (tracePower d (n + 1)).eval v - (tracePower d (n + 1)).eval u =
      (radius * (a - b)) *
        ((traceComplete (a * b) n).eval (a + b) * (traceComplete (1 - radius) n).eval (radius - 2)) := by
    calc
      _ = ((radius - 1) ^ (n + 1) - (-1 : ℝ) ^ (n + 1)) * (a ^ (n + 1) - b ^ (n + 1)) := by
        rw [hU, hV, ← neg_one_mul a, ← neg_one_mul b]
        simp only [mul_pow]
        ring
      _ = _ := by rw [← hA, ← hR]; ring
  have hi := affine_trace_integral d u v n
  rw [hdifference] at hi
  have hvu : v - u = radius * (a - b) := by dsimp [u, v]; ring
  apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt hr) (sub_ne_zero.mpr hab))
  change (radius * (a - b)) * ((↑(n + 1 : ℕ) : ℝ) *
    (∫ t in (0 : ℝ)..1, (traceComplete d n).eval (u + (v - u) * t))) = _
  exact (show _ = _ from
    calc
      (radius * (a - b)) * ((↑(n + 1 : ℕ) : ℝ) *
        (∫ t in (0 : ℝ)..1, (traceComplete d n).eval (u + (v - u) * t))) =
          (↑(n + 1 : ℕ) : ℝ) * (v - u) *
            (∫ t in (0 : ℝ)..1, (traceComplete d n).eval (u + (v - u) * t)) := by rw [hvu]; ring
      _ = _ := hi)

/-- The same normalized coordinate integral, including coincident scalings. -/
theorem normalized_trace_moment_all (a b radius : ℝ) (n : ℕ) (hr : 0 < radius) :
    let d := (1 - radius) * a * b
    let u := -a + (radius - 1) * b
    let v := (radius - 1) * a - b
    (↑(n + 1 : ℕ) : ℝ) * (∫ t in (0 : ℝ)..1, (traceComplete d n).eval (u + (v - u) * t)) =
      (traceComplete (a * b) n).eval (a + b) *
        (traceComplete (1 - radius) n).eval (radius - 2) := by
  by_cases hab : a = b
  · subst b
    dsimp only
    have hu : -a + (radius - 1) * a = a * (radius - 2) := by ring
    have hv : (radius - 1) * a - a = a * (radius - 2) := by ring
    have hd : (1 - radius) * a * a = a ^ 2 * (1 - radius) := by ring
    rw [hu, hv, hd]
    simp only [sub_self, zero_mul, add_zero, intervalIntegral.integral_const,
      sub_zero, one_smul, traceComplete_eval_scale, traceComplete_eval_equal_roots]
    ring
  · exact normalized_trace_moment a b radius n hr hab

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanDividedSum.lean =====
section
/-! The divided-difference sum recurrence in §4 of the Kauers–Koutschan proof. -/

open scoped BigOperators

namespace KauersKoutschan

def sign (n : ℕ) : ℚ := (-1) ^ n

theorem sign_succ (n : ℕ) : sign (n + 1) = -sign n := by
  simp [sign, pow_succ]

theorem sign_add_two (n : ℕ) : sign (n + 2) = sign n := by
  rw [show n + 2 = (n + 1) + 1 by omega, sign_succ, sign_succ, neg_neg]

theorem sign_sq (n : ℕ) : sign n * sign n = 1 := by
  induction n with
  | zero => norm_num [sign]
  | succ n ih => rw [sign_succ, neg_mul_neg, ih]

/-- The signed derangement numbers, including the initial moment. -/
def moment : ℕ → ℚ
  | 0 => 1
  | n + 1 => -(n + 1 : ℚ) * moment n + 1

def derangement (n : ℕ) : ℚ := sign n * moment n

theorem derangement_succ (n : ℕ) :
    derangement (n + 1) = (n + 1 : ℚ) * derangement n + sign (n + 1) := by
  simp only [derangement, moment, sign_succ]
  ring

private def denom (m k : ℕ) : ℚ := 2 * (k : ℚ) - m

/-- The centered summand vanishes by the field's convention for division by zero. -/
def dividedSum (m : ℕ) : ℚ :=
  sign m * ∑ k ∈ Finset.range (m + 1), moment k / denom m k

def momentSum (m : ℕ) : ℚ :=
  sign m * ∑ k ∈ Finset.range (m + 1), moment k

theorem momentSum_succ (m : ℕ) :
    momentSum (m + 1) = derangement (m + 1) - momentSum m := by
  rw [momentSum, Finset.sum_range_succ, derangement, momentSum, sign_succ]
  ring

private theorem sign_add (m n : ℕ) : sign (m + n) = sign m * sign n :=
  pow_add (-1 : ℚ) m n

/-- The exact divided difference from equation (3). -/
def dividedDifference (k j : ℕ) : ℚ :=
  (sign j * derangement k - sign k * derangement j) / ((k : ℚ) - j)

private theorem sum_pair (m : ℕ) (f : ℕ → ℚ) (hcenter : 2 ∣ m → f (m / 2) = 0) :
    (∑ j ∈ Finset.range (m + 1), f j) =
      ∑ j ∈ Finset.range ((m + 1) / 2), (f j + f (m - j)) := by
  let h := (m + 1) / 2
  let r := m + 1 - h
  have hrh : r + h = m + 1 := by dsimp [r, h]; omega
  have hl : (∑ j ∈ Finset.range r, f j) = ∑ j ∈ Finset.range h, f j := by
    rcases (show r = h ∨ r = h + 1 by dsimp [r, h]; omega) with he | ho
    · rw [he]
    · rw [ho, Finset.sum_range_succ]
      have hmh : m = 2 * h := by dsimp [r, h] at *; omega
      have hh : m / 2 = h := by omega
      rw [← hh, hcenter ⟨h, hmh⟩, add_zero]
  have hu : (∑ j ∈ Finset.range h, f (r + j)) =
      ∑ j ∈ Finset.range h, f (m - j) := by
    rw [← Finset.sum_range_reflect (fun j => f (r + j)) h]
    apply Finset.sum_congr rfl
    intro j hj
    have hjh := Finset.mem_range.mp hj
    congr 1
    omega
  change _ = ∑ j ∈ Finset.range h, _
  rw [← hrh, Finset.sum_range_add, hl, hu, Finset.sum_add_distrib]

/-- The two representations of the full sum in §4 agree at every index. -/
theorem dividedSum_eq_pair_sum (m : ℕ) :
    dividedSum m =
      ∑ j ∈ Finset.range ((m + 1) / 2), dividedDifference (m - j) j := by
  rw [dividedSum, sum_pair m (fun k => moment k / denom m k), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
    have hd : denom m j = -((↑(m - j) : ℚ) - j) := by
      simp only [denom, Nat.cast_sub hjm]
      ring
    have hd' : denom m (m - j) = (↑(m - j) : ℚ) - j := by
      simp only [denom, Nat.cast_sub hjm]
      ring
    have hs : sign j * sign (m - j) = sign m := by
      rw [← sign_add, show j + (m - j) = m by omega]
    rw [hd, hd', div_neg, neg_add_eq_sub, div_sub_div_same, ← mul_div_assoc]
    simp only [dividedDifference, derangement, ← mul_assoc, hs, mul_comm (sign (m - j)) (sign j)]
    ring
  · rintro ⟨k, hk⟩
    have hhalf : m / 2 = k := by omega
    have hzero : denom m k = 0 := by rw [hk]; simp [denom]
    rw [hhalf, hzero, div_zero]

/-- The omitted pairs in equation (6), with denominators independent of the base index. -/
theorem truncated_pair_sum (h s cutoff : ℕ) (hc : cutoff ≤ (s + 1) / 2) :
    (∑ j ∈ Finset.range (h + cutoff), dividedDifference (2 * h + s - j) j) =
      dividedSum (2 * h + s) -
        ∑ i ∈ Finset.range ((s + 1) / 2 - cutoff),
          sign s * (moment (h + s - (cutoff + i)) - moment (h + (cutoff + i))) /
            ((s - 2 * (cutoff + i) : ℕ) : ℚ) := by
  have hsplit : (2 * h + s + 1) / 2 =
      (h + cutoff) + ((s + 1) / 2 - cutoff) := by omega
  have hsplitSum := Finset.sum_range_add (fun j => dividedDifference (2 * h + s - j) j)
    (h + cutoff) ((s + 1) / 2 - cutoff)
  have htail :
      (∑ i ∈ Finset.range ((s + 1) / 2 - cutoff),
        dividedDifference (2 * h + s - (h + cutoff + i)) (h + cutoff + i)) =
        ∑ i ∈ Finset.range ((s + 1) / 2 - cutoff),
          sign s * (moment (h + s - (cutoff + i)) - moment (h + (cutoff + i))) /
            ((s - 2 * (cutoff + i) : ℕ) : ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hib := Finset.mem_range.mp hi
    have hj : 2 * (cutoff + i) < s := by omega
    have hupper : 2 * h + s - (h + cutoff + i) = h + s - (cutoff + i) := by omega
    rw [hupper, show h + cutoff + i = h + (cutoff + i) by omega]
    have hden : (↑(h + s - (cutoff + i)) : ℚ) - ↑(h + (cutoff + i)) =
        ↑(s - 2 * (cutoff + i)) := by
      push_cast [Nat.cast_sub (show cutoff + i ≤ h + s by omega),
        Nat.cast_sub (show 2 * (cutoff + i) ≤ s by omega)]
      ring
    have hsign : sign (h + (cutoff + i)) * sign (h + s - (cutoff + i)) = sign s := by
      rw [← sign_add, show h + (cutoff + i) + (h + s - (cutoff + i)) = 2 * h + s by omega,
        sign_add]
      simp [sign, pow_mul]
    simp only [dividedDifference, derangement, hden, ← mul_assoc, hsign,
      mul_comm (sign (h + s - (cutoff + i))) (sign (h + (cutoff + i)))]
    ring
  rw [dividedSum_eq_pair_sum, hsplit, hsplitSum, htail]
  abel

private theorem recip_sum_zero (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), 1 / denom m k) = 0 := by
  set s : ℚ := ∑ k ∈ Finset.range (m + 1), 1 / denom m k
  have h : s = -s := by
    change (∑ k ∈ Finset.range (m + 1), 1 / denom m k) =
      -(∑ k ∈ Finset.range (m + 1), 1 / denom m k)
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := by simpa using (Finset.mem_range.mp hk)
    have hr : denom m (m - k) = -denom m k := by
      simp only [denom, Nat.cast_sub hkm]
      ring
    rw [show m + 1 - 1 - k = m - k by omega, hr, div_neg]
  linarith

private theorem sum_center (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), if denom m k = 0 then moment k else 0) =
      if m % 2 = 0 then moment (m / 2) else 0 := by
  classical
  have heq (k : ℕ) : denom m k = 0 ↔ 2 * k = m := by
    unfold denom
    rw [sub_eq_zero]
    exact_mod_cast (Iff.rfl : 2 * k = m ↔ 2 * k = m)
  simp_rw [heq]
  by_cases hm : m % 2 = 0
  · rw [if_pos hm]
    simp_rw [show ∀ k : ℕ, (2 * k = m) ↔ k = m / 2 by omega]
    simp [show m / 2 < m + 1 by omega]
  · rw [if_neg hm]
    exact Finset.sum_eq_zero fun k _ => if_neg (by omega)

private theorem sign_even (m : ℕ) (hm : m % 2 = 0) : sign m = 1 := by
  rw [show m = 2 * (m / 2) by omega, sign, pow_mul]
  norm_num

private theorem weighted_sum (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), moment (k + 1) / denom m k) =
      -((m + 2 : ℚ) / 2) * (∑ k ∈ Finset.range (m + 1), moment k / denom m k)
        - (∑ k ∈ Finset.range (m + 1), moment k) / 2
        + (if m % 2 = 0 then moment (m / 2) else 0) / 2 := by
  classical
  have step (k : ℕ) : moment (k + 1) / denom m k =
      -((m + 2 : ℚ) / 2) * (moment k / denom m k) - moment k / 2 +
      (if denom m k = 0 then moment k else 0) / 2 + 1 / denom m k := by
    by_cases hk : denom m k = 0
    · simp [hk]
    · rw [moment, if_neg hk]
      field_simp [hk]
      unfold denom
      ring
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, sum_center, recip_sum_zero, add_zero]

/-- Equation (5), with the center correction at even indices. -/
theorem dividedSum_add_two (m : ℕ) :
    dividedSum (m + 2) =
      derangement (m + 1) - ((m + 2 : ℚ) / 2) * dividedSum m - momentSum m / 2 +
        (if m % 2 = 0 then moment (m / 2) else 0) / 2 := by
  rw [dividedSum, sign_add_two]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hden (k : ℕ) : denom (m + 2) (k + 1) = denom m k := by
    simp only [denom, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  simp_rw [hden]
  rw [weighted_sum]
  have hend : moment 0 / denom (m + 2) 0 + moment (m + 2) / denom (m + 2) (m + 2) =
      -moment (m + 1) := by
    simp only [moment, denom, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_add, Nat.cast_ofNat]
    have h : (m : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hden (m + 1)] at hend
  have hcenter :
      sign m * (if m % 2 = 0 then moment (m / 2) else 0) =
        if m % 2 = 0 then moment (m / 2) else 0 := by
    split_ifs with h
    · rw [sign_even m h, one_mul]
    · rw [mul_zero]
  rw [derangement, sign_succ, dividedSum, momentSum]
  linear_combination sign m * hend + hcenter / 2

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanFactorialMoment.lean =====
section
/-! The factorial moment of a power of X - 1 is the literal derangement moment. -/

namespace KauersKoutschan

open Polynomial

variable {R : Type*} [CommRing R]

/-- The exact linear moment functional sending X^k to k factorial. -/
noncomputable def factorialMoment : R[X] →ₗ[R] R :=
  Polynomial.lsum (R := R) (fun k : ℕ => (k.factorial : R) • (LinearMap.id : R →ₗ[R] R))

theorem factorialMoment_monomial (k : ℕ) (a : R) :
    factorialMoment (monomial k a) = (k.factorial : R) * a := by
  simp [factorialMoment, Polynomial.lsum, sum_monomial_index, smul_eq_mul]

theorem factorialMoment_C (a : R) : factorialMoment (C a) = a := by
  simpa using factorialMoment_monomial 0 a

theorem factorialMoment_X_pow (k : ℕ) : factorialMoment (X ^ k : R[X]) = k.factorial := by
  rw [show (X ^ k : R[X]) = monomial k 1 by simp [← C_mul_X_pow_eq_monomial]]
  simp [factorialMoment_monomial]

/-- Formal integration by parts for the factorial functional. -/
theorem factorialMoment_derivative (p : R[X]) :
    factorialMoment (derivative p) = factorialMoment p - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, map_add, hp, hq, eval_add]
    ring
  | monomial k a =>
    cases k with
    | zero => simp [factorialMoment_C]
    | succ k =>
      rw [derivative_monomial_succ, factorialMoment_monomial, factorialMoment_monomial, eval_monomial]
      simp [Nat.factorial_succ]
      ring

/-- The source's shifted factorial moment is exactly the derangement sequence
used in the finite divided differences. -/
theorem factorialMoment_shifted_power (n : ℕ) :
    factorialMoment ((X - 1 : ℚ[X]) ^ n) = derangement n := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : ℚ[X]) = C (1 : ℚ) by simp, factorialMoment_C]
    norm_num [derangement, moment, sign]
  | succ n ih =>
    have h := factorialMoment_derivative ((X - 1 : ℚ[X]) ^ (n + 1))
    rw [derivative_pow_succ, derivative_sub, derivative_X, derivative_one, sub_zero,
      mul_one, C_mul', map_smul, ih] at h
    simp only [smul_eq_mul, eval_pow, eval_sub, eval_X, eval_one, zero_sub] at h
    rw [derangement_succ, sign]
    linear_combination -h

theorem map_factorialMoment {S : Type*} [CommRing S] (f : R →+* S) (p : R[X]) :
    f (factorialMoment p) = factorialMoment (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [factorialMoment_monomial]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanUniformMoment.lean =====
section
/-! The uniform conditional coordinate moments give the exact two independent
factorials after the radial moment is taken. -/

namespace KauersKoutschan

open Polynomial MeasureTheory

/-- The two factorial moments agree with the radial factorial and uniform
fraction decomposition on every pair of monomials. -/
theorem uniform_monomial_factorial_moment (a b : ℕ) :
    factorialMoment (X ^ (a + b + 1) : ℝ[X]) *
      (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) =
      (a.factorial : ℝ) * (b.factorial : ℝ) := by
  rw [factorialMoment_X_pow]
  have hg := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (a : ℂ) + 1) (t := (b : ℂ) + 1)
    (by simp; positivity) (by simp; positivity)
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show ((a : ℂ) + 1) + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at hg
  let realIntegral : ℝ := ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b
  have hb : Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) + 1) = (realIntegral : ℂ) := by
    dsimp only [realIntegral]
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    congr 1
    funext x
    simp [Complex.cpow_natCast]
  rw [hb] at hg
  have hr := congrArg Complex.re hg
  simpa [Complex.mul_re] using hr.symm

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanBivariateMoment.lean =====
section
/-! Exact radial reduction for arbitrary two-variable polynomials. -/

open scoped BigOperators

namespace KauersKoutschan

open Polynomial MeasureTheory

abbrev TwoVariablePolynomial := MvPolynomial (Fin 2) ℝ

/-- Coefficientwise expectation for two independent unit factorial moments. -/
noncomputable def independentFactorialMoment (p : TwoVariablePolynomial) : ℝ :=
  ∑ d ∈ p.support, p.coeff d * ((d 0).factorial : ℝ) * ((d 1).factorial : ℝ)

private noncomputable abbrev uniformBeta (a b : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b

/-- Average over the fraction of the radius assigned to the first coordinate.
The radius factor is included in the polynomial for the factorial moment. -/
noncomputable def radialAverage (p : TwoVariablePolynomial) : ℝ[X] :=
  ∑ d ∈ p.support, C (p.coeff d * uniformBeta (d 0) (d 1)) * X ^ (d 0 + d 1 + 1)

theorem factorialMoment_radialAverage (p : TwoVariablePolynomial) :
    factorialMoment (radialAverage p) = independentFactorialMoment p := by
  classical
  rw [radialAverage, map_sum, independentFactorialMoment]
  apply Finset.sum_congr rfl
  intro d _
  rw [C_mul', map_smul]
  have h := uniform_monomial_factorial_moment (d 0) (d 1)
  change factorialMoment ((X : ℝ[X]) ^ (d 0 + d 1 + 1)) * uniformBeta (d 0) (d 1) = _ at h
  simp only [smul_eq_mul]
  linear_combination p.coeff d * h

/-- The substitution x₀ = r t, x₁ = r (1 - t). -/
def radialCoordinates (r t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then r * t else r * (1 - t)

private theorem bivariate_eval_radial (p : TwoVariablePolynomial) (r t : ℝ) :
    MvPolynomial.eval (radialCoordinates r t) p =
      ∑ d ∈ p.support, p.coeff d * ((r * t) ^ (d 0) * (r * (1 - t)) ^ (d 1)) := by
  classical
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro d _
  rw [Fin.prod_univ_two]
  simp [radialCoordinates]

/-- Evaluation of the radial polynomial agrees with the actual uniform
coordinate integral for every radius. -/
theorem radialAverage_eval (p : TwoVariablePolynomial) (r : ℝ) :
    (radialAverage p).eval r = r *
      (∫ t in (0 : ℝ)..1, MvPolynomial.eval (radialCoordinates r t) p) := by
  classical
  change evalRingHom r (radialAverage p) = _
  rw [radialAverage, map_sum]
  calc
    _ = r * ∑ d ∈ p.support,
        (∫ t in (0 : ℝ)..1, p.coeff d * ((r * t) ^ (d 0) * (r * (1 - t)) ^ (d 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      change (C (p.coeff d * uniformBeta (d 0) (d 1)) * X ^ (d 0 + d 1 + 1)).eval r = _
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      have hi : (fun t : ℝ => p.coeff d * ((r * t) ^ (d 0) * (r * (1 - t)) ^ (d 1))) =
          (fun t : ℝ => (p.coeff d * r ^ (d 0) * r ^ (d 1)) * (t ^ (d 0) * (1 - t) ^ (d 1))) := by
        funext t
        simp only [mul_pow]
        ring
      rw [hi, intervalIntegral.integral_const_mul]
      change p.coeff d * uniformBeta (d 0) (d 1) * r ^ (d 0 + d 1 + 1) =
        r * ((p.coeff d * r ^ (d 0) * r ^ (d 1)) * uniformBeta (d 0) (d 1))
      rw [pow_add, pow_add, pow_one]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum]
      · simp_rw [bivariate_eval_radial p r]
      · intro d _
        have hc : Continuous (fun t : ℝ =>
            p.coeff d * ((r * t) ^ (d 0) * (r * (1 - t)) ^ (d 1))) := by fun_prop
        exact hc.intervalIntegrable 0 1

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanRadialSchurMoment.lean =====
section
/-! The exact radial factorial average of the normalized Schur character. -/

namespace KauersKoutschan

open Polynomial

/-- Multiply the homogeneous character by the determinant twist of degree j
and the radial factor X. -/
noncomputable def weightedRadialCharacter (j m : ℕ) : ℚ[X] :=
  X * (1 - X) ^ j * (traceComplete (1 - X : ℚ[X]) m).eval (X - 2)

theorem weightedRadialCharacter_eq_powers (j m : ℕ) :
    weightedRadialCharacter j m =
      C (sign j) * (X - 1) ^ (j + (m + 1)) -
        C (sign (j + (m + 1))) * (X - 1) ^ j := by
  have h := traceComplete_eval_mul_difference (X - 1 : ℚ[X]) (-1 : ℚ[X]) m
  rw [show (X : ℚ[X]) - 1 - -1 = X by ring,
    show ((X : ℚ[X]) - 1) * -1 = 1 - X by ring,
    show (X : ℚ[X]) - 1 + -1 = X - 2 by ring] at h
  unfold weightedRadialCharacter
  calc
    _ = (1 - X) ^ j * (X * (traceComplete (1 - X : ℚ[X]) m).eval (X - 2)) := by ring
    _ = (1 - X) ^ j * ((X - 1) ^ (m + 1) - (-1 : ℚ[X]) ^ (m + 1)) := by rw [h]
    _ = _ := by
      rw [show (1 - X : ℚ[X]) = (-1) * (X - 1) by ring, mul_pow]
      simp only [sign, map_pow, map_neg, map_one, pow_add, map_mul]
      ring

/-- The normalized radial factorial average is exactly the rational divided
difference used in the sixteen-mask recurrence sum. -/
theorem radial_factorial_schur_moment (j m : ℕ) :
    factorialMoment (weightedRadialCharacter j m) / (m + 1 : ℚ) =
      dividedDifference (j + (m + 1)) j := by
  rw [weightedRadialCharacter_eq_powers, map_sub, C_mul', C_mul', map_smul, map_smul,
    factorialMoment_shifted_power, factorialMoment_shifted_power, dividedDifference]
  push_cast
  simp only [smul_eq_mul]
  congr 1
  ring

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanSchurMoment.lean =====
section
/-! The two-factorial expectation of the exact trace–determinant character. -/

namespace KauersKoutschan

open Polynomial MeasureTheory

private noncomputable abbrev realWeightedRadial (j m : ℕ) : ℝ[X] :=
  (weightedRadialCharacter j m).map (Rat.castHom ℝ)

private theorem realWeightedRadial_eval (j m : ℕ) (r : ℝ) :
    (realWeightedRadial j m).eval r =
      r * (1 - r) ^ j * (traceComplete (1 - r) m).eval (r - 2) := by
  let f : ℚ[X] →+* ℝ := (evalRingHom r).comp (mapRingHom (Rat.castHom ℝ))
  change f (weightedRadialCharacter j m) = _
  rw [weightedRadialCharacter, map_mul, map_mul, map_pow, map_eval_traceComplete]
  simp [f]

/-- The form of the character in the two squared Gaussian coordinates. -/
noncomputable def bivariateSchurCharacter (a b : ℝ) (j m : ℕ) : TwoVariablePolynomial :=
  let x : TwoVariablePolynomial := MvPolynomial.X (0 : Fin 2)
  let y : TwoVariablePolynomial := MvPolynomial.X (1 : Fin 2)
  let d := MvPolynomial.C (a * b) * (1 - x - y)
  let t := MvPolynomial.C a * (x - 1) + MvPolynomial.C b * (y - 1)
  d ^ j * (traceComplete d m).eval t

private theorem bivariateSchurCharacter_eval (a b r t : ℝ) (j m : ℕ) :
    MvPolynomial.eval (radialCoordinates r t) (bivariateSchurCharacter a b j m) =
      ((1 - r) * a * b) ^ j *
        (traceComplete ((1 - r) * a * b) m).eval
          ((-a + (r - 1) * b) + (((r - 1) * a - b) - (-a + (r - 1) * b)) * t) := by
  unfold bivariateSchurCharacter
  simp only [map_mul, map_pow, map_eval_traceComplete, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_add, map_sub, map_one]
  have hd : a * b * (1 - radialCoordinates r t 0 - radialCoordinates r t 1) = (1 - r) * a * b := by
    simp [radialCoordinates]
    ring
  have ht : a * (radialCoordinates r t 0 - 1) + b * (radialCoordinates r t 1 - 1) =
      (-a + (r - 1) * b) + (((r - 1) * a - b) - (-a + (r - 1) * b)) * t := by
    simp [radialCoordinates]
    ring
  rw [hd, ht]

private noncomputable abbrev diagonalCharacter (a b : ℝ) (j m : ℕ) : ℝ :=
  (a * b) ^ j * (traceComplete (a * b) m).eval (a + b)

private theorem radialAverage_bivariateSchurCharacter (a b : ℝ) (j m : ℕ) :
    (↑(m + 1 : ℕ) : ℝ) • radialAverage (bivariateSchurCharacter a b j m) =
      diagonalCharacter a b j m • realWeightedRadial j m := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro r hr
  change (0 : ℝ) < r at hr
  change ((↑(m + 1 : ℕ) : ℝ) • radialAverage (bivariateSchurCharacter a b j m)).eval r =
    (diagonalCharacter a b j m • realWeightedRadial j m).eval r
  rw [eval_smul, eval_smul, smul_eq_mul, smul_eq_mul, radialAverage_eval, realWeightedRadial_eval]
  simp_rw [bivariateSchurCharacter_eval a b r]
  rw [intervalIntegral.integral_const_mul]
  let u := -a + (r - 1) * b
  let v := (r - 1) * a - b
  let d := (1 - r) * a * b
  let I := ∫ t in (0 : ℝ)..1, (traceComplete d m).eval (u + (v - u) * t)
  have h : (↑(m + 1 : ℕ) : ℝ) * I =
      (traceComplete (a * b) m).eval (a + b) * (traceComplete (1 - r) m).eval (r - 2) :=
    normalized_trace_moment_all a b r m hr
  change (↑(m + 1 : ℕ) : ℝ) * (r * (d ^ j * I)) =
    diagonalCharacter a b j m * (r * (1 - r) ^ j * (traceComplete (1 - r) m).eval (r - 2))
  unfold diagonalCharacter
  rw [show d = (1 - r) * (a * b) by dsimp [d]; ring, mul_pow]
  linear_combination (r * (1 - r) ^ j * (a * b) ^ j) * h

/-- The independent factorial average gives exactly the Schur scalar in the
written proof, expressed as a rational derangement divided difference. -/
theorem independent_factorial_schur_moment (a b : ℝ) (j m : ℕ) :
    independentFactorialMoment (bivariateSchurCharacter a b j m) =
      diagonalCharacter a b j m * (dividedDifference (j + (m + 1)) j : ℝ) := by
  have h := congrArg (factorialMoment (R := ℝ)) (radialAverage_bivariateSchurCharacter a b j m)
  simp only [map_smul, smul_eq_mul, factorialMoment_radialAverage] at h
  have hm := map_factorialMoment (Rat.castHom ℝ) (weightedRadialCharacter j m)
  change ((factorialMoment (R := ℚ) (weightedRadialCharacter j m) : ℚ) : ℝ) =
    factorialMoment (realWeightedRadial j m) at hm
  rw [← hm] at h
  have hc := radial_factorial_schur_moment j m
  have hn : (m + 1 : ℚ) ≠ 0 := by positivity
  have hc' := (div_eq_iff hn).mp hc
  have hs : ((factorialMoment (R := ℚ) (weightedRadialCharacter j m) : ℚ) : ℝ) =
      (dividedDifference (j + (m + 1)) j : ℝ) * (↑(m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hc'
  rw [hs] at h
  apply mul_left_cancel₀ (by positivity : (↑(m + 1 : ℕ) : ℝ) ≠ 0)
  linear_combination h

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanPolynomialMoments.lean =====
section
/-! Preserve the row-marker polynomials through the two factorial moments. -/

open scoped BigOperators

namespace KauersKoutschan

open Polynomial

variable {R : Type*} [CommRing R]

private def coefficientsLinear : MvPolynomial (Fin 2) R →ₗ[R] ((Fin 2 →₀ ℕ) →₀ R) where
  toFun p := AddMonoidAlgebra.coeff p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two-coordinate factorial functional with arbitrary coefficient ring. -/
noncomputable def factorialMomentPair : MvPolynomial (Fin 2) R →ₗ[R] R :=
  (Finsupp.lsum R fun d : Fin 2 →₀ ℕ =>
    ((d 0).factorial * (d 1).factorial : R) • (LinearMap.id : R →ₗ[R] R)).comp coefficientsLinear

theorem factorialMomentPair_apply (p : MvPolynomial (Fin 2) R) :
    factorialMomentPair p =
      ∑ d ∈ p.support, p.coeff d * ((d 0).factorial : R) * ((d 1).factorial : R) := by
  classical
  simp only [factorialMomentPair, LinearMap.comp_apply, Finsupp.coe_lsum, Finsupp.sum,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  change ((d 0).factorial : R) * ((d 1).factorial : R) * p.coeff d = _
  ring

theorem factorialMomentPair_monomial (d : Fin 2 →₀ ℕ) (a : R) :
    factorialMomentPair (MvPolynomial.monomial d a) = a * ((d 0).factorial : R) * ((d 1).factorial : R) := by
  classical
  by_cases h : a = 0
  · simp [h]
  · simp [factorialMomentPair_apply, MvPolynomial.support_monomial, h]

theorem map_factorialMomentPair {S : Type*} [CommRing S]
    (f : R →+* S) (p : MvPolynomial (Fin 2) R) :
    f (factorialMomentPair p) = factorialMomentPair (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial d a => simp [factorialMomentPair_monomial]

/-- The character with coefficient-ring values for the two scalings. -/
noncomputable def genericSchurCharacter (a b : R) (j m : ℕ) : MvPolynomial (Fin 2) R :=
  let x := MvPolynomial.X (0 : Fin 2)
  let y := MvPolynomial.X (1 : Fin 2)
  let d := MvPolynomial.C (a * b) * (1 - x - y)
  let t := MvPolynomial.C a * (x - 1) + MvPolynomial.C b * (y - 1)
  d ^ j * (traceComplete d m).eval t

theorem map_genericSchurCharacter {S : Type*} [CommRing S]
    (f : R →+* S) (a b : R) (j m : ℕ) :
    MvPolynomial.map f (genericSchurCharacter a b j m) = genericSchurCharacter (f a) (f b) j m := by
  simp only [genericSchurCharacter, map_mul, map_pow, map_eval_traceComplete,
    MvPolynomial.map_C, MvPolynomial.map_X, map_add, map_sub, map_one]

noncomputable abbrev rowMarker (i : Fin 2) : TwoVariablePolynomial := MvPolynomial.X i

/-- The moment factorization holds as an equality of the literal
row-marker polynomials. -/
theorem polynomial_factorial_schur_moment (j m : ℕ) :
    let u := rowMarker 0
    let v := rowMarker 1
    factorialMomentPair (genericSchurCharacter u v j m) =
      (u * v) ^ j * (traceComplete (u * v) m).eval (u + v) *
        MvPolynomial.C (dividedDifference (j + (m + 1)) j : ℝ) := by
  dsimp only
  apply MvPolynomial.funext
  intro f
  rw [map_factorialMomentPair, map_genericSchurCharacter, map_mul, map_mul, map_pow,
    map_eval_traceComplete, MvPolynomial.eval_C, map_mul, map_add]
  simp only [rowMarker, MvPolynomial.eval_X]
  rw [factorialMomentPair_apply]
  exact independent_factorial_schur_moment (f 0) (f 1) j m

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanTraceProducts.lean =====
section
/-! The two-variable Cauchy product, directly in trace–determinant coordinates. -/

open scoped BigOperators

namespace KauersKoutschan

open Polynomial

variable {R : Type*} [CommRing R]

theorem traceComplete_product_step (d : R) (p q : ℕ) :
    traceComplete d (p + 1) * traceComplete d (q + 1) =
      traceComplete d (p + q + 2) + C d * traceComplete d p * traceComplete d q := by
  have hrec (k : ℕ) : traceComplete d (k + 2) =
      X * traceComplete d (k + 1) - C d * traceComplete d k := rfl
  induction p using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.zero_add, traceComplete, mul_one]
    ring
  | one =>
    rw [show 1 + q + 2 = (q + 1) + 2 by omega, hrec (q + 1), hrec q]
    simp only [traceComplete]
    ring
  | more p h₀ h₁ =>
    rw [show p + 2 + 1 = (p + 1) + 2 by omega, hrec (p + 1)]
    rw [sub_mul, mul_assoc, mul_assoc, h₁, h₀]
    rw [show p + 2 + q + 2 = (p + q + 2) + 2 by omega, hrec (p + q + 2), hrec p,
      show p + 1 + q + 2 = (p + q + 2) + 1 by omega]
    ring

/-- The product of the two homogeneous traces splits by the common twist
index j, with one term for every j up to min(p,q). -/
theorem traceComplete_product (d : R) (p q : ℕ) :
    traceComplete d p * traceComplete d q =
      ∑ j ∈ Finset.range (min p q + 1), C d ^ j * traceComplete d (p + q - 2 * j) := by
  induction p generalizing q with
  | zero => simp [traceComplete]
  | succ p ih =>
    cases q with
    | zero => simp [traceComplete]
    | succ q =>
      rw [traceComplete_product_step, mul_assoc (C d), ih q, show min (p + 1) (q + 1) = min p q + 1 by omega]
      rw [Finset.sum_range_succ' (fun j => C d ^ j *
        traceComplete d (p + 1 + (q + 1) - 2 * j)) (min p q + 1)]
      simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, Finset.mul_sum]
      rw [show p + 1 + (q + 1) = p + q + 2 by omega, add_comm (traceComplete d (p + q + 2))]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show p + q + 2 - 2 * (j + 1) = p + q - 2 * j by omega, pow_succ]
      ring

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanWeightedCompositions.lean =====
section
/-! The ordinary first-block recurrence for arbitrary weights on compositions. -/

open scoped BigOperators

namespace KauersKoutschan

private def prependComposition (n : ℕ) (q : Σ k : Fin (n + 1), Composition (n - k)) :
    Composition (n + 1) where
  blocks := (q.1.val + 1) :: q.2.blocks
  blocks_pos := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · omega
    · exact q.2.blocks_pos h
  blocks_sum := by
    rw [List.sum_cons, q.2.blocks_sum]
    have hk := q.1.isLt
    omega

private noncomputable def firstPartEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), Composition (n - k)) ≃ Composition (n + 1) :=
  Equiv.ofBijective (prependComposition n) ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hl : (i.val + 1) :: a.blocks = (j.val + 1) :: b.blocks :=
      congrArg Composition.blocks h
    have hij : i = j := Fin.ext (by have := (List.cons.inj hl).1; omega)
    subst j
    have hab : a = b := Composition.ext (List.cons.inj hl).2
    subst b
    rfl, by
    intro c
    cases h : c.blocks with
    | nil =>
      have hc := c.blocks_sum
      rw [h, List.sum_nil] at hc
      omega
    | cons a l =>
      have ha := c.blocks_pos (show a ∈ c.blocks by rw [h]; simp)
      have hc := c.blocks_sum
      rw [h, List.sum_cons] at hc
      let i : Fin (n + 1) := ⟨a - 1, by omega⟩
      let tail : Composition (n - i) := {
        blocks := l
        blocks_pos := fun hj => c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem _ hj)
        blocks_sum := by dsimp [i]; omega }
      refine ⟨⟨i, tail⟩, Composition.ext ?_⟩
      change ((a - 1 + 1) :: l) = c.blocks
      rw [show a - 1 + 1 = a by omega, h]⟩

/-- Sum the product of part weights over all compositions of n. -/
noncomputable def weightedCompositionSum {R : Type*} [CommSemiring R]
    (weight : ℕ → R) (n : ℕ) : R :=
  ∑ c : Composition n, (c.blocks.map weight).prod

theorem weightedCompositionSum_zero {R : Type*} [CommSemiring R] (weight : ℕ → R) :
    weightedCompositionSum weight 0 = 1 := by
  let empty : Composition 0 := ⟨[], by simp, by simp⟩
  unfold weightedCompositionSum
  rw [Fintype.sum_eq_single empty]
  · rfl
  · intro c hc
    have hEmpty : c.blocks = [] := by
      cases h : c.blocks with
      | nil => rfl
      | cons a l =>
        have ha := c.blocks_pos (show a ∈ c.blocks by rw [h]; simp)
        have hs := c.blocks_sum
        rw [h, List.sum_cons] at hs
        omega
    exact (hc (Composition.ext hEmpty)).elim

/-- Weighting the first part leaves an unrestricted weighted composition
of the remaining length. -/
theorem weightedCompositionSum_succ {R : Type*} [CommSemiring R] (weight : ℕ → R) (n : ℕ) :
    weightedCompositionSum weight (n + 1) =
      ∑ k : Fin (n + 1), weight (k.val + 1) * weightedCompositionSum weight (n - k) := by
  classical
  unfold weightedCompositionSum
  calc
    _ = ∑ q : Σ k : Fin (n + 1), Composition (n - k),
      weight (q.1.val + 1) * (q.2.blocks.map weight).prod := by
      apply Fintype.sum_equiv (firstPartEquiv n).symm
      intro c
      let q := (firstPartEquiv n).symm c
      have hc : prependComposition n q = c := (firstPartEquiv n).apply_symm_apply c
      rw [← hc]
      change (weight (q.1.val + 1) * (q.2.blocks.map weight).prod) = _
      rw [show (firstPartEquiv n).symm (prependComposition n q) = q from
        (firstPartEquiv n).symm_apply_apply q]
    _ = _ := by rw [Fintype.sum_sigma]; simp_rw [Finset.mul_sum]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanColumnSeries.lean =====
section
/-! The formal column generating series of the signed block compositions. -/

open scoped BigOperators

namespace KauersKoutschan

open PowerSeries Finset

variable {R : Type*} [CommRing R]

noncomputable def compositionSeries (w : ℕ → R) : R⟦X⟧ := mk (weightedCompositionSum w)

private noncomputable def firstWeightSeries (w : ℕ → R) : R⟦X⟧ :=
  mk (fun n => if n = 0 then 0 else w n)

theorem compositionSeries_first_weight (w : ℕ → R) :
    compositionSeries w = 1 + firstWeightSeries w * compositionSeries w := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [compositionSeries, firstWeightSeries, weightedCompositionSum_zero]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero _), zero_add,
      PowerSeries.coeff_mul, Nat.antidiagonal_succ, sum_cons, sum_map, Nat.antidiagonal_eq_map, sum_map]
    simp only [compositionSeries, firstWeightSeries, PowerSeries.coeff_mk]
    change weightedCompositionSum w (n + 1) =
      ((if (0 : ℕ) = 0 then 0 else w 0) * weightedCompositionSum w (n + 1)) +
        ∑ k ∈ Finset.range (n + 1),
          (if k + 1 = 0 then 0 else w (k + 1)) * weightedCompositionSum w (n - k)
    simp [weightedCompositionSum_succ]
    exact Fin.sum_univ_eq_sum_range (fun k => w (k + 1) * weightedCompositionSum w (n - k)) _

private noncomputable def signedGeometric (u : R) : R⟦X⟧ :=
  mk (fun n => if n = 0 then 0 else (-1) ^ (n - 1) * u ^ n)

private theorem signedGeometric_cancel (u : R) :
    (1 + C u * X) * signedGeometric u = C u * X := by
  rw [add_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [signedGeometric, PowerSeries.coeff_mul, PowerSeries.coeff_X]
  | succ n =>
    cases n with
    | zero => simp [signedGeometric, PowerSeries.coeff_succ_X_mul]
    | succ n =>
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, signedGeometric,
        PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one,
        PowerSeries.coeff_X, if_neg (show n + 1 + 1 ≠ 1 by omega), mul_zero, pow_succ]
      ring

private def columnWeight (u v x y : R) (n : ℕ) : R :=
  (-1) ^ (n - 1) * (x * u ^ n + y * v ^ n)

/-- One ordered column of blocks, with its sign, row length, and row moment markers. -/
noncomputable abbrev signedColumnSeries (u v x y : R) : R⟦X⟧ :=
  compositionSeries (columnWeight u v x y)

private theorem columnWeight_series (u v x y : R) :
    firstWeightSeries (columnWeight u v x y) =
      C x * signedGeometric u + C y * signedGeometric v := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [firstWeightSeries, signedGeometric]
  | succ n =>
    simp only [firstWeightSeries, signedGeometric, columnWeight, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero _)]
    ring

/-- Clearing the two geometric denominators yields the exact quadratic
trace–determinant denominator for the original column compositions. -/
theorem signedColumnSeries_denominator (u v x y : R) :
    (1 - C ((x - 1) * u + (y - 1) * v) * X + C ((1 - x - y) * u * v) * X ^ 2) *
      signedColumnSeries u v x y = (1 + C u * X) * (1 + C v * X) := by
  let F := signedColumnSeries u v x y
  let A : R⟦X⟧ := 1 + C u * X
  let B : R⟦X⟧ := 1 + C v * X
  let G := C x * signedGeometric u + C y * signedGeometric v
  have hF : F = 1 + G * F := by
    have h := compositionSeries_first_weight (columnWeight u v x y)
    rw [columnWeight_series] at h
    exact h
  have ha : A * signedGeometric u = C u * X := signedGeometric_cancel u
  have hb : B * signedGeometric v = C v * X := signedGeometric_cancel v
  have hd : 1 - C ((x - 1) * u + (y - 1) * v) * X +
      C ((1 - x - y) * u * v) * X ^ 2 = A * B * (1 - G) := by
    simp only [map_mul, map_add, map_sub, map_one]
    unfold G
    linear_combination C x * B * ha + C y * A * hb
  rw [hd]
  change A * B * (1 - G) * F = A * B
  linear_combination A * B * hF

/-- The homogeneous trace polynomials as coefficients of a formal series. -/
noncomputable def traceSeries (d t : R) : R⟦X⟧ :=
  mk (fun n => (traceComplete d n).eval t)

private theorem traceSeries_denominator (d t : R) :
    (1 - C t * X + C d * X ^ 2) * traceSeries d t = 1 := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, pow_two, mul_assoc, mul_assoc X X]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [traceSeries, traceComplete]
  | succ n =>
    cases n with
    | zero =>
      simp [traceSeries, traceComplete, PowerSeries.coeff_succ_X_mul]
    | succ n =>
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero _), traceSeries, PowerSeries.coeff_mk]
      rw [show traceComplete d (n + 1 + 1) =
        Polynomial.X * traceComplete d (n + 1) - Polynomial.C d * traceComplete d n by rfl,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      ring

/-- The signed composition series is exactly the homogeneous trace series
times the four-choice numerator for a single column. -/
theorem signedColumnSeries_eq_traceSeries (u v x y : R) :
    signedColumnSeries u v x y =
      ((1 + C u * X) * (1 + C v * X)) *
        traceSeries ((1 - x - y) * u * v) ((x - 1) * u + (y - 1) * v) := by
  let F := signedColumnSeries u v x y
  let A : R⟦X⟧ := (1 + C u * X) * (1 + C v * X)
  let d := (1 - x - y) * u * v
  let t := (x - 1) * u + (y - 1) * v
  let D : R⟦X⟧ := 1 - C t * X + C d * X ^ 2
  let H := traceSeries d t
  have hF : D * F = A := signedColumnSeries_denominator u v x y
  have hH : D * H = 1 := traceSeries_denominator d t
  change F = A * H
  calc
    F = (D * H) * F := by rw [hH, one_mul]
    _ = (D * F) * H := by ring
    _ = A * H := by rw [hF]

theorem signedColumnSeries_coeff (u v x y : R) (n : ℕ) :
    coeff n (signedColumnSeries u v x y) =
      let d := (1 - x - y) * u * v
      let t := (x - 1) * u + (y - 1) * v
      (traceComplete d n).eval t +
        (if 1 ≤ n then (u + v) * (traceComplete d (n - 1)).eval t else 0) +
        (if 2 ≤ n then (u * v) * (traceComplete d (n - 2)).eval t else 0) := by
  let H := traceSeries ((1 - x - y) * u * v) ((x - 1) * u + (y - 1) * v)
  rw [signedColumnSeries_eq_traceSeries]
  change coeff n (((1 + C u * X) * (1 + C v * X)) * H) = _
  rw [show ((1 + C u * X) * (1 + C v * X)) * H =
    H + C (u + v) * (X * H) + C (u * v) * (X ^ 2 * H) by simp only [map_add, map_mul]; ring]
  have hx : coeff n (X * H) = if 1 ≤ n then coeff (n - 1) H else 0 := by
    simpa only [pow_one] using coeff_X_pow_mul' H 1 n
  rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hx,
    PowerSeries.coeff_X_pow_mul']
  simp [H, traceSeries, mul_ite]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanTraceCoefficients.lean =====
section
/-! Expand the diagonal character and apply the exact moment to two traces. -/

open scoped BigOperators

namespace KauersKoutschan

open Polynomial

private def geometricTraceSum {R : Type*} [CommRing R] (a b : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k)

private theorem geometricTraceSum_succ {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    geometricTraceSum a b (n + 1) = b * geometricTraceSum a b n + a ^ (n + 1) := by
  rw [geometricTraceSum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    geometricTraceSum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [show n + 1 - k = n - k + 1 by omega, pow_succ]
  ring

/-- On the two actual diagonal entries, the trace character has coefficient one
at each monomial of the indicated total degree. -/
theorem traceComplete_eval_geometric {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (traceComplete (a * b) n).eval (a + b) =
      ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) := by
  change (traceComplete (a * b) n).eval (a + b) = geometricTraceSum a b n
  induction n using Nat.twoStepInduction with
  | zero => simp [traceComplete, geometricTraceSum]
  | one => simp [traceComplete, geometricTraceSum, Finset.sum_range_succ]; ring
  | more n h₀ h₁ =>
    rw [traceComplete, eval_sub, eval_mul, eval_mul, eval_C, eval_X, h₀, h₁]
    calc
      _ = b * geometricTraceSum a b (n + 1) + a ^ (n + 2) := by
        have h := geometricTraceSum_succ a b n
        rw [pow_succ a (n + 1)]
        linear_combination a * h
      _ = _ := (geometricTraceSum_succ a b (n + 1)).symm

theorem eval_traceComplete_product {R : Type*} [CommRing R] (d t : R) (p q : ℕ) :
    (traceComplete d p).eval t * (traceComplete d q).eval t =
      ∑ j ∈ Finset.range (min p q + 1), d ^ j * (traceComplete d (p + q - 2 * j)).eval t := by
  have h := congrArg (evalRingHom t) (traceComplete_product d p q)
  have hc : evalRingHom t (C d) = d := eval_C
  simp only [map_mul, map_pow, map_sum, hc] at h
  exact h

noncomputable abbrev rowMarkedWeights := MvPolynomial (Fin 2) TwoVariablePolynomial

noncomputable abbrev markedColumns : PowerSeries rowMarkedWeights :=
  signedColumnSeries (MvPolynomial.C (rowMarker 0)) (MvPolynomial.C (rowMarker 1))
    (MvPolynomial.X 0) (MvPolynomial.X 1)

private noncomputable abbrev markedDeterminant : rowMarkedWeights :=
  MvPolynomial.C (rowMarker 0 * rowMarker 1) *
    (1 - MvPolynomial.X 0 - MvPolynomial.X 1)

private noncomputable abbrev markedTrace : rowMarkedWeights :=
  MvPolynomial.C (rowMarker 0) * (MvPolynomial.X 0 - 1) +
    MvPolynomial.C (rowMarker 1) * (MvPolynomial.X 1 - 1)

noncomputable abbrev markedHomogeneous (n : ℕ) : rowMarkedWeights :=
  (traceComplete markedDeterminant n).eval markedTrace

theorem factorialMomentPair_marked_trace_product (p q : ℕ) :
    factorialMomentPair (markedHomogeneous p * markedHomogeneous q) =
      ∑ j ∈ Finset.range (min p q + 1),
        (rowMarker 0 * rowMarker 1) ^ j *
          (traceComplete (rowMarker 0 * rowMarker 1) (p + q - 2 * j)).eval (rowMarker 0 + rowMarker 1) *
          MvPolynomial.C (dividedDifference (j + ((p + q - 2 * j) + 1)) j : ℝ) := by
  have h := eval_traceComplete_product markedDeterminant markedTrace p q
  change markedHomogeneous p * markedHomogeneous q =
    ∑ j ∈ Finset.range (min p q + 1),
      genericSchurCharacter (rowMarker 0) (rowMarker 1) j (p + q - 2 * j) at h
  rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact polynomial_factorial_schur_moment j (p + q - 2 * j)

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanAssignmentMonomials.lean =====
section
/-! Exact exponents and factorial weights of a chosen assignment of blocks. -/

open scoped BigOperators

namespace KauersKoutschan

noncomputable def blockMarker (row : Fin 2) (length : ℕ) : rowMarkedWeights :=
  MvPolynomial.X row * MvPolynomial.C (rowMarker row ^ length)

private theorem blockMarker_eq_monomial (row : Fin 2) (length : ℕ) :
    blockMarker row length = MvPolynomial.monomial (Finsupp.single row 1)
      (MvPolynomial.monomial (Finsupp.single row length) 1) := by
  rw [blockMarker, mul_comm, MvPolynomial.C_mul_X_eq_monomial, rowMarker, MvPolynomial.X_pow_eq_monomial]

theorem prod_blockMarker {Q : Type*} (S : Finset Q) (color : Q → Fin 2) (length : Q → ℕ) :
    (∏ q ∈ S, blockMarker (color q) (length q)) =
      MvPolynomial.monomial (∑ q ∈ S, Finsupp.single (color q) 1)
        (MvPolynomial.monomial (∑ q ∈ S, Finsupp.single (color q) (length q)) 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S h ih =>
    rw [Finset.prod_insert h, ih, blockMarker_eq_monomial,
      MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      Finset.sum_insert h, Finset.sum_insert h, mul_one]

theorem assignmentLength_exponent {Q : Type*} [Fintype Q] (color : Q → Fin 2)
    (length : Q → ℕ) (row : Fin 2) :
    (∑ q : Q, Finsupp.single (color q) (length q)) row =
      ∑ q : {q : Q // color q = row}, length q.1 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun q => color q = row)) (by simp) length,
    Finset.sum_filter, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro q _
  simp [Finsupp.single_apply, eq_comm]

theorem assignmentCount_exponent {Q : Type*} [Fintype Q] (color : Q → Fin 2) (row : Fin 2) :
    (∑ q : Q, Finsupp.single (color q) (1 : ℕ)) row = Fintype.card {q : Q // color q = row} := by
  classical
  rw [assignmentLength_exponent]
  simp

/-- A chosen assignment contributes its row-order factorials precisely to
the monomial with its two total row lengths. -/
theorem coeff_moment_assignment {Q : Type*} [Fintype Q] (color : Q → Fin 2)
    (length : Q → ℕ) (d : Fin 2 →₀ ℕ) :
    (factorialMomentPair (∏ q : Q, blockMarker (color q) (length q))).coeff d =
      if (∀ row, (∑ q : {q : Q // color q = row}, length q.1) = d row) then
        (∏ row : Fin 2, ((Fintype.card {q : Q // color q = row}).factorial : ℝ))
      else 0 := by
  classical
  rw [prod_blockMarker, factorialMomentPair_monomial, assignmentCount_exponent, assignmentCount_exponent]
  let f₀ := (Fintype.card {q : Q // color q = 0}).factorial
  let f₁ := (Fintype.card {q : Q // color q = 1}).factorial
  let e := ∑ q : Q, Finsupp.single (color q) (length q)
  change (MvPolynomial.monomial e (1 : ℝ) * (f₀ : TwoVariablePolynomial) *
    (f₁ : TwoVariablePolynomial)).coeff d = _
  rw [show MvPolynomial.monomial e (1 : ℝ) * (f₀ : TwoVariablePolynomial) *
    (f₁ : TwoVariablePolynomial) = MvPolynomial.C ((f₀ : ℝ) * f₁) * MvPolynomial.monomial e 1 by
      simp only [map_mul, map_natCast]; ring, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have heq :
      (∑ q : Q, Finsupp.single (color q) (length q)) = d ↔
        ∀ row, (∑ q : {q : Q // color q = row}, length q.1) = d row := by
    rw [Finsupp.ext_iff]
    simp only [assignmentLength_exponent]
  by_cases h : (∑ q : Q, Finsupp.single (color q) (length q)) = d
  · rw [if_pos h, if_pos (heq.mp h)]
    simp [Fin.prod_univ_two, f₀, f₁]
  · rw [if_neg h, if_neg (fun hc => h (heq.mpr hc)), mul_zero]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanPermutationCount.lean =====
section
/-! The actual permutations and signed adjacency selection in §1. -/

open scoped BigOperators

namespace KauersKoutschan

/-- The first vertex of a directed adjacency on one of the two parity chains. -/
def lower {n : ℕ} (i : Fin (n - 2)) : Fin n :=
  ⟨i, by have := i.isLt; omega⟩

/-- The second vertex of the same directed adjacency. -/
def upper {n : ℕ} (i : Fin (n - 2)) : Fin n :=
  ⟨(i : ℕ) + 2, by have := i.isLt; omega⟩

/-- The literal A189281 avoidance predicate, on zero-based indices and values. -/
def avoidsStepTwo {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin (n - 2), (p (upper i) : ℕ) ≠ (p (lower i) : ℕ) + 2

private def valueEdge {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin (n - 2)) : Prop :=
  (p.symm (upper i) : ℕ) = (p.symm (lower i) : ℕ) + 2

private theorem avoidsStepTwo_iff_no_valueEdge {n : ℕ} (p : Equiv.Perm (Fin n)) :
    avoidsStepTwo p ↔ ∀ e, ¬ valueEdge p e := by
  constructor
  · intro h e he
    have hh := (p.symm (upper e)).isLt
    let i : Fin (n - 2) := ⟨p.symm (lower e), by unfold valueEdge at he; omega⟩
    have hlo : lower i = p.symm (lower e) := Fin.ext rfl
    have hhi : upper i = p.symm (upper e) := Fin.ext he.symm
    apply h i
    rw [hlo, hhi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · intro h i hi
    have hh := (p (upper i)).isLt
    let e : Fin (n - 2) := ⟨p (lower i), by omega⟩
    have hlo : lower e = p (lower i) := Fin.ext rfl
    have hhi : upper e = p (upper i) := Fin.ext hi.symm
    apply h e
    unfold valueEdge
    rw [hlo, hhi, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

noncomputable def permutationCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (avoidsStepTwo (n := n))).card

/-- The permutations realizing a given adjacency of the value chains. -/
noncomputable def edgeEvent {n : ℕ} (i : Fin (n - 2)) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun p => valueEdge p i)

/-- Inclusion–exclusion over the original ordered value adjacencies. Each selected
subset contributes the signed number of permutations realizing every edge. -/
theorem permutationCount_inclusion_exclusion (n : ℕ) :
    (permutationCount n : ℤ) =
      ∑ s ∈ (Finset.univ : Finset (Fin (n - 2))).powerset,
        (-1 : ℤ) ^ s.card * (s.inf edgeEvent).card := by
  classical
  have hvalid : (Finset.univ : Finset (Fin (n - 2))).inf (fun i => (edgeEvent i)ᶜ) =
      Finset.univ.filter (avoidsStepTwo (n := n)) := by
    ext p
    have hmem (s : Finset (Fin (n - 2))) :
        p ∈ s.inf (fun i => (edgeEvent i)ᶜ) ↔ ∀ i ∈ s, ¬valueEdge p i := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s _ ih =>
        rw [Finset.inf_insert]
        change (p ∈ (edgeEvent i)ᶜ ∩ s.inf (fun i => (edgeEvent i)ᶜ)) ↔ _
        rw [Finset.mem_inter, ih]
        simp [edgeEvent]
    simp [hmem, avoidsStepTwo_iff_no_valueEdge]
  rw [permutationCount, ← hvalid, Finset.inclusion_exclusion_card_inf_compl]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanBlocks.lean =====
section
/-! Consecutive value-edge runs transport to consecutive position blocks. -/

namespace KauersKoutschan

theorem mem_edge_intersection {n : ℕ} (s : Finset (Fin (n - 2)))
    (p : Equiv.Perm (Fin n)) :
    p ∈ s.inf edgeEvent ↔
      ∀ e ∈ s, (p.symm (upper e) : ℕ) = (p.symm (lower e) : ℕ) + 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s _ ih =>
    rw [Finset.inf_insert]
    change (p ∈ edgeEvent e ∩ s.inf edgeEvent) ↔ _
    rw [Finset.mem_inter, ih]
    have he : p ∈ edgeEvent e ↔ (p.symm (upper e) : ℕ) = (p.symm (lower e) : ℕ) + 2 := by
      unfold edgeEvent
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl
    rw [he]
    simp

/-- The graph on the value chain has a chosen edge with this lower endpoint. -/
def selectedAt {n : ℕ} (s : Finset (Fin (n - 2))) (x : ℕ) : Prop :=
  x ∈ s.image Fin.val

/-- Every value block is sent by the inverse permutation to an ordered block
in one position parity chain, with each offset preserved exactly. -/
theorem inverse_preserves_block_offsets {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent)
    (b k : ℕ) (hb : b + 2 * k < n)
    (edges : ∀ j < k, selectedAt s (b + 2 * j)) :
    (p.symm ⟨b + 2 * k, hb⟩ : ℕ) = (p.symm ⟨b, by omega⟩ : ℕ) + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlast := edges k (Nat.lt_succ_self k)
    obtain ⟨e, he, hval⟩ := Finset.mem_image.mp hlast
    have hlow : lower e = ⟨b + 2 * k, by omega⟩ := Fin.ext hval
    have hhigh : upper e = ⟨b + 2 * (k + 1), hb⟩ := Fin.ext (by
      change (e : ℕ) + 2 = b + 2 * (k + 1)
      omega)
    have hstep := (mem_edge_intersection s p).mp hp e he
    rw [hlow, hhigh] at hstep
    have hprev := ih (by omega) (fun j hj => edges j (by omega))
    rw [hstep, hprev]
    omega

instance {n : ℕ} (s : Finset (Fin (n - 2))) (x : ℕ) : Decidable (selectedAt s x) :=
  inferInstanceAs (Decidable (x ∈ s.image Fin.val))

/-- The first value of the maximal selected run containing a value. -/
def blockStart {n : ℕ} (s : Finset (Fin (n - 2))) (v : ℕ) : ℕ :=
  if h : 2 ≤ v ∧ selectedAt s (v - 2) then blockStart s (v - 2) else v
termination_by v
decreasing_by omega

/-- Each value is reached from its block start by successive selected edges,
and the start itself has no selected incoming edge. -/
theorem blockStart_spec {n : ℕ} (s : Finset (Fin (n - 2))) (v : ℕ) :
    ¬ (2 ≤ blockStart s v ∧ selectedAt s (blockStart s v - 2)) ∧
      ∃ k, v = blockStart s v + 2 * k ∧
        ∀ j < k, selectedAt s (blockStart s v + 2 * j) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [blockStart]
    split_ifs with hv
    · obtain ⟨hfirst, k, hk, he⟩ := ih (v - 2) (by omega)
      refine ⟨hfirst, k + 1, by omega, ?_⟩
      intro j hj
      by_cases h : j < k
      · exact he j h
      · have hjk : j = k := by omega
        subst j
        rw [← hk]
        exact hv.2
    · exact ⟨hv, 0, by omega, fun j hj => False.elim (by omega)⟩

/-- Any run starting without an incoming edge has its stated start.
Together with `blockStart_spec` this gives a unique partition into runs. -/
theorem blockStart_of_run {n : ℕ} (s : Finset (Fin (n - 2))) (b k : ℕ)
    (hfirst : ¬ (2 ≤ b ∧ selectedAt s (b - 2)))
    (he : ∀ j < k, selectedAt s (b + 2 * j)) :
    blockStart s (b + 2 * k) = b := by
  induction k with
  | zero => simp [blockStart, hfirst]
  | succ k ih =>
    rw [blockStart, dif_pos ⟨by omega, by
      rw [show b + 2 * (k + 1) - 2 = b + 2 * k by omega]
      exact he k (Nat.lt_succ_self k)⟩,
      show b + 2 * (k + 1) - 2 = b + 2 * k by omega]
    exact ih (fun j hj => he j (by omega))

/-- A block head and an admissible offset along its selected value run. -/
def BlockOffsets {n : ℕ} (s : Finset (Fin (n - 2))) :=
  {q : ℕ × ℕ // q.1 + 2 * q.2 < n ∧
    ¬ (2 ≤ q.1 ∧ selectedAt s (q.1 - 2)) ∧
    ∀ j < q.2, selectedAt s (q.1 + 2 * j)}

/-- The literal parity-chain vertices are partitioned by the block coordinates,
including singleton blocks and empty chains. -/
def blockCoordinateEquiv {n : ℕ} (s : Finset (Fin (n - 2))) : Fin n ≃ BlockOffsets s where
  toFun v := ⟨(blockStart s v, ((v : ℕ) - blockStart s v) / 2), by
    obtain ⟨hfirst, k, hk, hr⟩ := blockStart_spec s (v : ℕ)
    have ht : ((v : ℕ) - blockStart s v) / 2 = k := by omega
    simpa only [ht, ← hk] using And.intro v.isLt (And.intro hfirst hr)⟩
  invFun q := ⟨q.1.1 + 2 * q.1.2, q.2.1⟩
  left_inv v := by
    obtain ⟨_, k, hk, _⟩ := blockStart_spec s (v : ℕ)
    apply Fin.ext
    change blockStart s v + 2 * (((v : ℕ) - blockStart s v) / 2) = v
    omega
  right_inv q := by
    obtain ⟨⟨b, k⟩, hn, hb, hk⟩ := q
    apply Subtype.ext
    change (blockStart s (b + 2 * k), (b + 2 * k - blockStart s (b + 2 * k)) / 2) = (b, k)
    rw [blockStart_of_run s b k hb hk]
    congr 1
    omega

/-- A parity and zero-based position in its chain. The two chain lengths are
`(n+1)/2` and `n/2`. -/
def PositionCoordinates (n : ℕ) :=
  {q : ℕ × ℕ // q.1 < 2 ∧ q.2 < (n + 1 - q.1) / 2}

def positionCoordinateEquiv (n : ℕ) : Fin n ≃ PositionCoordinates n where
  toFun v := ⟨((v : ℕ) % 2, (v : ℕ) / 2), by
    have hv := v.isLt
    dsimp only
    omega⟩
  invFun q := ⟨2 * q.1.2 + q.1.1, by
    obtain ⟨⟨e, j⟩, he, hj⟩ := q
    dsimp only at he hj ⊢
    omega⟩
  left_inv v := by
    apply Fin.ext
    change 2 * ((v : ℕ) / 2) + (v : ℕ) % 2 = v
    omega
  right_inv q := by
    obtain ⟨⟨e, j⟩, he, hj⟩ := q
    apply Subtype.ext
    change ((2 * j + e) % 2, (2 * j + e) / 2) = (e, j)
    exact Prod.ext (by dsimp only at he; omega) (by dsimp only at he; omega)

/-- The blocks of any realizing permutation cover both position chains without
overlaps, as witnessed by this equivalence. -/
def placedBlockEquiv {n : ℕ} (s : Finset (Fin (n - 2))) (p : Equiv.Perm (Fin n)) :
    BlockOffsets s ≃ PositionCoordinates n :=
  ((blockCoordinateEquiv s).symm.trans p.symm).trans (positionCoordinateEquiv n)

/-- Each block occupies successive offsets of one of the two position chains. -/
theorem placedBlockEquiv_apply {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (q : BlockOffsets s) :
    (placedBlockEquiv s p q).1 =
      let first := (p.symm ⟨q.1.1, by have := q.2.1; omega⟩ : ℕ)
      (first % 2, first / 2 + q.1.2) := by
  have hoff := inverse_preserves_block_offsets hp q.1.1 q.1.2 q.2.1 q.2.2.2
  change (((p.symm ⟨q.1.1 + 2 * q.1.2, q.2.1⟩ : ℕ) % 2),
      ((p.symm ⟨q.1.1 + 2 * q.1.2, q.2.1⟩ : ℕ) / 2)) = _
  rw [hoff]
  dsimp only
  exact Prod.ext (by omega) (by omega)

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanBlockLengths.lean =====
section
/-! Every maximal block carries a literal finite chain of offsets. -/

open scoped BigOperators

namespace KauersKoutschan

def BlockHeads {n : ℕ} (s : Finset (Fin (n - 2))) :=
  {b : Fin n // ¬ (2 ≤ (b : ℕ) ∧ selectedAt s ((b : ℕ) - 2))}

noncomputable instance {n : ℕ} (s : Finset (Fin (n - 2))) : Fintype (BlockHeads s) := by
  unfold BlockHeads
  classical
  infer_instance

def admissibleOffset {n : ℕ} (s : Finset (Fin (n - 2))) (b k : ℕ) : Prop :=
  b + 2 * k < n ∧ ∀ j < k, selectedAt s (b + 2 * j)

private theorem admissibleOffset_mono {n : ℕ} (s : Finset (Fin (n - 2))) (b : ℕ)
    {i j : ℕ} (hij : i ≤ j) (hj : admissibleOffset s b j) :
    admissibleOffset s b i := by
  exact ⟨by have := hj.1; omega, fun k hk => hj.2 k (by omega)⟩

private theorem exists_inadmissible {n : ℕ} (s : Finset (Fin (n - 2))) (b : ℕ) :
    ∃ k, ¬admissibleOffset s b k :=
  ⟨n, fun h => by have := h.1; omega⟩

/-- A block's length is the first offset outside the selected run. -/
noncomputable def runLength {n : ℕ} (s : Finset (Fin (n - 2))) (b : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_inadmissible s b)

theorem admissibleOffset_iff_lt_runLength {n : ℕ} (s : Finset (Fin (n - 2))) (b k : ℕ) :
    admissibleOffset s b k ↔ k < runLength s b := by
  classical
  unfold runLength
  constructor
  · intro hk
    by_contra hn
    have hfind := Nat.find_spec (exists_inadmissible s b)
    exact hfind (admissibleOffset_mono s b (by omega) hk)
  · intro hk
    by_contra hn
    have hle := Nat.find_min' (exists_inadmissible s b) hn
    omega

theorem runLength_pos {n : ℕ} (s : Finset (Fin (n - 2))) (b : Fin n) :
    0 < runLength s b :=
  (admissibleOffset_iff_lt_runLength s b 0).mp ⟨by simp, by omega⟩

/-- The selected blocks, indexed by their first values, partition exactly the
original (n) value-chain vertices. -/
noncomputable def blocksByLength {n : ℕ} (s : Finset (Fin (n - 2))) :
    Fin n ≃ Σ b : BlockHeads s, Fin (runLength s b.1) :=
  (blockCoordinateEquiv s).trans {
    toFun q := ⟨⟨⟨q.1.1, by have := q.2.1; omega⟩, q.2.2.1⟩,
      ⟨q.1.2, (admissibleOffset_iff_lt_runLength s q.1.1 q.1.2).mp ⟨q.2.1, q.2.2.2⟩⟩⟩
    invFun q := by
      have h := (admissibleOffset_iff_lt_runLength s q.1.1 q.2).mpr q.2.isLt
      exact ⟨(q.1.1, q.2), h.1, q.1.2, h.2⟩
    left_inv q := by apply Subtype.ext; rfl
    right_inv q := by rcases q with ⟨⟨⟨b, hb⟩, he⟩, ⟨k, hk⟩⟩; rfl }

theorem sum_runLength {n : ℕ} (s : Finset (Fin (n - 2))) :
    (∑ b : BlockHeads s, runLength s b.1) = n := by
  classical
  have h := Fintype.card_congr (blocksByLength s)
  simpa [Fintype.card_sigma] using h.symm

/-- The distinct placements of the block heads determine a realizing
permutation uniquely. -/
theorem realizing_eq_of_heads {n : ℕ} {s : Finset (Fin (n - 2))}
    {p q : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (hq : q ∈ s.inf edgeEvent)
    (hs : ∀ b : BlockHeads s, p.symm b.1 = q.symm b.1) : p = q := by
  have he : p.symm = q.symm := by
    ext v
    let z := blockCoordinateEquiv s v
    have hv : (blockCoordinateEquiv s).symm z = v := (blockCoordinateEquiv s).symm_apply_apply v
    rw [← hv]
    obtain ⟨⟨b, k⟩, hb, hfirst, hr⟩ := z
    change (p.symm ⟨b + 2 * k, hb⟩ : ℕ) = (q.symm ⟨b + 2 * k, hb⟩ : ℕ)
    have hhead := hs ⟨⟨b, by omega⟩, hfirst⟩
    rw [inverse_preserves_block_offsets hp b k hb hr, inverse_preserves_block_offsets hq b k hb hr,
      hhead]
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm he

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanOrderedRows.lean =====
section
/-! Ordered blocks of the correct total length construct a literal permutation. -/

open scoped BigOperators

namespace KauersKoutschan

abbrev RowHeads {n : ℕ} {s : Finset (Fin (n - 2))}
    (color : BlockHeads s → Fin 2) (row : Fin 2) :=
  {b : BlockHeads s // color b = row}

noncomputable instance {n : ℕ} {s : Finset (Fin (n - 2))}
    (color : BlockHeads s → Fin 2) (row : Fin 2) : Fintype (RowHeads color row) := by
  unfold RowHeads
  classical
  infer_instance

abbrev rowLength (n : ℕ) (row : Fin 2) : ℕ := (n + 1 - (row : ℕ)) / 2

def FitsRows {n : ℕ} {s : Finset (Fin (n - 2))} (color : BlockHeads s → Fin 2) : Prop :=
  ∀ row, (∑ b : RowHeads color row, runLength s b.1.1) = rowLength n row

abbrev RowOrders {n : ℕ} {s : Finset (Fin (n - 2))} (color : BlockHeads s → Fin 2) :=
  ∀ row : Fin 2, RowHeads color row ≃ Fin (Fintype.card (RowHeads color row))

def positionRows (n : ℕ) :
    PositionCoordinates n ≃ Σ row : Fin 2, Fin (rowLength n row) where
  toFun q := ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩⟩
  invFun q := ⟨(q.1, q.2), q.1.isLt, q.2.isLt⟩
  left_inv _ := Subtype.ext rfl
  right_inv q := by rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; rfl

private def blocksInRows {n : ℕ} {s : Finset (Fin (n - 2))} (color : BlockHeads s → Fin 2) :
    (Σ b : BlockHeads s, Fin (runLength s b.1)) ≃
      Σ row : Fin 2, Σ b : RowHeads color row, Fin (runLength s b.1.1) where
  toFun q := ⟨color q.1, ⟨q.1, rfl⟩, q.2⟩
  invFun q := ⟨q.2.1.1, q.2.2⟩
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨row, ⟨b, hb⟩, k⟩
    subst row
    rfl

private def orderedSigma {α : Type} {m : ℕ} (order : α ≃ Fin m) (length : α → ℕ) :
    (Σ b : α, Fin (length b)) ≃ Σ i : Fin m, Fin (length (order.symm i)) :=
  Equiv.sigmaCongr order (fun b => finCongr (congrArg length (order.symm_apply_apply b).symm))

private noncomputable def orderedRowOffsets {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (fits : FitsRows color) (order : RowOrders color)
    (row : Fin 2) :
    (Σ b : RowHeads color row, Fin (runLength s b.1.1)) ≃ Fin (rowLength n row) :=
  ((orderedSigma (order row) (fun b => runLength s b.1.1)).trans finSigmaFinEquiv).trans (finCongr
    (((order row).symm.sum_comp (fun b => runLength s b.1.1)).trans (fits row)))

noncomputable def orderedPrefix {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (order : RowOrders color) (row : Fin 2)
    (b : RowHeads color row) : ℕ :=
  ∑ i : Fin (order row b).val,
    runLength s ((order row).symm (Fin.castLE (order row b).isLt.le i)).1.1

private theorem orderedRowOffsets_apply {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (fits : FitsRows color) (order : RowOrders color)
    (row : Fin 2) (b : RowHeads color row) (k : Fin (runLength s b.1.1)) :
    (orderedRowOffsets fits order row ⟨b, k⟩ : ℕ) = orderedPrefix order row b + (k : ℕ) := by
  simp [orderedRowOffsets, orderedPrefix, orderedSigma, Equiv.sigmaCongr,
    Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft]

/-- Pack each row in its specified order, from left to right. -/
noncomputable def permutationOfRowOrders {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (fits : FitsRows color) (order : RowOrders color) :
    Equiv.Perm (Fin n) :=
  ((blocksByLength s).trans ((blocksInRows color).trans
    ((Equiv.sigmaCongrRight (orderedRowOffsets fits order)).trans
      ((positionRows n).symm.trans (positionCoordinateEquiv n).symm)))).symm

theorem permutationOfRowOrders_position {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (fits : FitsRows color) (order : RowOrders color)
    (b : BlockHeads s) (k : Fin (runLength s b.1)) :
    ((permutationOfRowOrders fits order).symm ((blocksByLength s).symm ⟨b, k⟩) : ℕ) =
      2 * (orderedPrefix order (color b) ⟨b, rfl⟩ + (k : ℕ)) + (color b : ℕ) := by
  simp only [permutationOfRowOrders, Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply]
  change 2 * (orderedRowOffsets fits order (color b) ⟨⟨b, rfl⟩, k⟩ : ℕ) +
    (color b : ℕ) = _
  exact congrArg (fun a : ℕ => 2 * a + (color b : ℕ))
    (orderedRowOffsets_apply fits order (color b) ⟨b, rfl⟩ k)

private theorem chosen_edge_coordinates {n : ℕ} {s : Finset (Fin (n - 2))}
    {e : Fin (n - 2)} (he : e ∈ s) :
    (blocksByLength s (upper e)).1 = (blocksByLength s (lower e)).1 ∧
      ((blocksByLength s (upper e)).2 : ℕ) = ((blocksByLength s (lower e)).2 : ℕ) + 1 := by
  have hsel : selectedAt s (e : ℕ) := Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hstep : blockStart s ((e : ℕ) + 2) = blockStart s (e : ℕ) := by
    rw [blockStart, dif_pos (by simpa using hsel)]
    simp
  constructor
  · apply Subtype.ext
    apply Fin.ext
    exact hstep
  · change ((e : ℕ) + 2 - blockStart s ((e : ℕ) + 2)) / 2 =
      (((e : ℕ) - blockStart s (e : ℕ)) / 2) + 1
    rw [hstep]
    obtain ⟨_, k, hk, _⟩ := blockStart_spec s (e : ℕ)
    omega

/-- The permutation constructed from legal row orders realizes every selected edge. -/
theorem permutationOfRowOrders_realizes {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (fits : FitsRows color) (order : RowOrders color) :
    permutationOfRowOrders fits order ∈ s.inf edgeEvent := by
  apply (mem_edge_intersection s (permutationOfRowOrders fits order)).mpr
  intro e he
  let lo := blocksByLength s (lower e)
  let hi := blocksByLength s (upper e)
  have hlo := permutationOfRowOrders_position fits order lo.1 lo.2
  have hhi := permutationOfRowOrders_position fits order hi.1 hi.2
  have hlow : (blocksByLength s).symm ⟨lo.1, lo.2⟩ = lower e := by
    exact (blocksByLength s).symm_apply_apply (lower e)
  have hhigh : (blocksByLength s).symm ⟨hi.1, hi.2⟩ = upper e := by
    exact (blocksByLength s).symm_apply_apply (upper e)
  rw [hlow] at hlo
  rw [hhigh] at hhi
  have hsame : hi.1 = lo.1 := (chosen_edge_coordinates he).1
  have hnext : (hi.2 : ℕ) = (lo.2 : ℕ) + 1 := (chosen_edge_coordinates he).2
  have hprefix : orderedPrefix order (color hi.1) ⟨hi.1, rfl⟩ =
      orderedPrefix order (color lo.1) ⟨lo.1, rfl⟩ :=
    congrArg (fun b => orderedPrefix order (color b) ⟨b, rfl⟩) hsame
  have hcolor : (color hi.1 : ℕ) = color lo.1 :=
    congrArg (fun b => (color b : ℕ)) hsame
  rw [hlo, hhi, hprefix, hcolor, hnext]
  omega

def actualColor {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) (b : BlockHeads s) : Fin 2 :=
  ⟨(p.symm b.1 : ℕ) % 2, by omega⟩

/-- The constructed permutation assigns each block to its specified row. -/
theorem actualColor_permutationOfRowOrders {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (fits : FitsRows color) (order : RowOrders color) :
    actualColor (permutationOfRowOrders fits order) = color := by
  funext b
  let z : Fin (runLength s b.1) := ⟨0, runLength_pos s b.1⟩
  have h := permutationOfRowOrders_position fits order b z
  have hbase : (blocksByLength s).symm ⟨b, z⟩ = b.1 := by
    apply Fin.ext
    change (b.1 : ℕ) + 2 * (z : ℕ) = b.1
    simp [z]
  rw [hbase] at h
  apply Fin.ext
  change ((permutationOfRowOrders fits order).symm b.1 : ℕ) % 2 = color b
  rw [h]
  have hlt := (color b).isLt
  omega

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanCompositions.lean =====
section
/-! Selection of value-chain edges is equivalent to one composition per chain. -/

namespace KauersKoutschan

/-- The internal edges are the positions before the last value on each chain. -/
def edgeCoordinates (n : ℕ) :
    Fin (n - 2) ≃ Σ row : Fin 2, Fin (rowLength n row - 1) :=
  ((positionCoordinateEquiv (n - 2)).trans (positionRows (n - 2))).trans
    (Equiv.sigmaCongrRight fun row => finCongr (by
      have h := row.isLt
      dsimp [rowLength]
      omega))

theorem edgeCoordinates_row_offset (n : ℕ) (e : Fin (n - 2)) :
    ((edgeCoordinates n e).1 : ℕ) = (e : ℕ) % 2 ∧
      ((edgeCoordinates n e).2 : ℕ) = (e : ℕ) / 2 :=
  ⟨rfl, rfl⟩

private noncomputable def fiberFinsets (n : ℕ) :
    Finset (Σ row : Fin 2, Fin (rowLength n row - 1)) ≃
      ((row : Fin 2) → Finset (Fin (rowLength n row - 1))) := by
  classical
  exact {
    toFun := fun s row => Finset.univ.filter (fun i => ⟨row, i⟩ ∈ s)
    invFun := fun fibers => Finset.univ.sigma fibers
    left_inv := by
      intro s
      ext q
      rcases q with ⟨row, i⟩
      simp
    right_inv := by
      intro fibers
      funext row
      ext i
      simp
  }

noncomputable def selectedByRow (n : ℕ) :
    Finset (Fin (n - 2)) ≃ ((row : Fin 2) → Finset (Fin (rowLength n row - 1))) :=
  (edgeCoordinates n).finsetCongr.trans (fiberFinsets n)

theorem mem_selectedByRow_iff (n : ℕ) (s : Finset (Fin (n - 2)))
    (row : Fin 2) (i : Fin (rowLength n row - 1)) :
    i ∈ selectedByRow n s row ↔ (edgeCoordinates n).symm ⟨row, i⟩ ∈ s := by
  classical
  change i ∈ Finset.univ.filter (fun j =>
    (⟨row, j⟩ : Σ row : Fin 2, Fin (rowLength n row - 1)) ∈ s.map (edgeCoordinates n).toEmbedding) ↔ _
  rw [Finset.mem_filter, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [← h, Equiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, (edgeCoordinates n).apply_symm_apply _⟩

private def complementFinset {α : Type} [Fintype α] [DecidableEq α] : Finset α ≃ Finset α where
  toFun := compl
  invFun := compl
  left_inv := compl_compl
  right_inv := compl_compl

/-- Cut each value chain at exactly the edges excluded from the selection. -/
noncomputable def selectedEdgeCompositions (n : ℕ) :
    Finset (Fin (n - 2)) ≃ ((row : Fin 2) → Composition (rowLength n row)) :=
  (selectedByRow n).trans (Equiv.piCongrRight fun row =>
    complementFinset.trans ((compositionAsSetEquiv (rowLength n row)).symm.trans
      (compositionEquiv (rowLength n row)).symm))

/-- An interior boundary is exactly a missing edge of the original selection. -/
theorem composition_boundary_iff {n : ℕ} (s : Finset (Fin (n - 2)))
    (row : Fin 2) (i : Fin (rowLength n row - 1)) :
    (⟨1 + (i : ℕ), by have := i.isLt; omega⟩ : Fin (rowLength n row + 1)) ∈
      (selectedEdgeCompositions n s row).toCompositionAsSet.boundaries ↔
        (edgeCoordinates n).symm ⟨row, i⟩ ∉ s := by
  classical
  let m := rowLength n row
  let cuts := (selectedByRow n s row)ᶜ
  have h : (selectedEdgeCompositions n s row).toCompositionAsSet =
      (compositionAsSetEquiv m).symm cuts := by
    change compositionEquiv m ((compositionEquiv m).symm ((compositionAsSetEquiv m).symm cuts)) = _
    exact (compositionEquiv m).apply_symm_apply _
  rw [h]
  have hb : i ∈ compositionAsSetEquiv m ((compositionAsSetEquiv m).symm cuts) ↔ i ∈ cuts := by
    rw [(compositionAsSetEquiv m).apply_symm_apply]
  have hmem (c : CompositionAsSet m) :
      i ∈ compositionAsSetEquiv m c ↔
        (⟨1 + (i : ℕ), by have := i.isLt; omega⟩ : Fin (m + 1)) ∈ c.boundaries := by
    simp [compositionAsSetEquiv]
  exact ((hmem _).symm.trans hb).trans
    (Finset.mem_compl.trans (not_congr (mem_selectedByRow_iff n s row i)))

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanCompositionBlocks.lean =====
section
/-! Composition boundaries identify the maximal blocks of a selection. -/

namespace KauersKoutschan

abbrev valueCoordinates (n : ℕ) : Fin n ≃ Σ row : Fin 2, Fin (rowLength n row) :=
  (positionCoordinateEquiv n).trans (positionRows n)

theorem valueCoordinates_symm_val (n : ℕ) (row : Fin 2) (j : Fin (rowLength n row)) :
    ((valueCoordinates n).symm ⟨row, j⟩ : ℕ) = 2 * (j : ℕ) + (row : ℕ) :=
  rfl

theorem edgeCoordinates_symm_val (n : ℕ) (row : Fin 2) (i : Fin (rowLength n row - 1)) :
    ((edgeCoordinates n).symm ⟨row, i⟩ : ℕ) = 2 * (i : ℕ) + (row : ℕ) := by
  let e := (edgeCoordinates n).symm ⟨row, i⟩
  have he := edgeCoordinates_row_offset n e
  have heq : edgeCoordinates n e = ⟨row, i⟩ := (edgeCoordinates n).apply_symm_apply _
  rw [heq] at he
  change (row : ℕ) = (e : ℕ) % 2 ∧ (i : ℕ) = (e : ℕ) / 2 at he
  change (e : ℕ) = _
  omega

private theorem selectedAt_edge_iff {n : ℕ} (s : Finset (Fin (n - 2))) (e : Fin (n - 2)) :
    selectedAt s (e : ℕ) ↔ e ∈ s := by
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp h
    rwa [show d = e from Fin.ext he] at hd
  · exact fun h => Finset.mem_image.mpr ⟨e, h, rfl⟩

noncomputable abbrev sourceComposition {n : ℕ} (s : Finset (Fin (n - 2))) (row : Fin 2) :
    CompositionAsSet (rowLength n row) :=
  (selectedEdgeCompositions n s row).toCompositionAsSet

/-- A value-chain position begins a selected run exactly when it is a
boundary of the corresponding composition. -/
theorem source_boundary_iff_block_head {n : ℕ} (s : Finset (Fin (n - 2)))
    (row : Fin 2) (j : Fin (rowLength n row)) :
    (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (rowLength n row + 1)) ∈
      (sourceComposition s row).boundaries ↔
        let b := ((valueCoordinates n).symm ⟨row, j⟩ : ℕ)
        ¬ (2 ≤ b ∧ selectedAt s (b - 2)) := by
  have he := row.isLt
  simp only [valueCoordinates_symm_val]
  by_cases hj : (j : ℕ) = 0
  · have hz : (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (rowLength n row + 1)) = 0 :=
      Fin.ext hj
    rw [hz]
    refine iff_of_true (sourceComposition s row).zero_mem ?_
    intro h
    have := h.1
    omega
  · let i : Fin (rowLength n row - 1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    let e := (edgeCoordinates n).symm ⟨row, i⟩
    have heq : (e : ℕ) = 2 * (j : ℕ) + (row : ℕ) - 2 := by
      rw [edgeCoordinates_symm_val n row i]
      dsimp [i]
      omega
    have hboundary : (⟨(j : ℕ), by have := j.isLt; omega⟩ : Fin (rowLength n row + 1)) =
        ⟨1 + (i : ℕ), by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hboundary, composition_boundary_iff]
    change e ∉ s ↔ _
    rw [← heq, selectedAt_edge_iff, and_iff_right (by omega : 2 ≤ 2 * (j : ℕ) + (row : ℕ))]

def boundaryAt {m : ℕ} (c : CompositionAsSet m) (x : ℕ) : Prop :=
  ∃ a : Fin (m + 1), (a : ℕ) = x ∧ a ∈ c.boundaries

private theorem boundaryAt_iff_missing {n : ℕ} (s : Finset (Fin (n - 2)))
    (row : Fin 2) (i : Fin (rowLength n row - 1)) :
    boundaryAt (sourceComposition s row) ((i : ℕ) + 1) ↔
      ¬selectedAt s (2 * (i : ℕ) + (row : ℕ)) := by
  let a : Fin (rowLength n row + 1) := ⟨1 + (i : ℕ), by have := i.isLt; omega⟩
  have h : boundaryAt (sourceComposition s row) ((i : ℕ) + 1) ↔ a ∈ (sourceComposition s row).boundaries := by
    constructor
    · rintro ⟨x, hx, hm⟩
      have he : x = a := Fin.ext (by dsimp [a]; omega)
      rwa [← he]
    · intro h
      exact ⟨a, by dsimp [a]; omega, h⟩
  rw [h]
  change a ∈ (sourceComposition s row).boundaries ↔ _
  rw [show a ∈ (sourceComposition s row).boundaries ↔
    (edgeCoordinates n).symm ⟨row, i⟩ ∉ s from composition_boundary_iff s row i]
  rw [← edgeCoordinates_symm_val n row i, selectedAt_edge_iff]

theorem admissibleOffset_iff_no_interior_cut {n : ℕ} (s : Finset (Fin (n - 2)))
    (row : Fin 2) (j : Fin (rowLength n row)) (k : ℕ) :
    admissibleOffset s ((valueCoordinates n).symm ⟨row, j⟩) k ↔
      (j : ℕ) + k < rowLength n row ∧
        ∀ z < k, ¬boundaryAt (sourceComposition s row) ((j : ℕ) + z + 1) := by
  have hr := row.isLt
  rw [admissibleOffset, valueCoordinates_symm_val]
  have hn : 2 * (j : ℕ) + (row : ℕ) + 2 * k < n ↔ (j : ℕ) + k < rowLength n row := by
    dsimp [rowLength]
    omega
  rw [hn]
  apply and_congr_right
  intro hk
  classical
  refine forall_congr' (fun z => imp_congr_right (fun hz => ?_))
  let i : Fin (rowLength n row - 1) := ⟨(j : ℕ) + z, by omega⟩
  have h := boundaryAt_iff_missing s row i
  have hi : 2 * (j : ℕ) + (row : ℕ) + 2 * z = 2 * (i : ℕ) + (row : ℕ) := by dsimp [i]; omega
  rw [hi]
  exact not_not.symm.trans (not_congr h).symm

private theorem no_boundary_between {m : ℕ} (c : CompositionAsSet m) (i : Fin c.length)
    (x : ℕ) (hl : (c.boundary ⟨(i : ℕ), c.lt_length' i⟩ : ℕ) < x)
    (hr : x < (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ)) :
    ¬boundaryAt c x := by
  rintro ⟨a, ha, hm⟩
  obtain ⟨k, hk⟩ := (c.boundaries.orderIsoOfFin rfl).surjective ⟨a, hm⟩
  have hka : c.boundary k = a := congrArg Subtype.val hk
  have hl' : (c.boundary ⟨(i : ℕ), c.lt_length' i⟩ : ℕ) < c.boundary k := by rwa [hka, ha]
  have hr' : (c.boundary k : ℕ) < c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ := by rwa [hka, ha]
  have lk := c.boundary.strictMono.lt_iff_lt.mp hl'
  have rk := c.boundary.strictMono.lt_iff_lt.mp hr'
  change (i : ℕ) < (k : ℕ) at lk
  change (k : ℕ) < (i : ℕ) + 1 at rk
  omega

abbrev compositionStart {m : ℕ} (c : CompositionAsSet m) (i : Fin c.length) : Fin m :=
  ⟨c.boundary ⟨(i : ℕ), c.lt_length' i⟩, by
    have h := c.boundary.strictMono (show (⟨(i : ℕ), c.lt_length' i⟩ : Fin c.boundaries.card) <
        ⟨(i : ℕ) + 1, c.lt_length i⟩ by exact Nat.lt_succ_self _)
    exact lt_of_lt_of_le h (Nat.le_of_lt_succ (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩).isLt)⟩

/-- The literal selected run beginning at a composition boundary has exactly
its block size. -/
theorem runLength_eq_composition_block {n : ℕ} (s : Finset (Fin (n - 2)))
    (row : Fin 2) (i : Fin (sourceComposition s row).length) :
    runLength s ((valueCoordinates n).symm ⟨row, compositionStart (sourceComposition s row) i⟩) =
      (sourceComposition s row).blocksFun i := by
  let c := sourceComposition s row
  let a := compositionStart c i
  let b := c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩
  let w := (valueCoordinates n).symm ⟨row, a⟩
  have hab : (a : ℕ) < b := by
    exact c.boundary.strictMono (show (⟨(i : ℕ), c.lt_length' i⟩ : Fin c.boundaries.card) <
        ⟨(i : ℕ) + 1, c.lt_length i⟩ by exact Nat.lt_succ_self _)
  have hb := b.isLt
  have hδ : c.blocksFun i = (b : ℕ) - (a : ℕ) := rfl
  have hbefore : admissibleOffset s (w : ℕ) (c.blocksFun i - 1) := by
    apply (admissibleOffset_iff_no_interior_cut s row a _).mpr
    rw [hδ]
    refine ⟨by omega, ?_⟩
    intro z hz
    exact no_boundary_between c i _ (by change (a : ℕ) < _; omega)
      (by change _ < (b : ℕ); omega)
  have he : c.blocksFun i - 1 < runLength s (w : ℕ) :=
    (admissibleOffset_iff_lt_runLength s _ _).mp hbefore
  have hafter : ¬admissibleOffset s (w : ℕ) (c.blocksFun i) := by
    intro h
    obtain ⟨hl, hn⟩ := (admissibleOffset_iff_no_interior_cut s row a _).mp h
    have hx : (a : ℕ) + (c.blocksFun i - 1) + 1 = (b : ℕ) := by rw [hδ]; omega
    apply hn (c.blocksFun i - 1) (by rw [hδ]; omega)
    rw [hx]
    exact ⟨b, rfl, (c.boundaries.orderIsoOfFin rfl ⟨(i : ℕ) + 1, c.lt_length i⟩).2⟩
  have hn : ¬ c.blocksFun i < runLength s (w : ℕ) :=
    fun h => hafter ((admissibleOffset_iff_lt_runLength s _ _).mpr h)
  change runLength s (w : ℕ) = c.blocksFun i
  omega

private noncomputable def compositionHead {n : ℕ} (s : Finset (Fin (n - 2)))
    (q : Σ row : Fin 2, Fin (sourceComposition s row).length) : BlockHeads s :=
  let c := sourceComposition s q.1
  let j := compositionStart c q.2
  ⟨(valueCoordinates n).symm ⟨q.1, j⟩, (source_boundary_iff_block_head s q.1 j).mp
    ((c.boundaries.orderIsoOfFin rfl) ⟨q.2, c.lt_length' q.2⟩).2⟩

/-- The parts of the two cut compositions are exactly the literal maximal
value blocks, in their source chain order. -/
noncomputable def compositionHeadEquiv {n : ℕ} (s : Finset (Fin (n - 2))) :
    (Σ row : Fin 2, Fin (sourceComposition s row).length) ≃ BlockHeads s :=
  Equiv.ofBijective (compositionHead s) ⟨by
    rintro ⟨r, i⟩ ⟨t, j⟩ h
    have hh := (valueCoordinates n).symm.injective (congrArg Subtype.val h)
    have hr : r = t := congrArg Sigma.fst hh
    subst t
    let c := sourceComposition s r
    have he : (c.boundary ⟨(i : ℕ), c.lt_length' i⟩ : ℕ) =
        (c.boundary ⟨(j : ℕ), c.lt_length' j⟩ : ℕ) :=
      congrArg (fun v : Σ row : Fin 2, Fin (rowLength n row) => (v.2 : ℕ)) hh
    have hidx : (⟨(i : ℕ), c.lt_length' i⟩ : Fin c.boundaries.card) =
        ⟨(j : ℕ), c.lt_length' j⟩ := c.boundary.injective (Fin.ext he)
    have hv : (i : ℕ) = (j : ℕ) := congrArg (fun u : Fin c.boundaries.card => (u : ℕ)) hidx
    have hij : i = j := Fin.ext hv
    rw [hij], by
    intro b
    let x := valueCoordinates n b.1
    have hv : (valueCoordinates n).symm x = b.1 := (valueCoordinates n).symm_apply_apply b.1
    obtain ⟨r, j⟩ := x
    let c := sourceComposition s r
    let a : Fin (rowLength n r + 1) := ⟨j, by have := j.isLt; omega⟩
    have hm : a ∈ c.boundaries :=
      (source_boundary_iff_block_head s r j).mpr (by rw [hv]; exact b.2)
    obtain ⟨k, hk⟩ := (c.boundaries.orderIsoOfFin rfl).surjective ⟨a, hm⟩
    have ha : c.boundary k = a := congrArg Subtype.val hk
    have hlast : (k : ℕ) < c.length := by
      have hcard := c.card_boundaries_eq_succ_length
      have hki := k.isLt
      by_contra h
      have hkeq : k = ⟨c.length, c.length_lt_card_boundaries⟩ := Fin.ext (show (k : ℕ) = c.length by omega)
      rw [hkeq, c.boundary_length] at ha
      have hbad : rowLength n r = (j : ℕ) := congrArg Fin.val ha
      have hj := j.isLt
      omega
    refine ⟨⟨r, ⟨k, hlast⟩⟩, Subtype.ext ?_⟩
    change (valueCoordinates n).symm ⟨r, compositionStart c ⟨k, hlast⟩⟩ = b.1
    have haVal : (c.boundary k : ℕ) = (j : ℕ) :=
      congrArg (fun u : Fin (rowLength n r + 1) => (u : ℕ)) ha
    have hj : compositionStart c ⟨k, hlast⟩ = j := Fin.ext haVal
    rw [hj, hv]⟩

theorem compositionHeadEquiv_length {n : ℕ} (s : Finset (Fin (n - 2)))
    (q : Σ row : Fin 2, Fin (sourceComposition s row).length) :
    runLength s ((compositionHeadEquiv s q).1 : ℕ) = (sourceComposition s q.1).blocksFun q.2 :=
  runLength_eq_composition_block s q.1 q.2

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanBlockOrder.lean =====
section
/-! A block's position is the sum of the lengths of earlier blocks in its chain. -/

open scoped BigOperators

namespace KauersKoutschan

def headChain {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) (b : BlockHeads s) : ℕ :=
  (p.symm b.1 : ℕ) % 2

def headPosition {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) (b : BlockHeads s) : ℕ :=
  (p.symm b.1 : ℕ) / 2

private def offsetCoordinate {n : ℕ} (s : Finset (Fin (n - 2)))
    (b : BlockHeads s) (k : Fin (runLength s b.1)) : BlockOffsets s :=
  let h := (admissibleOffset_iff_lt_runLength s b.1 k).mpr k.isLt
  ⟨(b.1, k), h.1, b.2, h.2⟩

private theorem placed_offsetCoordinate {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent)
    (b : BlockHeads s) (k : Fin (runLength s b.1)) :
    (placedBlockEquiv s p (offsetCoordinate s b k)).1 =
      (headChain p b, headPosition p b + (k : ℕ)) :=
  placedBlockEquiv_apply hp _

/-- Ordered blocks in the same chain have disjoint consecutive position intervals. -/
theorem ordered_blocks_do_not_overlap {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (b c : BlockHeads s)
    (hchain : headChain p b = headChain p c) (hpos : headPosition p b < headPosition p c) :
    headPosition p b + runLength s b.1 ≤ headPosition p c := by
  by_contra h
  let k : Fin (runLength s b.1) := ⟨headPosition p c - headPosition p b, by omega⟩
  let z : Fin (runLength s c.1) := ⟨0, runLength_pos s c.1⟩
  have hsame : placedBlockEquiv s p (offsetCoordinate s b k) =
      placedBlockEquiv s p (offsetCoordinate s c z) := by
    apply Subtype.ext
    rw [placed_offsetCoordinate hp b k, placed_offsetCoordinate hp c z, hchain]
    exact Prod.ext rfl (by dsimp [k, z]; omega)
  have hheads : (b.1 : ℕ) = c.1 :=
    congrArg (fun v : BlockOffsets s => v.1.1) ((placedBlockEquiv s p).injective hsame)
  have hbc : b = c := Subtype.ext (Fin.ext hheads)
  exact (lt_irrefl _) (hbc ▸ hpos)

private theorem headPosition_bound {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (b : BlockHeads s) :
    headPosition p b < (n + 1 - headChain p b) / 2 := by
  let z : Fin (runLength s b.1) := ⟨0, runLength_pos s b.1⟩
  have h := (placedBlockEquiv s p (offsetCoordinate s b z)).2
  rw [placed_offsetCoordinate hp b z] at h
  exact h.2

/-- Every position before a block is occupied by an earlier block in that chain. -/
theorem earlier_position_covered {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent)
    (b : BlockHeads s) (x : ℕ) (hx : x < headPosition p b) :
    ∃ (c : BlockHeads s) (k : Fin (runLength s c.1)),
      headChain p c = headChain p b ∧ headPosition p c < headPosition p b ∧
      headPosition p c + (k : ℕ) = x := by
  let row : PositionCoordinates n := ⟨(headChain p b, x), by
    constructor
    · unfold headChain; omega
    · exact lt_trans hx (headPosition_bound hp b)⟩
  let off := (placedBlockEquiv s p).symm row
  have hback : placedBlockEquiv s p off = row := (placedBlockEquiv s p).apply_symm_apply row
  obtain ⟨⟨c, j⟩, hb, hfirst, hj⟩ := off
  let cHead : BlockHeads s := ⟨⟨c, by omega⟩, hfirst⟩
  let k : Fin (runLength s cHead.1) :=
    ⟨j, (admissibleOffset_iff_lt_runLength s c j).mp ⟨hb, hj⟩⟩
  change placedBlockEquiv s p (offsetCoordinate s cHead k) = row at hback
  have hc := congrArg Subtype.val hback
  rw [placed_offsetCoordinate hp cHead k] at hc
  have heq := congrArg Prod.snd hc
  change headPosition p cHead + (k : ℕ) = x at heq
  exact ⟨cHead, k, congrArg Prod.fst hc, by omega, heq⟩

/-- Earlier values are exactly the disjoint blocks preceding the chosen head. -/
noncomputable def prefixBlockEquiv {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (b : BlockHeads s) :
    (Σ c : {c : BlockHeads s // headChain p c = headChain p b ∧ headPosition p c < headPosition p b},
      Fin (runLength s c.1.1)) ≃ Fin (headPosition p b) := by
  classical
  refine Equiv.ofBijective (fun q => ⟨headPosition p q.1.1 + (q.2 : ℕ), ?_⟩) ⟨?_, ?_⟩
  · have h := ordered_blocks_do_not_overlap hp q.1.1 b q.1.2.1 q.1.2.2
    have hk := q.2.isLt
    omega
  · rintro ⟨c, j⟩ ⟨d, k⟩ h
    have heq : headPosition p c.1 + (j : ℕ) = headPosition p d.1 + (k : ℕ) := congrArg Fin.val h
    have hpos : placedBlockEquiv s p (offsetCoordinate s c.1 j) =
        placedBlockEquiv s p (offsetCoordinate s d.1 k) := by
      apply Subtype.ext
      rw [placed_offsetCoordinate hp c.1 j, placed_offsetCoordinate hp d.1 k, c.2.1, d.2.1, heq]
    have hcoords := congrArg Subtype.val ((placedBlockEquiv s p).injective hpos)
    have hhead : c = d := Subtype.ext (Subtype.ext (Fin.ext (congrArg Prod.fst hcoords)))
    subst d
    have hjk : j = k := Fin.ext (congrArg Prod.snd hcoords)
    rw [hjk]
  · intro x
    obtain ⟨c, k, hchain, hpos, heq⟩ := earlier_position_covered hp b x x.isLt
    exact ⟨⟨⟨c, hchain, hpos⟩, k⟩, Fin.ext heq⟩

/-- Block heads are located at the cumulative lengths of their predecessors. -/
theorem headPosition_eq_prefix_lengths {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (b : BlockHeads s) :
    (∑ c : {c : BlockHeads s // headChain p c = headChain p b ∧ headPosition p c < headPosition p b},
      runLength s c.1.1) = headPosition p b := by
  classical
  have h := Fintype.card_congr (prefixBlockEquiv hp b)
  simpa [Fintype.card_sigma] using h

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanActualRows.lean =====
section
/-! Recover the row assignment and the order of blocks from a realizing permutation. -/

open scoped BigOperators

namespace KauersKoutschan

private noncomputable def placedRows {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) :
    (Σ b : BlockHeads s, Fin (runLength s b.1)) ≃ Σ row : Fin 2, Fin (rowLength n row) :=
  ((blocksByLength s).symm.trans p.symm).trans ((positionCoordinateEquiv n).trans (positionRows n))

private theorem placedRows_row {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent)
    (q : Σ b : BlockHeads s, Fin (runLength s b.1)) :
    (placedRows p q).1 = actualColor p q.1 := by
  obtain ⟨b, k⟩ := q
  have h := (admissibleOffset_iff_lt_runLength s b.1 k).mpr k.isLt
  apply Fin.ext
  change ((p.symm ⟨(b.1 : ℕ) + 2 * (k : ℕ), h.1⟩ : ℕ) % 2) =
    ((p.symm b.1 : ℕ) % 2)
  have hoff := inverse_preserves_block_offsets hp b.1 k h.1 h.2
  have hb : (⟨(b.1 : ℕ), b.1.isLt⟩ : Fin n) = b.1 := Fin.ext rfl
  rw [hb] at hoff
  rw [hoff]
  omega

private def sourceRowFiber {n : ℕ} {s : Finset (Fin (n - 2))}
    (color : BlockHeads s → Fin 2) (row : Fin 2) :
    (Σ b : RowHeads color row, Fin (runLength s b.1.1)) ≃
      {q : Σ b : BlockHeads s, Fin (runLength s b.1) // color q.1 = row} where
  toFun q := ⟨⟨q.1.1, q.2⟩, q.1.2⟩
  invFun q := ⟨⟨q.1.1, q.2⟩, q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def targetRowFiber (n : ℕ) (row : Fin 2) :
    {q : Σ i : Fin 2, Fin (rowLength n i) // q.1 = row} ≃ Fin (rowLength n row) where
  toFun q := Fin.cast (congrArg (rowLength n) q.2) q.1.2
  invFun x := ⟨⟨row, x⟩, rfl⟩
  left_inv q := by
    rcases q with ⟨⟨i, x⟩, hi⟩
    change i = row at hi
    subst i
    rfl
  right_inv _ := rfl

/-- An actual permutation's blocks occupy their rows exactly. -/
theorem actualColor_fits {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) :
    FitsRows (s := s) (actualColor (s := s) p) := by
  classical
  intro row
  let e := (sourceRowFiber (s := s) (actualColor p) row).trans
    (((placedRows p).subtypeEquiv (fun q => by rw [placedRows_row hp q])).trans
      (targetRowFiber n row))
  simpa [Fintype.card_sigma] using Fintype.card_congr e

private theorem within_row_headPosition_injective {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) (row : Fin 2) :
    Function.Injective (fun b : RowHeads (actualColor (s := s) p) row => headPosition p b.1) := by
  intro b c h
  have hb : (p.symm b.1.1 : ℕ) % 2 = row := congrArg Fin.val b.2
  have hc : (p.symm c.1.1 : ℕ) % 2 = row := congrArg Fin.val c.2
  change (p.symm b.1.1 : ℕ) / 2 = (p.symm c.1.1 : ℕ) / 2 at h
  exact Subtype.ext (Subtype.ext (p.symm.injective (Fin.ext (by omega))))

/-- Rank the blocks in each row by the actual position of their heads. -/
noncomputable def actualOrders {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) : RowOrders (actualColor (s := s) p) := by
  intro row
  letI : LinearOrder (RowHeads (actualColor (s := s) p) row) :=
    LinearOrder.lift' (fun b => headPosition p b.1) (within_row_headPosition_injective p row)
  exact (Fintype.orderIsoFinOfCardEq _ rfl).symm.toEquiv

theorem actualOrders_lt_iff {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) (row : Fin 2) (a b : RowHeads (actualColor (s := s) p) row) :
    actualOrders p row a < actualOrders p row b ↔ headPosition p a.1 < headPosition p b.1 := by
  let _ : LinearOrder (RowHeads (actualColor (s := s) p) row) :=
    LinearOrder.lift' (fun b => headPosition p b.1) (within_row_headPosition_injective p row)
  exact (Fintype.orderIsoFinOfCardEq (RowHeads (actualColor p) row) rfl).symm.lt_iff_lt

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanRowEnumeration.lean =====
section
/-! Row order recovers the realizing permutation and yields the factorial count. -/

open scoped BigOperators

namespace KauersKoutschan

private def predecessorEquiv {α : Type} {m : ℕ} (order : α ≃ Fin m) (b : α) :
    Fin (order b).val ≃ {c : α // order c < order b} where
  toFun i := ⟨order.symm (Fin.castLE (order b).isLt.le i), by
    rw [order.apply_symm_apply]
    exact i.isLt⟩
  invFun c := ⟨(order c.1).val, c.2⟩
  left_inv i := by
    apply Fin.ext
    change (order (order.symm (Fin.castLE (order b).isLt.le i))).val = i.val
    rw [order.apply_symm_apply]
    rfl
  right_inv c := by
    apply Subtype.ext
    exact order.symm_apply_apply c.1

private theorem orderedPrefix_eq_sum {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (order : RowOrders color) (row : Fin 2)
    (b : RowHeads color row) :
    orderedPrefix order row b =
      ∑ c : {c : RowHeads color row // order row c < order row b}, runLength s c.1.1.1 := by
  classical
  apply Fintype.sum_equiv (predecessorEquiv (order row) b)
  intro i
  rfl

private def earlierEquiv {n : ℕ} {s : Finset (Fin (n - 2))}
    (p : Equiv.Perm (Fin n)) (b : BlockHeads s) :
    {c : RowHeads (actualColor p) (actualColor p b) //
      actualOrders p (actualColor p b) c < actualOrders p (actualColor p b) ⟨b, rfl⟩} ≃
    {c : BlockHeads s // headChain p c = headChain p b ∧ headPosition p c < headPosition p b} where
  toFun c := ⟨c.1.1, congrArg Fin.val c.1.2,
    (actualOrders_lt_iff p (actualColor p b) _ _).mp c.2⟩
  invFun c := ⟨⟨c.1, Fin.ext c.2.1⟩,
    (actualOrders_lt_iff p (actualColor p b) _ _).mpr c.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem actualOrder_prefix {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) (b : BlockHeads s) :
    orderedPrefix (actualOrders p) (actualColor p b) ⟨b, rfl⟩ = headPosition p b := by
  classical
  rw [orderedPrefix_eq_sum, ← headPosition_eq_prefix_lengths hp b]
  exact Fintype.sum_equiv (earlierEquiv p b) _ _ (fun _ => rfl)

/-- Actual row order reconstructs the original realizing permutation. -/
theorem permutationOfActualOrders_eq {n : ℕ} {s : Finset (Fin (n - 2))}
    {p : Equiv.Perm (Fin n)} (hp : p ∈ s.inf edgeEvent) :
    permutationOfRowOrders (actualColor_fits hp) (actualOrders p) = p := by
  apply realizing_eq_of_heads (permutationOfRowOrders_realizes _ _) hp
  intro b
  let z : Fin (runLength s b.1) := ⟨0, runLength_pos s b.1⟩
  have h := permutationOfRowOrders_position (actualColor_fits hp) (actualOrders p) b z
  have hbase : (blocksByLength s).symm ⟨b, z⟩ = b.1 := by
    apply Fin.ext
    change (b.1 : ℕ) + 2 * (z : ℕ) = b.1
    simp [z]
  rw [hbase, actualOrder_prefix hp b] at h
  apply Fin.ext
  rw [h]
  simp [z, headPosition, actualColor]
  omega

private theorem orderedPrefix_lt_of_index_lt {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (order : RowOrders color) (row : Fin 2)
    {a b : RowHeads color row} (h : order row a < order row b) :
    orderedPrefix order row a < orderedPrefix order row b := by
  classical
  let weight (j : ℕ) :=
    if hj : j < Fintype.card (RowHeads color row) then
      runLength s ((order row).symm ⟨j, hj⟩).1.1 else 0
  have hprefix (c : RowHeads color row) :
      orderedPrefix order row c = ∑ j ∈ Finset.range (order row c).val, weight j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [weight, dif_pos (lt_trans j.isLt (order row c).isLt)]
    rfl
  rw [hprefix a, hprefix b]
  have hpos : 0 < weight (order row a).val := by
    simp only [weight, dif_pos (order row a).isLt]
    exact runLength_pos s _
  calc
    _ < (∑ j ∈ Finset.range (order row a).val, weight j) + weight (order row a).val := by omega
    _ = ∑ j ∈ Finset.range ((order row a).val + 1), weight j := (Finset.sum_range_succ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by exact h))
      (fun _ _ _ => Nat.zero_le _)

private theorem orderedPrefix_lt_iff {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (order : RowOrders color) (row : Fin 2)
    (a b : RowHeads color row) :
    orderedPrefix order row a < orderedPrefix order row b ↔ order row a < order row b := by
  constructor
  · intro h
    rcases lt_trichotomy (order row a) (order row b) with hl | he | hr
    · exact hl
    · have hab := (order row).injective he
      exact (lt_irrefl _) (hab ▸ h) |>.elim
    · exact (not_lt_of_ge (orderedPrefix_lt_of_index_lt order row hr).le h).elim
  · exact orderedPrefix_lt_of_index_lt order row

private theorem rowOrders_eq_of_prefixes {n : ℕ} {s : Finset (Fin (n - 2))}
    {color : BlockHeads s → Fin 2} (o₁ o₂ : RowOrders color)
    (h : ∀ row b, orderedPrefix o₁ row b = orderedPrefix o₂ row b) : o₁ = o₂ := by
  classical
  funext row
  apply Equiv.ext
  intro b
  apply Fin.ext
  let mid : {c : RowHeads color row // o₁ row c < o₁ row b} ≃
      {c : RowHeads color row // o₂ row c < o₂ row b} :=
    (Equiv.refl (RowHeads color row)).subtypeEquiv (fun c => by
    change (o₁ row c < o₁ row b) ↔ o₂ row c < o₂ row b
    rw [← orderedPrefix_lt_iff, ← orderedPrefix_lt_iff, h row c, h row b])
  have hcard := Fintype.card_congr
    ((predecessorEquiv (o₁ row) b).trans (mid.trans (predecessorEquiv (o₂ row) b).symm))
  simpa using hcard

/-- A valid row assignment and one order for each row. -/
abbrev RowPlans {n : ℕ} (s : Finset (Fin (n - 2))) :=
  Σ color : {color : BlockHeads s → Fin 2 // FitsRows color}, RowOrders color.1

private noncomputable def rowPlanPermutation {n : ℕ} (s : Finset (Fin (n - 2)))
    (plan : RowPlans s) : ↥(s.inf edgeEvent) :=
  ⟨permutationOfRowOrders plan.1.2 plan.2, permutationOfRowOrders_realizes _ _⟩

private theorem rowPlanPermutation_injective {n : ℕ} (s : Finset (Fin (n - 2))) :
    Function.Injective (rowPlanPermutation s) := by
  rintro ⟨⟨c, hc⟩, o⟩ ⟨⟨d, hd⟩, v⟩ hp
  have hperm : permutationOfRowOrders hc o = permutationOfRowOrders hd v :=
    congrArg Subtype.val hp
  have hcolor : c = d := by
    rw [← actualColor_permutationOfRowOrders hc o, ← actualColor_permutationOfRowOrders hd v]
    exact congrArg (actualColor (s := s)) hperm
  subst d
  have hopen : o = v := by
    apply rowOrders_eq_of_prefixes
    intro row b
    obtain ⟨b, hrow⟩ := b
    subst row
    let z : Fin (runLength s b.1) := ⟨0, runLength_pos s b.1⟩
    have h₁ := permutationOfRowOrders_position hc o b z
    have h₂ := permutationOfRowOrders_position hd v b z
    rw [hperm, h₂] at h₁
    change orderedPrefix o (c b) ⟨b, rfl⟩ = orderedPrefix v (c b) ⟨b, rfl⟩
    omega
  subst v
  rfl

/-- Realizing permutations are equivalent to legal assignments and row orders. -/
noncomputable def rowPlanEquiv {n : ℕ} (s : Finset (Fin (n - 2))) :
    RowPlans s ≃ ↥(s.inf edgeEvent) :=
  Equiv.ofBijective (rowPlanPermutation s) ⟨rowPlanPermutation_injective s, by
    intro p
    refine ⟨⟨⟨actualColor p.1, actualColor_fits p.2⟩, actualOrders p.1⟩, ?_⟩
    exact Subtype.ext (permutationOfActualOrders_eq p.2)⟩

private theorem card_rowOrders {n : ℕ} {s : Finset (Fin (n - 2))}
    (color : BlockHeads s → Fin 2) [DecidableEq (BlockHeads s)] :
    Fintype.card (RowOrders color) =
      ∏ row : Fin 2, (Fintype.card (RowHeads color row)).factorial := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro row _
  have h := Fintype.card_congr
    ((Equiv.refl (RowHeads color row)).equivCongr (Fintype.equivFin (RowHeads color row)).symm)
  rwa [Fintype.card_perm] at h

/-- The product of row-order factorials summed over legal assignments. -/
noncomputable def factorialAssignmentCount {n : ℕ} (s : Finset (Fin (n - 2))) : ℕ := by
  classical
  exact ∑ color : (BlockHeads s → Fin 2), if FitsRows color then
    ∏ row : Fin 2, (Fintype.card (RowHeads color row)).factorial else 0

/-- The exact factorial count attached to each selection in inclusion–exclusion. -/
theorem card_edge_intersection_eq_factorials {n : ℕ} (s : Finset (Fin (n - 2))) :
    (s.inf edgeEvent).card = factorialAssignmentCount s := by
  classical
  unfold factorialAssignmentCount
  let pay (color : BlockHeads s → Fin 2) :=
    ∏ row : Fin 2, (Fintype.card (RowHeads color row)).factorial
  calc
    _ = Fintype.card (RowPlans s) := (Fintype.card_coe _).symm.trans
      (Fintype.card_congr (rowPlanEquiv s)).symm
    _ = ∑ color : {color : BlockHeads s → Fin 2 // FitsRows color}, pay color.1 := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro c _
      exact card_rowOrders c.1
    _ = ∑ color ∈ Finset.univ.filter FitsRows, pay color :=
      (Finset.sum_subtype _ (by simp) pay).symm
    _ = _ := Finset.sum_filter _ _

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanBlockSigns.lean =====
section
/-! The inclusion–exclusion sign factors over the literal maximal blocks. -/

open scoped BigOperators

namespace KauersKoutschan

private def upperEmbedding (n : ℕ) : Fin (n - 2) ↪ Fin n :=
  ⟨upper, fun _ _ h => Fin.ext (by have e := congrArg Fin.val h; simp only [upper] at e; omega)⟩

private theorem mem_upper_image {n : ℕ} (s : Finset (Fin (n - 2))) (b : Fin n) :
    b ∈ s.map (upperEmbedding n) ↔ 2 ≤ (b : ℕ) ∧ selectedAt s ((b : ℕ) - 2) := by
  constructor
  · rintro h
    obtain ⟨i, hi, hb⟩ := Finset.mem_map.mp h
    have hv : (i : ℕ) + 2 = b := congrArg Fin.val hb
    refine ⟨by omega, Finset.mem_image.mpr ⟨i, hi, by omega⟩⟩
  · rintro ⟨hlo, hsel⟩
    obtain ⟨i, hi, hb⟩ := Finset.mem_image.mp hsel
    exact Finset.mem_map.mpr ⟨i, hi, Fin.ext (by change (i : ℕ) + 2 = b; omega)⟩

private def headComplementEquiv {n : ℕ} (s : Finset (Fin (n - 2))) :
    BlockHeads s ≃ ↥((s.map (upperEmbedding n))ᶜ) where
  toFun b := ⟨b.1, Finset.mem_compl.mpr (fun h => b.2 ((mem_upper_image s b.1).mp h))⟩
  invFun b := ⟨b.1, fun h => Finset.mem_compl.mp b.2 ((mem_upper_image s b.1).mpr h)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem card_heads_add_card_edges {n : ℕ} (s : Finset (Fin (n - 2))) :
    Fintype.card (BlockHeads s) + s.card = n := by
  classical
  have hs := Finset.card_compl_add_card (s.map (upperEmbedding n))
  rw [Fintype.card_congr (headComplementEquiv s), Fintype.card_coe]
  simpa using hs

/-- Each block contributes exactly one chosen edge per vertex after its head. -/
theorem sum_runLength_sub_one {n : ℕ} (s : Finset (Fin (n - 2))) :
    (∑ b : BlockHeads s, (runLength s b.1 - 1)) = s.card := by
  classical
  have h := sum_runLength s
  have h' : (∑ b : BlockHeads s, (runLength s b.1 - 1 + 1)) = n := by
    simpa only [Nat.sub_add_cancel (runLength_pos s _)] using h
  have ht : (∑ b : BlockHeads s, (runLength s b.1 - 1)) + Fintype.card (BlockHeads s) = n := by
    simpa [Finset.sum_add_distrib] using h'
  have hs := card_heads_add_card_edges s
  omega

theorem sign_eq_prod_block_signs {n : ℕ} (s : Finset (Fin (n - 2))) :
    sign s.card = ∏ b : BlockHeads s, sign (runLength s b.1 - 1) := by
  unfold sign
  rw [Finset.prod_pow_eq_pow_sum, sum_runLength_sub_one]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanSignedBlocks.lean =====
section
/-! The original permutation count has the signed factorial block expansion. -/

open scoped BigOperators

namespace KauersKoutschan

/-- Exact signed expansion of the original permutation count.
Each selected edge set contributes the product of its block signs and the sum
of row-order factorials over its legal assignments. -/
theorem permutationCount_signed_factorial_blocks (n : ℕ) :
    (permutationCount n : ℚ) =
      ∑ s ∈ (Finset.univ : Finset (Fin (n - 2))).powerset,
        (∏ b : BlockHeads s, sign (runLength s b.1 - 1)) * (factorialAssignmentCount s : ℚ) := by
  classical
  have h := congrArg (fun z : ℤ => (z : ℚ)) (permutationCount_inclusion_exclusion n)
  push_cast at h
  change (permutationCount n : ℚ) =
    ∑ s ∈ (Finset.univ : Finset (Fin (n - 2))).powerset,
      sign s.card * ((s.inf edgeEvent).card : ℚ) at h
  simp_rw [sign_eq_prod_block_signs, card_edge_intersection_eq_factorials] at h
  exact h

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanCompositionCount.lean =====
section
/-! Reindex the signed factorial count by the two actual value compositions. -/

open scoped BigOperators

namespace KauersKoutschan

abbrev ValueCompositions (n : ℕ) := (row : Fin 2) → Composition (rowLength n row)

abbrev CompositionHeads {n : ℕ} (c : ValueCompositions n) :=
  Σ row : Fin 2, Fin (c row).toCompositionAsSet.length

def compositionBlockSize {n : ℕ} (c : ValueCompositions n) (q : CompositionHeads c) : ℕ :=
  (c q.1).toCompositionAsSet.blocksFun q.2

private def compositionFits {n : ℕ} (c : ValueCompositions n)
    (color : CompositionHeads c → Fin 2) : Prop := by
  classical
  exact ∀ row, (∑ q : {q : CompositionHeads c // color q = row}, compositionBlockSize c q.1) =
    rowLength n row

noncomputable def compositionAssignmentCount {n : ℕ} (c : ValueCompositions n) : ℕ := by
  classical
  exact ∑ color : CompositionHeads c → Fin 2, if compositionFits c color then
    ∏ row : Fin 2, (Fintype.card {q : CompositionHeads c // color q = row}).factorial else 0

noncomputable def compositionSign {n : ℕ} (c : ValueCompositions n) : ℚ :=
  ∏ q : CompositionHeads c, sign (compositionBlockSize c q - 1)

private theorem factorialAssignmentCount_eq_composition {n : ℕ} (s : Finset (Fin (n - 2))) :
    factorialAssignmentCount s = compositionAssignmentCount (selectedEdgeCompositions n s) := by
  classical
  let c := selectedEdgeCompositions n s
  let e : CompositionHeads c ≃ BlockHeads s := compositionHeadEquiv s
  let f := e.symm.arrowCongr (Equiv.refl (Fin 2))
  unfold factorialAssignmentCount compositionAssignmentCount
  apply Fintype.sum_equiv f
  intro color
  let fiber (row : Fin 2) : RowHeads color row ≃ {q : CompositionHeads c // f color q = row} :=
    e.symm.subtypeEquiv (fun b => by
      change color b = row ↔ color (e (e.symm b)) = row
      rw [e.apply_symm_apply])
  have hlen (q : CompositionHeads c) : runLength s (e q).1 = compositionBlockSize c q :=
    compositionHeadEquiv_length s q
  have hsum (row : Fin 2) :
      (∑ b : RowHeads color row, runLength s b.1.1) =
        ∑ q : {q : CompositionHeads c // f color q = row}, compositionBlockSize c q.1 := by
    apply Fintype.sum_equiv (fiber row)
    intro b
    have h := hlen (e.symm b.1)
    rw [e.apply_symm_apply] at h
    exact h
  have hfit : FitsRows color ↔ compositionFits c (f color) := by
    unfold FitsRows compositionFits
    simp_rw [hsum]
  by_cases h : FitsRows color
  · rw [if_pos h, if_pos (hfit.mp h)]
    apply Finset.prod_congr rfl
    intro row _
    rw [Fintype.card_congr (fiber row)]
  · rw [if_neg h, if_neg (fun hc => h (hfit.mpr hc))]

private theorem blockSign_eq_composition {n : ℕ} (s : Finset (Fin (n - 2))) :
    (∏ b : BlockHeads s, sign (runLength s b.1 - 1)) =
      compositionSign (selectedEdgeCompositions n s) := by
  classical
  unfold compositionSign
  apply Fintype.prod_equiv (compositionHeadEquiv s).symm
  intro b
  have h := compositionHeadEquiv_length s ((compositionHeadEquiv s).symm b)
  rw [(compositionHeadEquiv s).apply_symm_apply] at h
  rw [h]
  rfl

/-- The original permutation count, expressed as signed factorial weights of
all compositions of the two value-chain lengths. -/
theorem permutationCount_signed_compositions (n : ℕ) :
    (permutationCount n : ℚ) =
      ∑ c : ValueCompositions n, compositionSign c * (compositionAssignmentCount c : ℚ) := by
  classical
  rw [permutationCount_signed_factorial_blocks, Finset.powerset_univ]
  apply Fintype.sum_equiv (selectedEdgeCompositions n)
  intro s
  rw [blockSign_eq_composition, factorialAssignmentCount_eq_composition]

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanCompositionCoefficients.lean =====
section
/-! The original permutation count is a coefficient of the two column series. -/

open scoped BigOperators

namespace KauersKoutschan

open PowerSeries

noncomputable def targetDegree (n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (rowLength n 0) + Finsupp.single 1 (rowLength n 1)

theorem targetDegree_apply (n : ℕ) (row : Fin 2) :
    targetDegree n row = rowLength n row := by
  fin_cases row <;> simp [targetDegree]

private noncomputable def signedMarkerWeight (length : ℕ) : rowMarkedWeights :=
  (-1) ^ (length - 1) * (blockMarker 0 length + blockMarker 1 length)

private theorem markedColumn_coeff_compositions (n : ℕ) :
    coeff n markedColumns =
      ∑ c : Composition n, ∏ k : Fin c.toCompositionAsSet.length,
        signedMarkerWeight (c.toCompositionAsSet.blocksFun k) := by
  rw [show markedColumns = compositionSeries (fun length =>
    (-1 : rowMarkedWeights) ^ (length - 1) *
      (MvPolynomial.X 0 * (MvPolynomial.C (rowMarker 0)) ^ length +
        MvPolynomial.X 1 * (MvPolynomial.C (rowMarker 1)) ^ length)) by rfl,
    compositionSeries, coeff_mk, weightedCompositionSum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← c.toCompositionAsSet_blocks]
  simp only [CompositionAsSet.blocks, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro k _
  simp only [signedMarkerWeight, blockMarker, map_pow, Function.comp_apply]

private def twoCompositions (n : ℕ) :
    ValueCompositions n ≃ Composition (rowLength n 0) × Composition (rowLength n 1) :=
  piFinTwoEquiv (fun row => Composition (rowLength n row))

private theorem markedColumns_product (n : ℕ) :
    coeff (rowLength n 0) markedColumns * coeff (rowLength n 1) markedColumns =
      ∑ c : ValueCompositions n,
        ∏ q : CompositionHeads c, signedMarkerWeight (compositionBlockSize c q) := by
  rw [markedColumn_coeff_compositions, markedColumn_coeff_compositions, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun k : Composition (rowLength n 0) × Composition (rowLength n 1) =>
    (∏ j : Fin k.1.toCompositionAsSet.length, signedMarkerWeight (k.1.toCompositionAsSet.blocksFun j)) *
    ∏ j : Fin k.2.toCompositionAsSet.length, signedMarkerWeight (k.2.toCompositionAsSet.blocksFun j))]
  apply Fintype.sum_equiv (twoCompositions n).symm
  intro c
  rw [Fintype.prod_sigma, Fin.prod_univ_two]
  rfl

private theorem compositionProduct_coeff {n : ℕ} (c : ValueCompositions n) :
        (factorialMomentPair (∏ q : CompositionHeads c, signedMarkerWeight (compositionBlockSize c q))).coeff
      (targetDegree n) =
        (compositionSign c : ℝ) * (compositionAssignmentCount c : ℝ) := by
  classical
  let length := compositionBlockSize c
  have hsign : (∏ q : CompositionHeads c, (-1 : rowMarkedWeights) ^ (length q - 1)) =
      MvPolynomial.C (MvPolynomial.C (compositionSign c : ℝ) : TwoVariablePolynomial) := by
    unfold compositionSign
    simp only [Rat.cast_prod, sign, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, map_prod, map_pow, map_neg,
      map_one]
    rfl
  have hprod : (∏ q : CompositionHeads c, (blockMarker 0 (length q) + blockMarker 1 (length q))) =
      ∑ color : CompositionHeads c → Fin 2, ∏ q, blockMarker (color q) (length q) := by
    simpa only [Fin.sum_univ_two] using
      (Fintype.prod_sum (fun (q : CompositionHeads c) (row : Fin 2) => blockMarker row (length q)))
  simp only [signedMarkerWeight, Finset.prod_mul_distrib]
  rw [hsign, hprod, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    MvPolynomial.coeff_C_mul, map_sum]
  apply congrArg (fun a => (compositionSign c : ℝ) * a)
  change (MvPolynomial.coeffAddMonoidHom (targetDegree n))
    (∑ color : CompositionHeads c → Fin 2, factorialMomentPair (∏ q, blockMarker (color q) (length q))) = _
  rw [map_sum]
  unfold compositionAssignmentCount
  push_cast
  apply Finset.sum_congr rfl
  intro color _
  change (factorialMomentPair (∏ q, blockMarker (color q) (length q))).coeff (targetDegree n) = _
  rw [coeff_moment_assignment]
  simp only [targetDegree_apply]
  split_ifs <;> first | rfl | contradiction

/-- The literal permutation count is obtained by extracting the two target
row lengths after applying the two-variable factorial functional. -/
theorem permutationCount_eq_column_coefficient (n : ℕ) :
    (permutationCount n : ℝ) =
      (factorialMomentPair
        (coeff (rowLength n 0) markedColumns * coeff (rowLength n 1) markedColumns)).coeff (targetDegree n) := by
  classical
  have h := congrArg (Rat.castHom ℝ) (permutationCount_signed_compositions n)
  change ((permutationCount n : ℚ) : ℝ) =
    (↑(∑ c : ValueCompositions n, compositionSign c * (compositionAssignmentCount c : ℚ)) : ℝ) at h
  push_cast at h
  rw [h, markedColumns_product, map_sum]
  change _ = (MvPolynomial.coeffAddMonoidHom (targetDegree n)) (∑ c : ValueCompositions n,
    factorialMomentPair (∏ q : CompositionHeads c, signedMarkerWeight (compositionBlockSize c q)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact (compositionProduct_coeff c).symm

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanDiagonalCoefficients.lean =====
section
/-! Coefficient extraction for a shifted complete homogeneous character. -/

open scoped BigOperators

namespace KauersKoutschan

noncomputable abbrev twoDegree (p q : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q

private theorem coeff_rowPowers (p q r s : ℕ) :
    (rowMarker 0 ^ r * rowMarker 1 ^ s).coeff (twoDegree p q) =
      if p = r ∧ q = s then 1 else 0 := by
  change (MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ s : TwoVariablePolynomial).coeff
    (twoDegree p q) = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, mul_one]
  have heq : twoDegree r s = twoDegree p q ↔ p = r ∧ q = s := by
    constructor
    · intro h
      have h₀ := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      have h₁ := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      exact ⟨by simpa [twoDegree] using h₀.symm, by simpa [twoDegree] using h₁.symm⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  change (if twoDegree r s = twoDegree p q then (1 : ℝ) else 0) = _
  by_cases h : twoDegree r s = twoDegree p q
  · rw [if_pos h, if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (fun hc => h (heq.mpr hc))]

/-- The literal coefficient of the shifted character is either zero or one,
given exactly by the two lower bounds and the total-degree equation. -/
theorem coeff_shifted_diagonal (p q r s m : ℕ) :
    ((rowMarker 0 ^ r * rowMarker 1 ^ s) *
      (traceComplete (rowMarker 0 * rowMarker 1) m).eval (rowMarker 0 + rowMarker 1)).coeff
      (twoDegree p q) =
      if r ≤ p ∧ s ≤ q ∧ p + q = r + s + m then 1 else 0 := by
  rw [traceComplete_eval_geometric, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (k : ℕ) :
      ((rowMarker 0 ^ r * rowMarker 1 ^ s) *
        (rowMarker 0 ^ k * rowMarker 1 ^ (m - k))).coeff (twoDegree p q) =
          if p = r + k ∧ q = s + (m - k) then 1 else 0 := by
    rw [show (rowMarker 0 ^ r * rowMarker 1 ^ s) *
      (rowMarker 0 ^ k * rowMarker 1 ^ (m - k)) =
      rowMarker 0 ^ (r + k) * rowMarker 1 ^ (s + (m - k)) by rw [pow_add, pow_add]; ring]
    exact coeff_rowPowers p q (r + k) (s + (m - k))
  simp_rw [hterm]
  split_ifs with h
  · obtain ⟨hr, hs, hdegree⟩ := h
    have hk : p - r < m + 1 := by omega
    have hp : p = r + (p - r) := by omega
    have hq : q = s + (m - (p - r)) := by omega
    rw [Finset.sum_eq_single (p - r)]
    · rw [if_pos ⟨hp, hq⟩]
    · intro j _ hj
      apply if_neg
      intro hj'
      exact hj (by have := hj'.1; omega)
    · intro hk'
      exact (hk' (Finset.mem_range.mpr hk)).elim
  · apply Finset.sum_eq_zero
    intro k hk
    apply if_neg
    intro hh
    have hkm := Finset.mem_range.mp hk
    exact h (by obtain ⟨_, _⟩ := hh; omega)

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanCertificate.lean =====
section
/-! Exact polynomial coefficient computation for Kauers--Koutschan,
    PROOF.md sections 4--5. The permutation-counting argument and the
    derivation of the Schur moment recurrence remain outside this file.
    Coefficients are in ascending order; six state components are
    handled as independent formal basis vectors.
-/
namespace KauersKoutschanCertificate
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Poly := List Rat

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (c : Rat) (p : Poly) : Poly := p.map (c * ·)
def sub (p q : Poly) : Poly := add p (scale (-1) q)
def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => add (scale a q) (0 :: mul p q)

def constant (r : Rat) : Poly := [r]
def nPoly (t : Nat) : Poly := [(t : Rat), 2]
def zeroPoly (p : Poly) : Bool := p.all (fun r => r == 0)
def signed (k : Nat) : Rat := if k % 2 = 0 then 1 else -1

def operatorCoeffs : List Poly := [
  [0, 262711, 1387742, -824875, -1855253, -111530, 680983, 364242, 84992, 10332, 640, 16],
  [0, -1050844, -9705192, -7414683, 3536494, 6459004, 3326393, 903534, 144684, 13756, 720, 16],
  [3492344, -2212342, -8507169, -11544227, -12034116, -8216995, -3442049, -890050, -142300, -13660, -720, -16],
  [19817984, 45323852, 825228, -57004661, -57059306, -28077270, -8398637, -1631510, -207980, -16828, -784, -16],
  [9586160, 6680237, -13772613, -27689586, -22162455, -9855085, -2629562, -427656, -41332, -2176, -48],
  [22192864, 44710768, -2924668, -52385912, -45161616, -18784740, -4549208, -674256, -60400, -3008, -64],
  [557152, -2032472, -2937392, -1594200, -517688, -122032, -19856, -1792, -64],
  [3786960, 7105324, -1191064, -8059160, -5938996, -2073752, -402736, -44528, -2624, -64],
  [-598208, -943004, 414196, 1213772, 728648, 203584, 29616, 2176, 64]]

def operatorAt (n : Poly) (cs : Poly) : Poly :=
  cs.foldr (fun c p => add (constant c) (mul n p)) []

def bit (mask i : Nat) : Nat := mask / 2^i % 2

def cells (t mask : Nat) : Nat × Int :=
  let a := bit mask 0
  let b := bit mask 1
  let c := bit mask 2
  let d := bit mask 3
  let p := Int.ofNat ((t+1)/2)
  let q := Int.ofNat (t/2)
  (t+1-a-b-c-d, min (min (p-(Int.ofNat a)-(Int.ofNat b)) (q-(Int.ofNat c)-(Int.ofNat d))) (min (p-(Int.ofNat a)-(Int.ofNat c)) (q-(Int.ofNat b)-(Int.ofNat d))))

def basis (i j : Nat) : Poly := if i=j then [1] else []

structure State where
  D : List Poly
  U : List Poly
  E : List Poly
  T : List Poly

def advance (i : Nat) (st : State) (k : Nat) : State :=
  let d := add (mul (nPoly (k+1)) (st.D[k]!)) (scale (signed (k+1)) (basis i 5))
  let u := sub d (st.U[k]!)
  let e := add (scale (-1) (mul [((k+1 : Nat) : Rat), 1] (st.E[k]!))) (basis i 5)
  let center := if k%2=0 then st.E[k/2]! else []
  let t := add d (scale (1/2) (add (sub (scale (-1) (mul (nPoly (k+2)) (st.T[k]!))) (st.U[k]!)) center))
  ⟨st.D ++ [d], st.U ++ [u], st.E ++ [e], st.T ++ [t]⟩

def state (i : Nat) : State :=
  (List.range 19).foldl (advance i)
    ⟨[basis i 2], [basis i 3], [basis i 4], [basis i 0,basis i 1]⟩

def count (st : State) (t : Nat) : Poly :=
  (List.range 16).foldl (fun acc mask =>
    let (s,j) := cells t mask
    let low := j.toNat+1
    let part := (List.range ((s+1)/2-low)).foldl (fun p r =>
      let k := low+r
      sub p (scale (signed s / ((s-2*k : Nat) : Rat)) (sub (st.E[s-k]!) (st.E[k]!))))
      (st.T[s]!)
    add acc part) []

def originalResidual (n : Poly) (values : List Poly) : Poly :=
  (operatorCoeffs.zip values).foldl
    (fun p (cs,v) => add p (mul (operatorAt n cs) v)) []

def zeilbergerResidual (n : Poly) (a : List Poly) : Poly :=
  let b := (List.range 11).map (fun (i : Nat) =>
    let k := add n (constant (i : Rat))
    add (add a[i+3]! a[i+2]!)
      (scale (1/2) (add (mul (add k [4]) a[i+1]!) (mul (sub k [1]) a[i]!))))
  let cc := (List.range 7).map (fun (i : Nat) =>
    let k := add n (constant (i : Rat))
    add b[i+4]! (scale (1/2) (add (sub (mul (add k [4]) b[i+2]!) b[i+1]!) (mul (sub [1] k) b[i]!))))
  sub (sub (sub (add (sub (sub (scale 4 cc[6]!) (scale 4 (mul (add n [11]) cc[5]!)))
      (mul (add (scale 8 n) [75]) cc[4]!)) (mul (sub [3] n) cc[3]!))
      (scale 2 cc[2]!)) (mul (add (scale 7 n) [22]) cc[1]!)) (scale 4 (mul n cc[0]!))

def originalCheck (t i : Nat) : Bool :=
  let st := state i
  zeroPoly (originalResidual (nPoly t) ((List.range 9).map (fun j => count st (t+j))))

def zeilbergerCheck (t i : Nat) : Bool :=
  let st := state i
  zeroPoly (zeilbergerResidual (nPoly t) ((List.range 14).map (fun j => count st (t+j))))

def directD (n : Nat) : List Rat :=
  (List.range (n+1)).foldl (fun ds k => ds ++ [((k+1 : Nat) : Rat)*ds[k]! + signed (k+1)]) [1]

def directCount (n : Nat) : Rat :=
  let ds := directD n
  (List.range 16).foldl (fun acc mask =>
    let (m, cutoff) := cells n mask
    if cutoff < 0 then acc else
    acc + ((List.range (cutoff.toNat+1)).foldl (fun v j =>
      let k := m-j
      v + (signed j*ds[k]! - signed k*ds[j]!) / ((k-j : Nat) : Rat)) 0)) 0

def initialOriginal (n : Nat) : Bool :=
  zeroPoly (originalResidual (constant (n : Rat)) ((List.range 9).map (fun j => constant (directCount (n+j)))))

def initialZeilberger (n : Nat) : Bool :=
  zeroPoly (zeilbergerResidual (constant (n : Rat)) ((List.range 14).map (fun j => constant (directCount (n+j)))))

theorem original_even : (List.range 6).all (originalCheck 4) = true := by decide +kernel
theorem original_odd : (List.range 6).all (originalCheck 5) = true := by decide +kernel
theorem zeilberger_even : (List.range 6).all (zeilbergerCheck 4) = true := by decide +kernel
theorem zeilberger_odd : (List.range 6).all (zeilbergerCheck 5) = true := by decide +kernel
theorem original_initial : (List.range 4).all initialOriginal = true := by decide +kernel
theorem zeilberger_initial : (List.range 4).all initialZeilberger = true := by decide +kernel

#print axioms original_even
#print axioms original_odd
#print axioms zeilberger_even
#print axioms zeilberger_odd
#print axioms original_initial
#print axioms zeilberger_initial
end
end KauersKoutschanCertificate
end

-- ===== from lean/Conjectures/KauersKoutschanCount.lean =====
section
/-! The sixteen numerator choices in the literal finite-sum formula. -/

open scoped BigOperators

namespace KauersKoutschan

open KauersKoutschanCertificate (bit cells)

private theorem bit_le_one (mask i : ℕ) : bit mask i ≤ 1 := by
  unfold bit
  omega

theorem cells_shift (h t mask : ℕ) (ht : 4 ≤ t) :
    cells (2 * h + t) mask = (2 * h + (cells t mask).1, (h : ℤ) + (cells t mask).2) := by
  have ha := bit_le_one mask 0
  have hb := bit_le_one mask 1
  have hc := bit_le_one mask 2
  have hd := bit_le_one mask 3
  have hp : (2 * h + t + 1) / 2 = h + (t + 1) / 2 := by omega
  have hq : (2 * h + t) / 2 = h + t / 2 := by omega
  simp only [cells, hp, hq, Int.natCast_add, Int.ofNat_eq_natCast, add_sub_assoc, ← add_min, Prod.mk.injEq, and_true]
  omega

private theorem cells_cutoff (t mask : ℕ) (ht : 4 ≤ t) :
    0 ≤ (cells t mask).2 ∧ (cells t mask).2.toNat + 1 ≤ ((cells t mask).1 + 1) / 2 := by
  have ha := bit_le_one mask 0
  have hb := bit_le_one mask 1
  have hc := bit_le_one mask 2
  have hd := bit_le_one mask 3
  unfold cells
  simp only [Int.ofNat_eq_natCast]
  omega

/-- Equation (4), expressed directly as sums of the sixteen mask contributions. -/
def finiteSumCount (n : ℕ) : ℚ :=
  ∑ mask ∈ Finset.range 16,
    if (cells n mask).2 < 0 then 0 else
      ∑ j ∈ Finset.range ((cells n mask).2.toNat + 1),
        dividedDifference ((cells n mask).1 - j) j

/-- Equation (6), evaluated on the literal shifted derangement moments. -/
def shiftedSumCount (h t : ℕ) : ℚ :=
  ∑ mask ∈ Finset.range 16,
    let s := (cells t mask).1
    let cutoff := (cells t mask).2.toNat + 1
    dividedSum (2 * h + s) -
      ∑ i ∈ Finset.range ((s + 1) / 2 - cutoff),
        sign s * (moment (h + s - (cutoff + i)) - moment (h + (cutoff + i))) /
          ((s - 2 * (cutoff + i) : ℕ) : ℚ)

theorem finiteSumCount_eq_shifted (h t : ℕ) (ht : 4 ≤ t) :
    finiteSumCount (2 * h + t) = shiftedSumCount h t := by
  unfold finiteSumCount shiftedSumCount
  apply Finset.sum_congr rfl
  intro mask _
  have hc := cells_cutoff t mask ht
  rw [cells_shift h t mask ht]
  have hnonneg : ¬ (h : ℤ) + (cells t mask).2 < 0 := by omega
  have hcut : ((h : ℤ) + (cells t mask).2).toNat + 1 = h + ((cells t mask).2.toNat + 1) := by
    omega
  simp only [if_neg hnonneg, hcut]
  exact truncated_pair_sum h (cells t mask).1 ((cells t mask).2.toNat + 1) hc.2

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanMaskExpansion.lean =====
section
/-! The two column numerators give exactly the sixteen source masks. -/

open scoped BigOperators

namespace KauersKoutschan

open PowerSeries
open KauersKoutschanCertificate (bit)

private theorem bit_le_one' (m i : ℕ) : bit m i ≤ 1 := by unfold bit; omega

private noncomputable def columnChoice (p : ℕ) (k : Fin 4) : rowMarkedWeights :=
  if bit k 0 + bit k 1 ≤ p then
    MvPolynomial.C (rowMarker 0 ^ bit k 0 * rowMarker 1 ^ bit k 1) *
      markedHomogeneous (p - bit k 0 - bit k 1)
  else 0

private theorem markedColumn_coeff_choices (p : ℕ) :
    PowerSeries.coeff p markedColumns = ∑ k : Fin 4, columnChoice p k := by
  rw [show markedColumns = signedColumnSeries (MvPolynomial.C (rowMarker 0)) (MvPolynomial.C (rowMarker 1))
    (MvPolynomial.X 0) (MvPolynomial.X 1) by rfl, signedColumnSeries_coeff]
  dsimp only
  let u : rowMarkedWeights := MvPolynomial.C (rowMarker 0)
  let v : rowMarkedWeights := MvPolynomial.C (rowMarker 1)
  let a : rowMarkedWeights := MvPolynomial.X 0
  let b : rowMarkedWeights := MvPolynomial.X 1
  have hd : (1 - a - b) * u * v = MvPolynomial.C (rowMarker 0 * rowMarker 1) * (1 - a - b) := by
    unfold u v
    rw [map_mul]
    ring
  have ht : (a - 1) * u + (b - 1) * v = u * (a - 1) + v * (b - 1) := by ring
  change ((traceComplete ((1 - a - b) * u * v) p).eval ((a - 1) * u + (b - 1) * v)) + _ + _ = _
  rw [hd, ht]
  change markedHomogeneous p + (if 1 ≤ p then (u + v) * markedHomogeneous (p - 1) else 0) +
    (if 2 ≤ p then (u * v) * markedHomogeneous (p - 2) else 0) = _
  rw [Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, columnChoice, bit, u, v, Nat.sub_sub]
  split_ifs <;> ring

private def columnsOfMask : Fin 16 ≃ Fin 4 × Fin 4 where
  toFun m :=
    ⟨⟨bit m 0 + 2 * bit m 2, by have := bit_le_one' m 0; have := bit_le_one' m 2; omega⟩,
      ⟨bit m 1 + 2 * bit m 3, by have := bit_le_one' m 1; have := bit_le_one' m 3; omega⟩⟩
  invFun k :=
    ⟨(k.1 : ℕ) % 2 + 2 * ((k.2 : ℕ) % 2) + 4 * ((k.1 : ℕ) / 2) + 8 * ((k.2 : ℕ) / 2), by
      have := k.1.isLt
      have := k.2.isLt
      omega⟩
  left_inv m := by fin_cases m <;> decide
  right_inv k := by rcases k with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

private theorem columnsOfMask_bits (m : Fin 16) :
    bit (columnsOfMask m).1 0 = bit m 0 ∧
      bit (columnsOfMask m).1 1 = bit m 2 ∧
      bit (columnsOfMask m).2 0 = bit m 1 ∧
      bit (columnsOfMask m).2 1 = bit m 3 := by
  fin_cases m <;> decide

/-- The polynomial contribution of the mask before taking the factorial moment. -/
noncomputable def maskWeight (p q m : ℕ) : rowMarkedWeights :=
  let a := bit m 0
  let b := bit m 1
  let c := bit m 2
  let d := bit m 3
  if a + c ≤ p ∧ b + d ≤ q then
    MvPolynomial.C (rowMarker 0 ^ (a + b) * rowMarker 1 ^ (c + d)) *
      (markedHomogeneous (p - a - c) * markedHomogeneous (q - b - d))
  else 0

theorem markedColumns_product_mask (p q : ℕ) :
    PowerSeries.coeff p markedColumns * PowerSeries.coeff q markedColumns =
      ∑ m : Fin 16, maskWeight p q m := by
  rw [markedColumn_coeff_choices, markedColumn_coeff_choices, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun k : Fin 4 × Fin 4 => columnChoice p k.1 * columnChoice q k.2)]
  apply Fintype.sum_equiv columnsOfMask.symm
  intro k
  let m := columnsOfMask.symm k
  have hk : columnsOfMask m = k := columnsOfMask.apply_symm_apply k
  change columnChoice p k.1 * columnChoice q k.2 = maskWeight p q m
  rw [← hk]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := columnsOfMask_bits m
  dsimp [columnChoice, maskWeight]
  rw [h₀, h₁, h₂, h₃]
  by_cases hp : bit m 0 + bit m 2 ≤ p <;> by_cases hq : bit m 1 + bit m 3 ≤ q <;>
    simp [hp, hq, pow_add, map_mul]
  ring

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanMaskCoefficients.lean =====
section
/-! The extracted contribution of each source mask is its truncated
derangement divided-difference sum. -/

open scoped BigOperators

namespace KauersKoutschan

open KauersKoutschanCertificate (bit cells)

private theorem factorialMomentPair_C_mul
    (a : TwoVariablePolynomial) (z : rowMarkedWeights) :
    factorialMomentPair (MvPolynomial.C a * z) = a * factorialMomentPair z := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem coeff_shifted_trace_moment (p q r s p' q' : ℕ)
    (hdegree : p + q = r + s + p' + q') :
    (factorialMomentPair (MvPolynomial.C (rowMarker 0 ^ r * rowMarker 1 ^ s) *
      (markedHomogeneous p' * markedHomogeneous q'))).coeff (twoDegree p q) =
      ∑ j ∈ Finset.range (min p' q' + 1),
        if r + j ≤ p ∧ s + j ≤ q then (dividedDifference (p' + q' + 1 - j) j : ℝ) else 0 := by
  rw [factorialMomentPair_C_mul, factorialMomentPair_marked_trace_product, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hmin := Finset.mem_range.mp hj
  have hjp : j ≤ p' := le_trans (by omega : j ≤ min p' q') (min_le_left _ _)
  have hjq : j ≤ q' := le_trans (by omega : j ≤ min p' q') (min_le_right _ _)
  let m := p' + q' - 2 * j
  let a := rowMarker 0
  let b := rowMarker 1
  let H := (traceComplete (a * b) m).eval (a + b)
  let v := (dividedDifference (j + (m + 1)) j : ℝ)
  change (a ^ r * b ^ s * ((a * b) ^ j * H * MvPolynomial.C v)).coeff (twoDegree p q) = _
  rw [show a ^ r * b ^ s * ((a * b) ^ j * H * MvPolynomial.C v) =
    MvPolynomial.C v * ((a ^ (r + j) * b ^ (s + j)) * H) by rw [mul_pow, pow_add, pow_add]; ring,
    MvPolynomial.coeff_C_mul]
  have hd : p + q = (r + j) + (s + j) + m := by dsimp [m]; omega
  have hk : j + (m + 1) = p' + q' + 1 - j := by dsimp [m]; omega
  change v * ((rowMarker 0 ^ (r + j) * rowMarker 1 ^ (s + j)) *
      (traceComplete (rowMarker 0 * rowMarker 1) m).eval (rowMarker 0 + rowMarker 1)).coeff
      (twoDegree p q) = _
  rw [coeff_shifted_diagonal]
  simp only [v, hd, hk, and_true, mul_ite, mul_one, mul_zero]

private theorem rowLength_sum (n : ℕ) : rowLength n 0 + rowLength n 1 = n := by
  change (n + 1 - 0) / 2 + (n + 1 - 1) / 2 = n
  omega

set_option maxHeartbeats 1000000 in
/-- The exact coefficient from one mask matches the source cutoff and moment. -/
theorem coeff_maskWeight (n mask : ℕ) :
    (factorialMomentPair (maskWeight (rowLength n 0) (rowLength n 1) mask)).coeff
        (twoDegree (rowLength n 0) (rowLength n 1)) =
      ((if (cells n mask).2 < 0 then 0 else
        ∑ j ∈ Finset.range ((cells n mask).2.toNat + 1),
          dividedDifference ((cells n mask).1 - j) j) : ℚ) := by
  let p := rowLength n 0
  let q := rowLength n 1
  let a := bit mask 0
  let b := bit mask 1
  let c := bit mask 2
  let d := bit mask 3
  let s := (cells n mask).1
  let u := (cells n mask).2
  let p' := p - a - c
  let q' := q - b - d
  have hn : p + q = n := rowLength_sum n
  have hs : s = n + 1 - a - b - c - d := rfl
  have hu : u = min (min ((p : ℤ) - a - b) ((q : ℤ) - c - d))
      (min ((p : ℤ) - a - c) ((q : ℤ) - b - d)) := by
    simp [u, cells, a, b, c, d, p, q, rowLength]
  have hfit : 0 ≤ u ↔ a + b ≤ p ∧ c + d ≤ q ∧ a + c ≤ p ∧ b + d ≤ q := by
    rw [hu]
    simp only [le_min_iff]
    omega
  change (factorialMomentPair (if a + c ≤ p ∧ b + d ≤ q then
    MvPolynomial.C (rowMarker 0 ^ (a + b) * rowMarker 1 ^ (c + d)) *
      (markedHomogeneous p' * markedHomogeneous q') else 0)).coeff (twoDegree p q) =
    (((if u < 0 then 0 else
      ∑ j ∈ Finset.range (u.toNat + 1), dividedDifference (s - j) j) : ℚ) : ℝ)
  by_cases hcol : a + c ≤ p ∧ b + d ≤ q
  · rw [if_pos hcol]
    have hdegree : p + q = (a + b) + (c + d) + p' + q' := by
      dsimp [p', q']
      omega
    have hs' : s = p' + q' + 1 := by
      rw [hs]
      dsimp [p', q']
      omega
    rw [coeff_shifted_trace_moment p q (a + b) (c + d) p' q' hdegree, hs']
    by_cases hrow : a + b ≤ p ∧ c + d ≤ q
    · have hnonneg : ¬u < 0 := not_lt_of_ge (hfit.mpr ⟨hrow.1, hrow.2, hcol.1, hcol.2⟩)
      let bound := min (min (p - a - b) (q - c - d)) (min p' q')
      have hb : u = (bound : ℤ) := by
        rw [hu]
        dsimp [bound, p', q']
        simp only [Nat.cast_min, Nat.cast_sub (show b ≤ p - a by omega),
          Nat.cast_sub (show d ≤ q - c by omega), Nat.cast_sub (show c ≤ p - a by omega),
          Nat.cast_sub (show d ≤ q - b by omega), Nat.cast_sub (show a ≤ p by omega),
          Nat.cast_sub (show c ≤ q by omega), Nat.cast_sub (show b ≤ q by omega)]
      have hfilter :
          (Finset.range (min p' q' + 1)).filter (fun j => a + b + j ≤ p ∧ c + d + j ≤ q) =
            Finset.range (bound + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        unfold bound
        omega
      rw [if_neg hnonneg, hb, Int.toNat_natCast, Rat.cast_sum, ← Finset.sum_filter, hfilter]
    · have hneg : u < 0 := by
        by_contra h
        have ht := hfit.mp (le_of_not_gt h)
        exact hrow ⟨ht.1, ht.2.1⟩
      rw [if_pos hneg, Rat.cast_zero]
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun h => hrow (by omega))
  · have hneg : u < 0 := by
      by_contra h
      have ht := hfit.mp (le_of_not_gt h)
      exact hcol ⟨ht.2.2.1, ht.2.2.2⟩
    rw [if_neg hcol, if_pos hneg]
    simp

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanEvaluation.lean =====
section
/-! Horner evaluation of the checked exact rational polynomial certificate. -/

open scoped BigOperators

namespace KauersKoutschanCertificate

/-- Evaluate ascending rational coefficients at an arbitrary value. -/
def eval (x : ℚ) : Poly → ℚ
  | [] => 0
  | c :: cs => c + x * eval x cs

theorem eval_add (x : ℚ) (p q : Poly) :
    eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b q =>
      simp only [add, eval, ih]
      ring

theorem eval_scale (x c : ℚ) (p : Poly) :
    eval x (scale c p) = c * eval x p := by
  induction p with
  | nil => simp [scale, eval]
  | cons a p ih =>
    simp only [scale, List.map_cons, eval]
    rw [show (List.map (c * ·) p) = scale c p by rfl, ih]
    ring

theorem eval_mul (x : ℚ) (p q : Poly) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval, ih]
    ring

private theorem eval_constant (x c : ℚ) : eval x (constant c) = c := by
  simp [constant, eval]

theorem eval_nPoly (x : ℚ) (t : ℕ) :
    eval x (nPoly t) = t + 2 * x := by
  simp [nPoly, eval]
  ring

private theorem eval_eq_zero (x : ℚ) (p : Poly) (hp : zeroPoly p = true) :
    eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have h : c = 0 ∧ zeroPoly cs = true := by
      simpa only [zeroPoly, List.all_cons, Bool.and_eq_true, beq_iff_eq] using hp
    simp [eval, h.1, ih h.2]

private theorem eval_operatorAt (x : ℚ) (n cs : Poly) :
    eval x (operatorAt n cs) = eval (eval x n) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold operatorAt at *
    rw [List.foldr_cons, eval_add, eval_mul, eval_constant, ih]
    rfl

/-- The order-eight operator evaluated on a list of scalar values. -/
def scalarOriginalResidual (n : ℚ) (values : List ℚ) : ℚ :=
    (operatorCoeffs.zip values).foldl (fun p (cs, v) => p + eval n cs * v) 0

private theorem eval_originalFold (x : ℚ) (n : Poly) (pairs : List (Poly × Poly))
    (p : Poly) :
    eval x (pairs.foldl (fun q (cs, v) => add q (mul (operatorAt n cs) v)) p) =
      (pairs.map (fun (cs, v) => (cs, eval x v))).foldl
        (fun q (cs, v) => q + eval (eval x n) cs * v) (eval x p) := by
  induction pairs generalizing p with
  | nil => rfl
  | cons pair pairs ih =>
    obtain ⟨cs, v⟩ := pair
    simp only [List.foldl_cons, List.map_cons, ih, eval_add, eval_mul, eval_operatorAt]

private theorem zip_eval (x : ℚ) (cs values : List Poly) :
    (cs.zip values).map (fun (c, v) => (c, eval x v)) = cs.zip (values.map (eval x)) := by
  induction cs generalizing values with
  | nil => rfl
  | cons c cs ih =>
    cases values with
    | nil => rfl
    | cons v values =>
      change (c, eval x v) :: ((cs.zip values).map (fun (c, v) => (c, eval x v))) =
        (c, eval x v) :: cs.zip (values.map (eval x))
      rw [ih]

theorem eval_originalResidual (x : ℚ) (n : Poly) (values : List Poly) :
    eval x (originalResidual n values) =
      scalarOriginalResidual (eval x n) (values.map (eval x)) := by
  rw [originalResidual, eval_originalFold, zip_eval, scalarOriginalResidual]
  rfl

/-- Each checked basis sequence satisfies the original operator at every
rational evaluation of the base index, for either certified parity. -/
theorem original_basis_eval (x : ℚ) (t i : ℕ) (ht : t = 4 ∨ t = 5) (hi : i < 6) :
    scalarOriginalResidual (t + 2 * x)
      (((List.range 9).map (fun j => count (state i) (t + j))).map (eval x)) = 0 := by
  let samples := (List.range 9).map (fun j => count (state i) (t + j))
  have hchecks : (List.range 6).all (originalCheck t) = true := by
    rcases ht with rfl | rfl
    · exact original_even
    · exact original_odd
  have hz : zeroPoly (originalResidual (nPoly t) samples) = true :=
    List.all_eq_true.mp hchecks i (List.mem_range.mpr hi)
  rw [← eval_nPoly, ← eval_originalResidual]
  exact eval_eq_zero x _ hz

/-- The order-eight recurrence as a sum over its nine source rows. -/
def orderEight (n : ℚ) (a : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range 9, eval n operatorCoeffs[j]! * a j

private theorem scalarOriginalResidual_eq (n : ℚ) (a : ℕ → ℚ) :
    scalarOriginalResidual n ((List.range 9).map a) = orderEight n a := by
  simp only [orderEight, Finset.sum_range_succ, Finset.sum_range_zero]
  rfl

private theorem scalarOriginalResidual_map_eval (n x : ℚ) (a : ℕ → Poly) :
    scalarOriginalResidual n (((List.range 9).map a).map (eval x)) =
      orderEight n (fun j => eval x (a j)) := by
  rw [List.map_map, scalarOriginalResidual_eq]
  rfl

theorem orderEight_basis (x : ℚ) (t i : ℕ) (ht : t = 4 ∨ t = 5) (hi : i < 6) :
    orderEight (t + 2 * x) (fun j => eval x (count (state i) (t + j))) = 0 :=
  (scalarOriginalResidual_map_eval (t + 2 * x) x (fun j => count (state i) (t + j))).symm.trans
    (original_basis_eval x t i ht hi)

/-- Arbitrary scalar combinations of the six evaluated basis sequences
satisfy the same exact recurrence. -/
theorem orderEight_linear_combination (x : ℚ) (t : ℕ) (ht : t = 4 ∨ t = 5)
    (w : Fin 6 → ℚ) :
    orderEight (t + 2 * x)
      (fun j => ∑ i : Fin 6, w i * eval x (count (state i) (t + j))) = 0 := by
  unfold orderEight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [mul_left_comm (eval _ _) (w i), ← Finset.mul_sum]
  rw [← orderEight, orderEight_basis x t i ht i.isLt, mul_zero]

end KauersKoutschanCertificate
end

-- ===== from lean/Conjectures/KauersKoutschanState.lean =====
section
/-! The six polynomial basis states reconstruct the literal shifted recurrence. -/

open scoped BigOperators

namespace KauersKoutschan

open KauersKoutschanCertificate

/-- The actual initial values of the six components in §5. -/
def initialComponents (h : ℕ) : Fin 6 → ℚ :=
  ![dividedSum (2 * h), dividedSum (2 * h + 1), derangement (2 * h),
    momentSum (2 * h), moment h, 1]

def combine (h : ℕ) (p : Fin 6 → Poly) : ℚ :=
  ∑ i, initialComponents h i * eval h (p i)

theorem combine_add (h : ℕ) (p q : Fin 6 → Poly) :
    combine h (fun i => add (p i) (q i)) = combine h p + combine h q := by
  simp only [combine, eval_add, mul_add, Finset.sum_add_distrib]

theorem combine_scale (h : ℕ) (c : ℚ) (p : Fin 6 → Poly) :
    combine h (fun i => scale c (p i)) = c * combine h p := by
  simp only [combine, eval_scale, Finset.mul_sum, mul_left_comm (initialComponents h _) c]

theorem combine_sub (h : ℕ) (p q : Fin 6 → Poly) :
    combine h (fun i => sub (p i) (q i)) = combine h p - combine h q := by
  rw [show (fun i => sub (p i) (q i)) = (fun i => add (p i) (scale (-1) (q i))) by rfl,
    combine_add, combine_scale, neg_one_mul, sub_eq_add_neg]

theorem combine_mul (h : ℕ) (c : Poly) (p : Fin 6 → Poly) :
    combine h (fun i => mul c (p i)) = eval h c * combine h p := by
  simp only [combine, eval_mul, Finset.mul_sum, mul_left_comm (initialComponents h _) (eval h c)]

private theorem combine_basis (h j : ℕ) (hj : j < 6) :
    combine h (fun i => basis i j) = initialComponents h ⟨j, hj⟩ := by
  unfold combine
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin 6)]
  · simp [basis, eval]
  · intro i _ hi
    have hne : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
    simp [basis, hne, eval]
  · simp

private theorem combine_zero (h : ℕ) : combine h (fun _ => []) = 0 := by
  simp [combine, eval]

private def statePrefix (i k : ℕ) : State :=
  (List.range k).foldl (advance i)
    ⟨[basis i 2], [basis i 3], [basis i 4], [basis i 0, basis i 1]⟩

private theorem statePrefix_succ (i k : ℕ) :
    statePrefix i (k + 1) = advance i (statePrefix i k) k := by
  simp [statePrefix, List.range_succ]

private theorem prefix_lengths (i k : ℕ) :
    (statePrefix i k).D.length = k + 1 ∧ (statePrefix i k).U.length = k + 1 ∧
    (statePrefix i k).E.length = k + 1 ∧ (statePrefix i k).T.length = k + 2 := by
  induction k with
  | zero => simp [statePrefix]
  | succ k ih =>
    rcases ih with ⟨hd, hu, he, ht⟩
    simp only [statePrefix_succ, advance, List.length_append, List.length_cons,
      List.length_nil, hd, hu, he, ht, and_self]

private theorem append_keep (xs : List Poly) (x : Poly) (j : ℕ) (hj : j < xs.length) :
    (xs ++ [x])[j]! = xs[j]! := by
  rw [getElem!_pos (xs ++ [x]) j (by simp; omega), getElem!_pos xs j hj, List.getElem_append_left hj]

private theorem append_new (xs : List Poly) (x : Poly) (j : ℕ) (hj : xs.length = j) :
    (xs ++ [x])[j]! = x := by
  rw [getElem!_pos (xs ++ [x]) j (by simp [hj]), List.getElem_append_right (by omega)]
  simp [hj]

theorem signed_eq_sign (n : ℕ) : signed n = sign n := by
  have hp : n = 2 * (n / 2) + n % 2 := by omega
  have hpow : sign n = (-1 : ℚ) ^ (n % 2) := by
    unfold sign
    conv_lhs => rw [hp, pow_add, pow_mul]
    norm_num
  rw [hpow, signed]
  have hb : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hb with he | ho
  · simp [he]
  · simp [ho]

private theorem sign_offset (h k : ℕ) : sign (2 * h + k) = sign k := by
  simp [sign, pow_add, pow_mul]

private structure Tracks (h k : ℕ) : Prop where
  d : ∀ j ≤ k, combine h (fun i => (statePrefix i k).D[j]!) = derangement (2 * h + j)
  u : ∀ j ≤ k, combine h (fun i => (statePrefix i k).U[j]!) = momentSum (2 * h + j)
  e : ∀ j ≤ k, combine h (fun i => (statePrefix i k).E[j]!) = moment (h + j)
  t : ∀ j ≤ k + 1, combine h (fun i => (statePrefix i k).T[j]!) = dividedSum (2 * h + j)

private theorem statePrefix_tracks (h k : ℕ) : Tracks h k := by
  induction k with
  | zero =>
    constructor
    · intro j hj
      have : j = 0 := by omega
      subst j
      change combine h (fun i => basis i 2) = _
      rw [combine_basis h 2 (by decide)]
      rfl
    · intro j hj
      have : j = 0 := by omega
      subst j
      change combine h (fun i => basis i 3) = _
      rw [combine_basis h 3 (by decide)]
      rfl
    · intro j hj
      have : j = 0 := by omega
      subst j
      change combine h (fun i => basis i 4) = _
      rw [combine_basis h 4 (by decide)]
      rfl
    · intro j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · change combine h (fun i => basis i 0) = _
        rw [combine_basis h 0 (by decide)]
        rfl
      · change combine h (fun i => basis i 1) = _
        rw [combine_basis h 1 (by decide)]
        rfl
  | succ k ih =>
    let prev (i : Fin 6) := statePrefix i k
    let d (i : Fin 6) :=
      add (mul (nPoly (k + 1)) (prev i).D[k]!) (scale (signed (k + 1)) (basis i 5))
    let center (i : Fin 6) := if k % 2 = 0 then (prev i).E[k / 2]! else []
    have hd : combine h d = derangement (2 * h + (k + 1)) := by
      rw [show 2 * h + (k + 1) = (2 * h + k) + 1 by omega,
        derangement_succ]
      simp only [d, combine_add, combine_mul, combine_scale, eval_nPoly,
        combine_basis h 5 (by decide), initialComponents,
        show combine h (fun i => (prev i).D[k]!) = _ from ih.d k le_rfl,
        signed_eq_sign, show 2 * h + k + 1 = 2 * h + (k + 1) by omega, sign_offset]
      push_cast
      ring
    have hc : combine h center =
        if (2 * h + k) % 2 = 0 then moment ((2 * h + k) / 2) else 0 := by
      have hm : (2 * h + k) % 2 = k % 2 := by omega
      have hh : (2 * h + k) / 2 = h + k / 2 := by omega
      unfold center
      rw [hm, hh]
      split_ifs with he
      · exact ih.e _ (by omega)
      · exact combine_zero h
    constructor
    · intro j hj
      by_cases he : j = k + 1
      · subst j
        simp only [statePrefix_succ, advance, append_new _ _ _ (prefix_lengths _ _).1]
        exact hd
      · have hold (i : Fin 6) (v : Poly) :
            ((statePrefix i k).D ++ [v])[j]! = (statePrefix i k).D[j]! :=
          append_keep _ _ j (by rw [(prefix_lengths i k).1]; omega)
        simp only [statePrefix_succ, advance, hold]
        exact ih.d j (by omega)
    · intro j hj
      by_cases he : j = k + 1
      · subst j
        simp only [statePrefix_succ, advance, append_new _ _ _ (prefix_lengths _ _).2.1]
        rw [combine_sub, hd, ih.u k le_rfl, show 2 * h + (k + 1) = 2 * h + k + 1 by omega,
          momentSum_succ]
      · have hold (i : Fin 6) (v : Poly) :
            ((statePrefix i k).U ++ [v])[j]! = (statePrefix i k).U[j]! :=
          append_keep _ _ j (by rw [(prefix_lengths i k).2.1]; omega)
        simp only [statePrefix_succ, advance, hold]
        exact ih.u j (by omega)
    · intro j hj
      by_cases he : j = k + 1
      · subst j
        simp only [statePrefix_succ, advance, append_new _ _ _ (prefix_lengths _ _).2.2.1]
        rw [combine_add, combine_scale, combine_mul, ih.e k le_rfl, combine_basis h 5 (by decide),
          show h + (k + 1) = h + k + 1 by omega, moment]
        simp [initialComponents, eval]
        ring
      · have hold (i : Fin 6) (v : Poly) :
            ((statePrefix i k).E ++ [v])[j]! = (statePrefix i k).E[j]! :=
          append_keep _ _ j (by rw [(prefix_lengths i k).2.2.1]; omega)
        simp only [statePrefix_succ, advance, hold]
        exact ih.e j (by omega)
    · intro j hj
      by_cases he : j = k + 2
      · subst j
        simp only [statePrefix_succ, advance, append_new _ _ _ (prefix_lengths _ _).2.2.2]
        rw [combine_add, hd, combine_scale, combine_add, combine_sub, combine_scale,
          combine_mul, eval_nPoly, ih.t k (by omega), ih.u k le_rfl, hc,
          show 2 * h + (k + 2) = (2 * h + k) + 2 by omega, dividedSum_add_two]
        push_cast
        simp only [← Nat.add_assoc]
        ring
      · have hold (i : Fin 6) (v : Poly) :
            ((statePrefix i k).T ++ [v])[j]! = (statePrefix i k).T[j]! :=
          append_keep _ _ j (by rw [(prefix_lengths i k).2.2.2]; omega)
        simp only [statePrefix_succ, advance, hold]
        exact ih.t j (by omega)

theorem state_eval_moment (h j : ℕ) (hj : j ≤ 19) :
    combine h (fun i => (state i).E[j]!) = moment (h + j) :=
  (statePrefix_tracks h 19).e j hj

theorem state_eval_dividedSum (h j : ℕ) (hj : j ≤ 20) :
    combine h (fun i => (state i).T[j]!) = dividedSum (2 * h + j) :=
  (statePrefix_tracks h 19).t j hj

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanFiniteRecurrence.lean =====
section
/-! The original order-eight operator annihilates the exact finite-sum model. -/

open scoped BigOperators

namespace KauersKoutschan

open KauersKoutschanCertificate

private theorem combine_foldl {α : Type} (h : ℕ) (xs : List α)
    (f : Fin 6 → Poly → α → Poly) (g : ℚ → α → ℚ)
    (step : ∀ p a, a ∈ xs → combine h (fun i => f i (p i) a) = g (combine h p) a)
    (p : Fin 6 → Poly) :
    combine h (fun i => xs.foldl (f i) (p i)) = xs.foldl g (combine h p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun p a ha => step p a (List.mem_cons_of_mem _ ha)),
      step p a List.mem_cons_self]

theorem foldl_range_add (f : ℕ → ℚ) (n : ℕ) (z : ℚ) :
    (List.range n).foldl (fun a j => a + f j) z =
      z + ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, add_assoc]

private theorem foldl_range_sub (f : ℕ → ℚ) (n : ℕ) (z : ℚ) :
    (List.range n).foldl (fun a j => a - f j) z =
      z - ∑ j ∈ Finset.range n, f j := by
  simp only [sub_eq_add_neg, foldl_range_add, Finset.sum_neg_distrib]

private theorem combine_mask (h s cutoff : ℕ) (S : Fin 6 → State)
    (stateE : ∀ j ≤ s, combine h (fun i => (S i).E[j]!) = moment (h + j))
    (stateT : combine h (fun i => (S i).T[s]!) = dividedSum (2 * h + s)) :
    combine h (fun i =>
      (List.range ((s + 1) / 2 - cutoff)).foldl (fun p r =>
        let k := cutoff + r
        sub p (scale (signed s / ((s - 2 * k : ℕ) : ℚ))
          (sub (S i).E[s - k]! (S i).E[k]!))) (S i).T[s]!) =
      dividedSum (2 * h + s) -
        ∑ r ∈ Finset.range ((s + 1) / 2 - cutoff),
          sign s * (moment (h + s - (cutoff + r)) - moment (h + (cutoff + r))) /
            ((s - 2 * (cutoff + r) : ℕ) : ℚ) := by
  let f (r : ℕ) := sign s * (moment (h + s - (cutoff + r)) - moment (h + (cutoff + r))) /
    ((s - 2 * (cutoff + r) : ℕ) : ℚ)
  have hstep (p : Fin 6 → Poly) (r : ℕ) (hr : r ∈ List.range ((s + 1) / 2 - cutoff)) :
      combine h (fun i =>
        let k := cutoff + r
        sub (p i) (scale (signed s / ((s - 2 * k : ℕ) : ℚ))
          (sub (S i).E[s - k]! (S i).E[k]!))) = combine h p - f r := by
    have hr' := List.mem_range.mp hr
    have hk : cutoff + r ≤ s := by omega
    simp only [combine_sub, combine_scale,
      stateE (s - (cutoff + r)) (by omega),
      stateE (cutoff + r) (by omega), signed_eq_sign, f,
      show h + (s - (cutoff + r)) = h + s - (cutoff + r) by omega]
    ring
  rw [combine_foldl h _ _ (fun a r => a - f r) hstep,
    foldl_range_sub, stateT]

/-- Evaluation of the six symbolic basis states gives the exact shifted sum. -/
theorem combine_count (h t : ℕ) (ht : t ≤ 18) :
    combine h (fun i => count (state i) t) = shiftedSumCount h t := by
  let g (mask : ℕ) :=
    let s := (cells t mask).1
    let cutoff := (cells t mask).2.toNat + 1
    dividedSum (2 * h + s) -
      ∑ r ∈ Finset.range ((s + 1) / 2 - cutoff),
        sign s * (moment (h + s - (cutoff + r)) - moment (h + (cutoff + r))) /
          ((s - 2 * (cutoff + r) : ℕ) : ℚ)
  have hstep (p : Fin 6 → Poly) (mask : ℕ) (_ : mask ∈ List.range 16) :
      combine h (fun i =>
        let s := (cells t mask).1
        let cutoff := (cells t mask).2.toNat + 1
        add (p i) ((List.range ((s + 1) / 2 - cutoff)).foldl (fun p r =>
          let k := cutoff + r
          sub p (scale (signed s / ((s - 2 * k : ℕ) : ℚ))
            (sub (state i).E[s - k]! (state i).E[k]!))) (state i).T[s]!)) =
        combine h p + g mask := by
    have hs : (cells t mask).1 ≤ 19 := by unfold cells; dsimp only; omega
    rw [combine_add, combine_mask h _ _ (fun i => state i)
      (fun j hj => state_eval_moment h j (by omega)) (state_eval_dividedSum h _ (by omega))]
  unfold count
  rw [combine_foldl h _ _ (fun a mask => a + g mask) hstep, foldl_range_add]
  simp [combine, eval, shiftedSumCount, g]

theorem finiteSumCount_orderEight_shift (h t : ℕ) (ht : t = 4 ∨ t = 5) :
    orderEight ((2 * h + t : ℕ) : ℚ) (fun j => finiteSumCount (2 * h + t + j)) = 0 := by
  have hcert := orderEight_linear_combination (h : ℚ) t ht (initialComponents h)
  have hn : ((2 * h + t : ℕ) : ℚ) = t + 2 * (h : ℚ) := by push_cast; ring
  rw [hn]
  refine Eq.trans ?_ hcert
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hc := combine_count h (t + j) (by omega)
  have hbase : 4 ≤ t + j := by omega
  have he : finiteSumCount (2 * h + t + j) = combine h (fun i => count (state i) (t + j)) := by
    rw [show 2 * h + t + j = 2 * h + (t + j) by omega,
      finiteSumCount_eq_shifted h (t + j) hbase, hc]
  exact congrArg (fun value => eval (t + 2 * (h : ℚ)) operatorCoeffs[j]! * value) he

/-- The exact finite sum in the paper's proof satisfies the published order-eight
operator at every natural index. Identification with permutations is separate. -/
theorem finiteSumCount_orderEight (n : ℕ) :
    orderEight n (fun j => finiteSumCount (n + j)) = 0 := by
  by_cases hn : 4 ≤ n
  · let h := (n - 4) / 2
    let t := 4 + (n - 4) % 2
    have ht : t = 4 ∨ t = 5 := by dsimp [t]; omega
    have hn' : n = 2 * h + t := by dsimp [h, t]; omega
    rw [hn']
    exact finiteSumCount_orderEight_shift h t ht
  · interval_cases n <;> decide +kernel

/-- Explicitly isolates the remaining identification of the finite sum with
the original permutation count. -/
theorem permutationCount_orderEight_of_count
    (hcount : ∀ n, (permutationCount n : ℚ) = finiteSumCount n) (n : ℕ) :
    orderEight n (fun j => (permutationCount (n + j) : ℚ)) = 0 := by
  have he : (fun j => (permutationCount (n + j) : ℚ)) = (fun j => finiteSumCount (n + j)) :=
    funext (fun j => hcount (n + j))
  exact (congrArg (orderEight n) he).trans (finiteSumCount_orderEight n)

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanConjecture.lean =====
section
/-! Kauers–Koutschan Conjecture 10 for the original permutation count. -/

open scoped BigOperators

namespace KauersKoutschan

open KauersKoutschanCertificate (orderEight cells)

/-- The original forbidden-rise count equals the exact sixteen-mask sum
used in the formalized recurrence. -/
theorem permutationCount_eq_finiteSumCount (n : ℕ) :
    (permutationCount n : ℚ) = finiteSumCount n := by
  have h : (permutationCount n : ℝ) = (finiteSumCount n : ℝ) := by
    rw [permutationCount_eq_column_coefficient, markedColumns_product_mask,
      map_sum, MvPolynomial.coeff_sum]
    let f (m : ℕ) :=
      (factorialMomentPair (maskWeight (rowLength n 0) (rowLength n 1) m)).coeff
        (twoDegree (rowLength n 0) (rowLength n 1))
    change (∑ m : Fin 16, f m) = (finiteSumCount n : ℝ)
    rw [Fin.sum_univ_eq_sum_range f 16, finiteSumCount, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact coeff_maskWeight n m
  exact_mod_cast h

/-- The published order-eight operator annihilates A189281 at every
natural index, including the empty permutation and all initial indices. -/
theorem conjecture10 (n : ℕ) :
    orderEight n (fun j => (permutationCount (n + j) : ℚ)) = 0 :=
  permutationCount_orderEight_of_count permutationCount_eq_finiteSumCount n

end KauersKoutschan
end

-- ===== from lean/Conjectures/KauersKoutschanSupplementEvaluation.lean =====
section
/-! Evaluate the archived order-thirteen factorization on scalar sequences. -/

open scoped BigOperators

namespace KauersKoutschanCertificate

private theorem eval_sub (x : ℚ) (p q : Poly) :
    eval x (sub p q) = eval x p - eval x q := by
  rw [sub, eval_add, eval_scale, neg_one_mul, sub_eq_add_neg]

private theorem eval_const (x c : ℚ) : eval x (constant c) = c := by
  simp [constant, eval]

private def zeilbergerB (n : ℚ) (a : ℕ → ℚ) (i : ℕ) : ℚ :=
  a (i + 3) + a (i + 2) +
    (1 / 2) * ((n + i + 4) * a (i + 1) + (n + i - 1) * a i)

private def zeilbergerC (n : ℚ) (b : ℕ → ℚ) (i : ℕ) : ℚ :=
  b (i + 4) + (1 / 2) * ((n + i + 4) * b (i + 2) - b (i + 1) + (1 - (n + i)) * b i)

/-- Mark van Hoeij's factorization of the order-thirteen operator in A189281. -/
def orderThirteen (n : ℚ) (a : ℕ → ℚ) : ℚ :=
  let c := zeilbergerC n (zeilbergerB n a)
  4 * c 6 - 4 * (n + 11) * c 5 - (8 * n + 75) * c 4 + (3 - n) * c 3 -
    2 * c 2 - (7 * n + 22) * c 1 - 4 * n * c 0

private def polyB (n : Poly) (a : List Poly) (i : ℕ) : Poly :=
  let k := add n (constant (i : Rat))
  add (add a[i+3]! a[i+2]!)
    (scale (1/2) (add (mul (add k [4]) a[i+1]!) (mul (sub k [1]) a[i]!)))

private def polyC (n : Poly) (b : List Poly) (i : ℕ) : Poly :=
  let k := add n (constant (i : Rat))
  add b[i+4]! (scale (1/2) (add (sub (mul (add k [4]) b[i+2]!) b[i+1]!) (mul (sub [1] k) b[i]!)))

private theorem polyB_eval (x : ℚ) (n : Poly) (a : List Poly) (i : ℕ) :
    eval x (polyB n a i) = zeilbergerB (eval x n) (fun j => eval x a[j]!) i := by
  simp [polyB, zeilbergerB, eval_sub, eval_add, eval_mul, eval_scale, eval_const, eval]

private theorem polyC_eval (x : ℚ) (n : Poly) (b : List Poly) (i : ℕ) :
    eval x (polyC n b i) = zeilbergerC (eval x n) (fun j => eval x b[j]!) i := by
  simp [polyC, zeilbergerC, eval_sub, eval_add, eval_mul, eval_scale, eval_const, eval]

private theorem get_map_range {α : Type} [Inhabited α] (f : ℕ → α) (i k : ℕ) (h : i < k) :
    ((List.range k).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_map, List.getElem_range]

/-- Horner evaluation commutes with the full factorized operator. -/
theorem eval_zeilbergerResidual (x : ℚ) (n : Poly) (a : List Poly) :
    eval x (zeilbergerResidual n a) =
      orderThirteen (eval x n) (fun j => eval x a[j]!) := by
  let b := (List.range 11).map (polyB n a)
  let cc := (List.range 7).map (polyC n b)
  have hb (i : ℕ) (hi : i < 11) :
      eval x b[i]! = zeilbergerB (eval x n) (fun j => eval x a[j]!) i := by
    rw [show b[i]! = polyB n a i from get_map_range _ _ _ hi, polyB_eval]
  have hc (i : ℕ) (hi : i < 7) :
      eval x cc[i]! = zeilbergerC (eval x n) (zeilbergerB (eval x n) (fun j => eval x a[j]!)) i := by
    rw [show cc[i]! = polyC n b i from get_map_range _ _ _ hi, polyC_eval, zeilbergerC, zeilbergerC]
    simp only [hb (i + 4) (by omega), hb (i + 2) (by omega), hb (i + 1) (by omega), hb i (by omega)]
  change eval x
    (sub (sub (sub (add (sub (sub (scale 4 cc[6]!) (scale 4 (mul (add n [11]) cc[5]!)))
        (mul (add (scale 8 n) [75]) cc[4]!)) (mul (sub [3] n) cc[3]!))
        (scale 2 cc[2]!)) (mul (add (scale 7 n) [22]) cc[1]!)) (scale 4 (mul n cc[0]!))) = _
  simp only [eval_add, eval_sub, eval_mul, eval_scale, hc 0 (by decide), hc 1 (by decide),
    hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), orderThirteen]
  norm_num [eval]
  ring

private theorem zeilbergerB_sum {ι : Type*} [Fintype ι] (n : ℚ)
    (w : ι → ℚ) (a : ι → ℕ → ℚ) (i : ℕ) :
    zeilbergerB n (fun k => ∑ j, w j * a j k) i = ∑ j, w j * zeilbergerB n (a j) i := by
  simp only [zeilbergerB, mul_add, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem zeilbergerC_sum {ι : Type*} [Fintype ι] (n : ℚ)
    (w : ι → ℚ) (a : ι → ℕ → ℚ) (i : ℕ) :
    zeilbergerC n (fun k => ∑ j, w j * a j k) i = ∑ j, w j * zeilbergerC n (a j) i := by
  simp only [zeilbergerC, mul_add, mul_sub, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem orderThirteen_sum {ι : Type*} [Fintype ι] (n : ℚ)
    (w : ι → ℚ) (a : ι → ℕ → ℚ) :
    orderThirteen n (fun k => ∑ j, w j * a j k) = ∑ j, w j * orderThirteen n (a j) := by
  unfold orderThirteen
  have hb : zeilbergerB n (fun k => ∑ j, w j * a j k) =
      (fun k => ∑ j, w j * zeilbergerB n (a j) k) :=
    funext (zeilbergerB_sum n w a)
  rw [hb]
  simp only [zeilbergerC_sum, mul_add, mul_sub, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem orderThirteen_congr (n : ℚ) (a b : ℕ → ℚ)
    (h : ∀ j < 14, a j = b j) : orderThirteen n a = orderThirteen n b := by
  unfold orderThirteen zeilbergerC zeilbergerB
  norm_num
  simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide)]

private theorem eval_zeroPoly (x : ℚ) (p : Poly) (h : zeroPoly p = true) :
    eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have hcs : c = 0 ∧ zeroPoly cs = true := by
      simpa only [zeroPoly, List.all_cons, Bool.and_eq_true, beq_iff_eq] using h
    simp [eval, hcs.1, ih hcs.2]

theorem orderThirteen_basis (x : ℚ) (t i : ℕ) (ht : t = 4 ∨ t = 5) (hi : i < 6) :
    orderThirteen (t + 2 * x) (fun j => eval x (count (state i) (t + j))) = 0 := by
  let f (j : ℕ) := count (state i) (t + j)
  let a := (List.range 14).map f
  have hall : (List.range 6).all (zeilbergerCheck t) = true := by
    rcases ht with rfl | rfl
    · exact zeilberger_even
    · exact zeilberger_odd
  have hzero : zeroPoly (zeilbergerResidual (nPoly t) a) = true :=
    List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  have hv := eval_zeroPoly x _ hzero
  rw [eval_zeilbergerResidual, eval_nPoly] at hv
  have hfun : orderThirteen (t + 2 * x) (fun j => eval x (f j)) =
      orderThirteen (t + 2 * x) (fun j => eval x a[j]!) := by
    apply orderThirteen_congr
    intro j hj
    rw [show a[j]! = f j from get_map_range f j 14 hj]
  exact hfun.trans hv

theorem orderThirteen_linear_combination (x : ℚ) (t : ℕ) (ht : t = 4 ∨ t = 5)
    (w : Fin 6 → ℚ) :
    orderThirteen (t + 2 * x)
      (fun j => ∑ i : Fin 6, w i * eval x (count (state i) (t + j))) = 0 := by
  rw [orderThirteen_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [orderThirteen_basis x t i ht i.isLt, mul_zero]

theorem orderThirteen_directCount_initial (n : ℕ) (hn : n < 4) :
    orderThirteen n (fun j => directCount (n + j)) = 0 := by
  let f (j : ℕ) := constant (directCount (n + j))
  let a := (List.range 14).map f
  have hzero : zeroPoly (zeilbergerResidual (constant (n : ℚ)) a) = true :=
    List.all_eq_true.mp zeilberger_initial n (List.mem_range.mpr hn)
  have hv := eval_zeroPoly 0 _ hzero
  rw [eval_zeilbergerResidual, eval_const] at hv
  refine (orderThirteen_congr _ _ _ ?_).trans hv
  intro j hj
  rw [show a[j]! = f j from get_map_range f j 14 hj]
  simp [f, eval_const]

end KauersKoutschanCertificate
end

-- ===== from lean/Conjectures/KauersKoutschanSupplement.lean =====
section
/-! The separate Spahn–Zeilberger order-thirteen recurrence for A189281. -/

open scoped BigOperators

namespace KauersKoutschan

open KauersKoutschanCertificate

private def derangementPrefix (t : ℕ) : List ℚ :=
  (List.range t).foldl
    (fun ds k => ds ++ [(k + 1 : ℕ) * ds[k]! + signed (k + 1)]) [1]

private theorem derangementPrefix_succ (t : ℕ) :
    derangementPrefix (t + 1) =
      derangementPrefix t ++ [(t + 1 : ℕ) * (derangementPrefix t)[t]! + signed (t + 1)] := by
  simp only [derangementPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem derangementPrefix_length (t : ℕ) : (derangementPrefix t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [derangementPrefix_succ, ih]

private theorem derangementPrefix_get (t j : ℕ) (hj : j ≤ t) :
    (derangementPrefix t)[j]! = derangement j := by
  induction t generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    norm_num [derangementPrefix, derangement, sign, moment]
  | succ t ih =>
    let x : ℚ := (t + 1 : ℕ) * (derangementPrefix t)[t]! + signed (t + 1)
    let ds := derangementPrefix t
    have hl : ds.length = t + 1 := derangementPrefix_length t
    rw [derangementPrefix_succ]
    change (ds ++ [x])[j]! = _
    by_cases h : j ≤ t
    · rw [getElem!_pos _ _ (by simp [hl]; omega), List.getElem_append_left (by omega),
        ← getElem!_pos ds j (by omega)]
      exact ih j h
    · have h' : j = t + 1 := by omega
      subst j
      rw [getElem!_pos _ _ (by simp [hl]), List.getElem_append_right (by omega)]
      simp only [hl, Nat.sub_self, List.getElem_cons_zero, x, ih t le_rfl,
        signed_eq_sign, derangement_succ, Nat.cast_add, Nat.cast_one]

private theorem mask_cutoff_bounds (n mask j : ℕ) (hj : j ≤ (cells n mask).2.toNat) :
    j ≤ (cells n mask).1 - j ∧ (cells n mask).1 ≤ n + 1 := by
  unfold cells at *
  simp only [Int.ofNat_eq_natCast] at *
  omega

private theorem directCount_eq_finiteSumCount (n : ℕ) : directCount n = finiteSumCount n := by
  let f (mask : ℕ) :=
    if (cells n mask).2 < 0 then 0 else
      ∑ j ∈ Finset.range ((cells n mask).2.toNat + 1), dividedDifference ((cells n mask).1 - j) j
  unfold directCount
  change _ = ∑ mask ∈ Finset.range 16, f mask
  rw [← zero_add (∑ mask ∈ Finset.range 16, f mask), ← foldl_range_add]
  dsimp only
  congr 1
  funext acc mask
  dsimp only [f]
  rw [add_ite, add_zero]
  split
  · rfl
  · congr 1
    rw [foldl_range_add, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have ⟨hjk, hm⟩ := mask_cutoff_bounds n mask j (by omega)
    change (_ * (derangementPrefix (n + 1))[_]! -
      _ * (derangementPrefix (n + 1))[j]!) / _ = _
    rw [derangementPrefix_get _ _ (by omega), derangementPrefix_get _ _ (by omega), dividedDifference]
    rw [signed_eq_sign, signed_eq_sign, Nat.cast_sub hjk]

private theorem finiteSumCount_orderThirteen_shift (h t : ℕ) (ht : t = 4 ∨ t = 5) :
    orderThirteen ((2 * h + t : ℕ) : ℚ) (fun j => finiteSumCount (2 * h + t + j)) = 0 := by
  have hn : ((2 * h + t : ℕ) : ℚ) = t + 2 * (h : ℚ) := by push_cast; ring
  rw [hn]
  refine (orderThirteen_congr _ _ _ ?_).trans
    (orderThirteen_linear_combination (h : ℚ) t ht (initialComponents h))
  intro j hj
  rw [show 2 * h + t + j = 2 * h + (t + j) by omega,
    finiteSumCount_eq_shifted h (t + j) (by omega), ← combine_count h (t + j) (by omega)]
  rfl

theorem finiteSumCount_orderThirteen (n : ℕ) :
    orderThirteen n (fun j => finiteSumCount (n + j)) = 0 := by
  by_cases hn : 4 ≤ n
  · let h := (n - 4) / 2
    let t := 4 + (n - 4) % 2
    have ht : t = 4 ∨ t = 5 := by dsimp [t]; omega
    have hn' : n = 2 * h + t := by dsimp [h, t]; omega
    rw [hn']
    exact finiteSumCount_orderThirteen_shift h t ht
  · simpa only [directCount_eq_finiteSumCount] using orderThirteen_directCount_initial n (by omega)

/-- The alternate published recurrence annihilates the actual A189281 permutation count. -/
theorem permutationCount_orderThirteen (n : ℕ) :
    orderThirteen n (fun j => (permutationCount (n + j) : ℚ)) = 0 := by
  simpa only [permutationCount_eq_finiteSumCount] using finiteSumCount_orderThirteen n

end KauersKoutschan
end

namespace KauersKoutschanBridge
open KauersKoutschan KauersKoutschanCertificate

lemma count_eq (n : ℕ) : Prove2MeKauersKoutschan.count n = permutationCount n := by
  classical
  unfold Prove2MeKauersKoutschan.count permutationCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Prove2MeKauersKoutschan.Allowed avoidsStepTwo
  constructor
  · intro h i
    exact h (lower i) (upper i) rfl
  · intro h i j hij
    have hi : i.val < n - 2 := by have := j.isLt; omega
    have := h ⟨i.val, hi⟩
    have hl : lower (⟨i.val, hi⟩ : Fin (n - 2)) = i := Fin.ext rfl
    have hu : upper (⟨i.val, hi⟩ : Fin (n - 2)) = j := Fin.ext (by simp [upper, hij])
    rw [hl, hu] at this
    exact this

lemma b_eq (n i : ℕ) :
    zeilbergerB (n : ℚ) (fun j => (permutationCount (n + j) : ℚ)) i =
      Prove2MeKauersKoutschan.b (n + i) := by
  unfold zeilbergerB Prove2MeKauersKoutschan.b
  simp only [count_eq, ← add_assoc]
  push_cast
  ring

lemma c_eq (n i : ℕ) :
    zeilbergerC (n : ℚ) (fun j => Prove2MeKauersKoutschan.b (n + j)) i =
      Prove2MeKauersKoutschan.c (n + i) := by
  unfold zeilbergerC Prove2MeKauersKoutschan.c
  simp only [← add_assoc]
  push_cast
  ring

end KauersKoutschanBridge

open Prove2MeKauersKoutschan

open scoped BigOperators

theorem solution (n : ℕ) :
    let x := (n : ℚ)
    4*c (n+6)-4*(x+11)*c (n+5)-(8*x+75)*c (n+4)+(3-x)*c (n+3)
      -2*c (n+2)-(7*x+22)*c (n+1)-4*x*c n=0 := by
  intro x
  have h := KauersKoutschan.permutationCount_orderThirteen n
  unfold KauersKoutschanCertificate.orderThirteen at h
  have hb : KauersKoutschanCertificate.zeilbergerB (n : ℚ) (fun j => (KauersKoutschan.permutationCount (n + j) : ℚ)) =
      fun i => b (n + i) := funext (KauersKoutschanBridge.b_eq n)
  simp only [hb, KauersKoutschanBridge.c_eq] at h
  simpa [x] using h
