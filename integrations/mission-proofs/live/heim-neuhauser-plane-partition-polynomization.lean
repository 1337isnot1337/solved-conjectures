import Mathlib
import Definitions.Def_Prove2MePlanePartitionRoots

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
57 modules lean/Conjectures/HeimNeuhauserPlanePartition*.lean in the import closure of
HeimNeuhauserPlanePartitionTheorems.lean, curated by OpenAI Codex and Cinna Davis (discovery and
review: issue #389). The conjecture is Conjecture 1 of B. Heim and M. Neuhauser, "Polynomization of
Sun's conjecture", Ramanujan J. (2026); the propagation route from the Turan inequality is the one
suggested there, and the Turan inequality is the repository's proof of the Heim-Neuhauser-Troger
plane-partition Turan conjecture. Used under the MIT License:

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

Changes for Prove2Me: imports removed and each module wrapped in a `section`;
`set_option autoImplicit false`, and `set_option Elab.async false` (declarations are checked one
after another, which keeps the peak memory of the certificate checks low). Backports for Mathlib
0df444a: `PowerSeries.derivative` takes the ring explicitly (`derivative ℝ`); the closed forms of
the sums of k^2 r^k, k^3 r^k and k^4 r^k, which the source takes from newer Mathlib
(`tsum_sq_mul_geometric_of_norm_lt_one`, `tsum_pow_mul_geometric_of_norm_lt_one`), are proved
here before the first module from `hasSum_choose_mul_geometric_of_norm_lt_one`; several
`convert h using 1` steps on `HasDerivAt` are written as `h.congr_deriv`; in `cell_real` the two
`le_of_mul_le_mul_left` steps use `refine` first and `convert` closes its goals with
`first | ring | rfl | ...`; in `tailParameters_of_cell` one `calc` step is written out.
The certificate data and checks were restructured (metaprogramming is not accepted, and for the
verification time limit); every certificate statement is unchanged. HeimNeuhauserPlanePartitionData
no longer emits `massData`/`packedData` with an `elab`: `massAt` and `packedAt` are defined as the
values `genVal 2 n` and `genVal (1 + 2^4096) n` of the same recurrence, evaluated by `hornerRev`
with the divisor square sums read from a packed table `dssPack` (checked against
`divisorSquareSum`); `genVal_succ` proves the recurrence. The modules
HeimNeuhauserPlanePartitionIndices000To031 ... Indices240To250 (868 kernel evaluations of
`IndexCertificate n`) are left out; `allCertificates` in HeimNeuhauserPlanePartitionFinite now uses
`allCertificates'` from a new section: the sign certificates are checked by a Boolean walk
`signWalk` in six `decide +kernel` evaluations, comparing base-2^4096 digits with guard bits
(`guard_digits`, `compareDigits_of_digits`). The moment and tail cells are checked through
`momentNumF` (same divisor table, `Nat.pow`) with `MomentCell_of_F` and `TailCell_of_F`. The new
sections are marked "New for Prove2Me".
New: the namespace `PlaneBridge` and the final theorem
`solution`: they prove that the platform's recursive `coefficient` equals `planePartition` (by
the repository's `planePartition_recurrence`) and that `RootDecrease` gives the comparison of real
roots. The file imports `Mathlib` and the platform definitions only.
-/

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
open Finset

theorem pp_cast_choose (n k : ℕ) :
    (((n + k).choose k : ℕ) : ℝ) = ((n + k).factorial : ℝ) / ((n.factorial : ℝ) * (k.factorial : ℝ)) := by
  rw [← Nat.choose_symm_add, Nat.cast_add_choose]

/-- Backport: the sum of `n^2 r^n` (newer Mathlib's `tsum_sq_mul_geometric_of_norm_lt_one`). -/
theorem tsum_sq_mul_geometric_of_norm_lt_one {r : ℝ} (hn : ‖r‖ < 1) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n = r * (1 + r) / (1 - r) ^ 3 := by
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left 2
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left 3
  have h0 := hasSum_choose_mul_geometric_of_norm_lt_one 0 hn
  have hs := (h2.sub h1).add h0
  have he : (fun n : ℕ => 2 * ((((n + 2).choose 2 : ℕ) : ℝ) * r ^ n) -
      3 * ((((n + 1).choose 1 : ℕ) : ℝ) * r ^ n) + (((n + 0).choose 0 : ℕ) : ℝ) * r ^ n) =
      fun n : ℕ => (n : ℝ) ^ 2 * r ^ n := by
    funext n
    rw [pp_cast_choose n 2, pp_cast_choose n 1, pp_cast_choose n 0]
    simp only [Nat.factorial_succ, Nat.factorial_zero, add_zero]
    push_cast
    field_simp
    ring
  rw [he] at hs
  rw [hs.tsum_eq]
  have hr : r < 1 := (abs_lt.mp (by rwa [Real.norm_eq_abs] at hn)).2
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp
  ring

theorem pp_geometric_pow3 {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 3 * r ^ k = r * (1 + 4*r + r^2) / (1-r)^4 := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h3 := (hasSum_choose_mul_geometric_of_norm_lt_one 3 hn).mul_left 6
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left 12
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left 7
  have h0 := hasSum_choose_mul_geometric_of_norm_lt_one 0 hn
  have hs := ((h3.sub h2).add h1).sub h0
  have he : (fun n : ℕ => 6 * ((((n + 3).choose 3 : ℕ) : ℝ) * r ^ n) -
      12 * ((((n + 2).choose 2 : ℕ) : ℝ) * r ^ n) + 7 * ((((n + 1).choose 1 : ℕ) : ℝ) * r ^ n) -
      (((n + 0).choose 0 : ℕ) : ℝ) * r ^ n) = fun n : ℕ => (n : ℝ) ^ 3 * r ^ n := by
    funext n
    rw [pp_cast_choose n 3, pp_cast_choose n 2, pp_cast_choose n 1, pp_cast_choose n 0]
    simp only [Nat.factorial_succ, Nat.factorial_zero, add_zero]
    push_cast
    field_simp
    ring
  rw [he] at hs
  rw [hs.tsum_eq]
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp
  ring

theorem pp_geometric_pow4 {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 4 * r ^ k = r * (1 + 11*r + 11*r^2 + r^3) / (1-r)^5 := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h4 := (hasSum_choose_mul_geometric_of_norm_lt_one 4 hn).mul_left 24
  have h3 := (hasSum_choose_mul_geometric_of_norm_lt_one 3 hn).mul_left 60
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left 50
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left 15
  have h0 := hasSum_choose_mul_geometric_of_norm_lt_one 0 hn
  have hs := (((h4.sub h3).add h2).sub h1).add h0
  have he : (fun n : ℕ => 24 * ((((n + 4).choose 4 : ℕ) : ℝ) * r ^ n) -
      60 * ((((n + 3).choose 3 : ℕ) : ℝ) * r ^ n) + 50 * ((((n + 2).choose 2 : ℕ) : ℝ) * r ^ n) -
      15 * ((((n + 1).choose 1 : ℕ) : ℝ) * r ^ n) + (((n + 0).choose 0 : ℕ) : ℝ) * r ^ n) =
      fun n : ℕ => (n : ℝ) ^ 4 * r ^ n := by
    funext n
    rw [pp_cast_choose n 4, pp_cast_choose n 3, pp_cast_choose n 2, pp_cast_choose n 1,
      pp_cast_choose n 0]
    simp only [Nat.factorial_succ, Nat.factorial_zero, add_zero]
    push_cast
    field_simp
    ring
  rw [he] at hs
  rw [hs.tsum_eq]
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp
  ring
end

set_option autoImplicit false
set_option Elab.async false

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartition.lean =====
section
/-! Plane-partition coefficients with the divisor-square weight of Heim, Neuhauser and Tröger. -/

namespace PlanePartition

open Finset PowerSeries
open scoped PowerSeries

/-- The divisor-square weight. -/
def divisorSquareSum (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d ^ 2

theorem divisorSquareSum_eq_sigma_two (n : ℕ) : divisorSquareSum n = ArithmeticFunction.sigma 2 n :=
  ArithmeticFunction.sigma_apply.symm

@[simp] theorem divisorSquareSum_one : divisorSquareSum 1 = 1 := by
  simp [divisorSquareSum_eq_sigma_two, ArithmeticFunction.sigma_one]

/-- The exponent x times the divisor-square power series. -/
noncomputable def exponentSeries (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else x * (divisorSquareSum n : ℝ) / n)

private theorem exponentSeries_hasSubst (x : ℝ) : PowerSeries.HasSubst (exponentSeries x) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [exponentSeries])

/-- The original plane-partition coefficient. -/
noncomputable def planePartition (x : ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (exponentSeries x))

theorem planePartition_zero (x : ℝ) : planePartition x 0 = 1 := by
  rw [planePartition, coeff_subst' (exponentSeries_hasSubst x)]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro n hn
    simp [coeff_zero_eq_constantCoeff, exponentSeries, zero_pow hn]

private theorem exponentSeries_derivative_coeff (x : ℝ) (n : ℕ) :
    coeff n (derivative ℝ (exponentSeries x)) = x * (divisorSquareSum (n + 1) : ℝ) := by
  rw [coeff_derivative]
  simp only [exponentSeries, coeff_mk, Nat.add_one_ne_zero, ite_false]
  simp only [Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (show (n : ℝ) + 1 ≠ 0 by positivity)

/-- Formal differentiation gives the defining recurrence for the plane-partition polynomials. -/
theorem planePartition_recurrence (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * planePartition x (n + 1) =
      x * ∑ k ∈ range (n + 1), (divisorSquareSum (k + 1) : ℝ) * planePartition x (n - k) := by
  let F := (PowerSeries.exp ℝ).subst (exponentSeries x)
  have hd : derivative ℝ F = derivative ℝ (exponentSeries x) * F := by
    dsimp [F]
    rw [derivative_subst (exponentSeries_hasSubst x), derivative_exp, mul_comm]
  have hc := congrArg (coeff n) hd
  rw [coeff_derivative, coeff_mul] at hc
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (derivative ℝ (exponentSeries x)) * coeff j F)] at hc
  simp_rw [exponentSeries_derivative_coeff, mul_assoc, ← Finset.mul_sum] at hc
  rw [mul_comm]
  simpa only [Nat.cast_add, Nat.cast_one, planePartition, F] using hc

theorem planePartition_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < planePartition x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [planePartition_zero]
    | succ n =>
      have hn (k : ℕ) : 0 ≤ (divisorSquareSum (k + 1) : ℝ) * planePartition x (n - k) :=
        mul_nonneg (Nat.cast_nonneg _) (ih _ (by omega)).le
      have hsum : 0 < ∑ k ∈ range (n + 1), (divisorSquareSum (k + 1) : ℝ) * planePartition x (n - k) :=
        (show 0 < (divisorSquareSum (0 + 1) : ℝ) * planePartition x (n - 0) by
          simpa using ih n (Nat.lt_succ_self n)).trans_le
          (single_le_sum (fun k _ => hn k) (by simp))
      have he := planePartition_recurrence x n
      have hp : 0 < ((n + 1 : ℕ) : ℝ) * planePartition x (n + 1) :=
        he.symm ▸ mul_pos hx hsum
      by_contra! hn
      exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)

/-- The power inequality stated in the plane-partition root conjecture. -/
def RootDecrease (x : ℝ) (n : ℕ) : Prop :=
  planePartition x (n + 1) ^ n < planePartition x n ^ (n + 1)

/-- Log-concavity at the middle index of three consecutive terms. -/
def TuranAt (x : ℝ) (n : ℕ) : Prop :=
  planePartition x (n - 1) * planePartition x (n + 1) ≤ planePartition x n ^ 2

/-- The endpoint at five for the first pair is exact. -/
theorem rootDecrease_one_iff (x : ℝ) (hx : 0 < x) : RootDecrease x 1 ↔ 5 < x := by
  have h₁ := planePartition_recurrence x 0
  have h₂ := planePartition_recurrence x 1
  have hs : divisorSquareSum 2 = 5 := by decide +kernel
  norm_num [Finset.sum_range_succ, planePartition_zero, hs] at h₁ h₂
  unfold RootDecrease
  norm_num only [Nat.reduceAdd, pow_one]
  rw [h₁] at h₂ ⊢
  constructor
  · intro h
    by_contra! h'
    nlinarith only [h, h₂, mul_nonneg hx.le (sub_nonneg.mpr h')]
  · intro h
    nlinarith only [h₂, mul_pos hx (sub_pos.mpr h)]

theorem rootDecrease_succ {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hroot : RootDecrease x n) (ht : TuranAt x (n + 1)) :
    RootDecrease x (n + 1) := by
  let p := planePartition x n
  let q := planePartition x (n + 1)
  let r := planePartition x (n + 2)
  have hp : 0 < p := planePartition_pos hx n
  have hq : 0 < q := planePartition_pos hx (n + 1)
  have hr : 0 < r := planePartition_pos hx (n + 2)
  have ha : (n : ℝ) * Real.log q < ((n : ℝ) + 1) * Real.log p := by
    have h := Real.log_lt_log (pow_pos hq n) hroot
    simpa only [RootDecrease, p, q, Real.log_pow, Nat.cast_add, Nat.cast_one] using h
  have hb : Real.log p + Real.log r ≤ 2 * Real.log q := by
    change p * r ≤ q ^ 2 at ht
    have h := Real.log_le_log (mul_pos hp hr) ht
    simpa [Real.log_mul hp.ne' hr.ne', Real.log_pow] using h
  have hc : ((n : ℝ) + 1) * Real.log r < ((n : ℝ) + 2) * Real.log q := by
    nlinarith only [ha, mul_le_mul_of_nonneg_left hb (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply (Real.log_lt_log_iff (pow_pos hr _) (pow_pos hq _)).mp
  simpa [p, q, r, Real.log_pow, Nat.cast_add, add_assoc] using hc

theorem rootDecrease_of_logConcave {x : ℝ} (hx : 0 < x) {b : ℕ}
    (hbase : RootDecrease x b) (ht : ∀ n, b < n → TuranAt x n) :
    ∀ n, b ≤ n → RootDecrease x n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih => exact rootDecrease_succ hx ih (ht _ (Nat.lt_succ_of_le hn))

end PlanePartition
end

-- ===== from lean/Conjectures/OrdinaryDarcais.lean =====
section
/-! The literal sigma-one D’Arcais series and the root-inequality propagation. -/

namespace OrdinaryDarcais

open Finset PowerSeries
open scoped PowerSeries

/-- The ordinary divisor-sum weight. -/
def divisorSum (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

theorem divisorSum_eq_sigma_one (n : ℕ) : divisorSum n = ArithmeticFunction.sigma 1 n :=
  (ArithmeticFunction.sigma_one_apply n).symm

@[simp] theorem divisorSum_one : divisorSum 1 = 1 := by
  simp [divisorSum_eq_sigma_one, ArithmeticFunction.sigma_one]

/-- The exponent x times the ordinary divisor-sum power series. -/
noncomputable def exponentSeries (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else x * (divisorSum n : ℝ) / n)

private theorem exponentSeries_hasSubst (x : ℝ) : PowerSeries.HasSubst (exponentSeries x) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [exponentSeries])

/-- The original ordinary D’Arcais coefficient. -/
noncomputable def darcais (x : ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (exponentSeries x))

theorem darcais_zero (x : ℝ) : darcais x 0 = 1 := by
  rw [darcais, coeff_subst' (exponentSeries_hasSubst x)]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro n hn
    simp [coeff_zero_eq_constantCoeff, exponentSeries, zero_pow hn]

private theorem exponentSeries_derivative_coeff (x : ℝ) (n : ℕ) :
    coeff n (derivative ℝ (exponentSeries x)) = x * (divisorSum (n + 1) : ℝ) := by
  rw [coeff_derivative]
  simp only [exponentSeries, coeff_mk, Nat.add_one_ne_zero, ite_false]
  simp only [Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (show (n : ℝ) + 1 ≠ 0 by positivity)

/-- Formal differentiation yields the ordinary D’Arcais recurrence. -/
theorem darcais_recurrence (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * darcais x (n + 1) =
      x * ∑ k ∈ range (n + 1), (divisorSum (k + 1) : ℝ) * darcais x (n - k) := by
  let F := (PowerSeries.exp ℝ).subst (exponentSeries x)
  have hd : derivative ℝ F = derivative ℝ (exponentSeries x) * F := by
    dsimp [F]
    rw [derivative_subst (exponentSeries_hasSubst x), derivative_exp, mul_comm]
  have hc := congrArg (coeff n) hd
  rw [coeff_derivative, coeff_mul] at hc
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (derivative ℝ (exponentSeries x)) * coeff j F)] at hc
  simp_rw [exponentSeries_derivative_coeff, mul_assoc, ← Finset.mul_sum] at hc
  rw [mul_comm]
  simpa only [Nat.cast_add, Nat.cast_one, darcais, F] using hc

theorem darcais_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < darcais x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [darcais_zero]
    | succ n =>
      have hn (k : ℕ) : 0 ≤ (divisorSum (k + 1) : ℝ) * darcais x (n - k) :=
        mul_nonneg (Nat.cast_nonneg _) (ih _ (by omega)).le
      have hsum : 0 < ∑ k ∈ range (n + 1), (divisorSum (k + 1) : ℝ) * darcais x (n - k) :=
        (show 0 < (divisorSum (0 + 1) : ℝ) * darcais x (n - 0) by
          simpa using ih n (Nat.lt_succ_self n)).trans_le
          (single_le_sum (fun k _ => hn k) (by simp))
      have he := darcais_recurrence x n
      have hp : 0 < ((n + 1 : ℕ) : ℝ) * darcais x (n + 1) :=
        he.symm ▸ mul_pos hx hsum
      by_contra! hn
      exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)

/-- The power inequality stated in the ordinary root conjecture. -/
def RootDecrease (x : ℝ) (n : ℕ) : Prop :=
  darcais x (n + 1) ^ n < darcais x n ^ (n + 1)

/-- Log-concavity at the middle index of three consecutive terms. -/
def TuranAt (x : ℝ) (n : ℕ) : Prop :=
  darcais x (n - 1) * darcais x (n + 1) ≤ darcais x n ^ 2

/-- A positive centered difference of the geometrically tilted coefficients
implies the strict Turán inequality after canceling the tilt. -/
theorem strictTuran_of_tilted_center {x r c : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (h : (c * r ^ (n - 1) * darcais x (n - 1) + c * r ^ (n + 1) * darcais x (n + 1)) / 2 <
      c * r ^ n * darcais x n) :
    darcais x (n - 1) * darcais x (n + 1) < darcais x n ^ 2 := by
  let a := c * r ^ (n - 1) * darcais x (n - 1)
  let b := c * r ^ n * darcais x n
  let d := c * r ^ (n + 1) * darcais x (n + 1)
  have ha : 0 < a := mul_pos (mul_pos hc (pow_pos hr _)) (darcais_pos hx _)
  have hd : 0 < d := mul_pos (mul_pos hc (pow_pos hr _)) (darcais_pos hx _)
  change (a + d) / 2 < b at h
  have hap : 0 ≤ (a + d) / 2 := by positivity
  have hprod : a * d < b ^ 2 := by
    have hmean : a * d ≤ ((a + d) / 2) ^ 2 := by nlinarith [sq_nonneg (a - d)]
    exact hmean.trans_lt (pow_lt_pow_left₀ h hap (by decide))
  have hp : r ^ (n - 1) * r ^ (n + 1) = r ^ n * r ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h₁ : a * d = (c * r ^ n) ^ 2 * (darcais x (n - 1) * darcais x (n + 1)) := by
    calc
      _ = c ^ 2 * (r ^ (n - 1) * r ^ (n + 1)) * (darcais x (n - 1) * darcais x (n + 1)) := by
        dsimp [a, d]; ring
      _ = _ := by rw [hp]; ring
  rw [h₁, show b ^ 2 = (c * r ^ n) ^ 2 * darcais x n ^ 2 by simp [b, mul_pow]] at hprod
  exact (mul_lt_mul_iff_right₀ (by positivity)).mp hprod

/-- A strict root comparison propagates across a log-concavity step. -/
theorem rootDecrease_succ {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hroot : RootDecrease x n) (ht : TuranAt x (n + 1)) :
    RootDecrease x (n + 1) := by
  let p := darcais x n
  let q := darcais x (n + 1)
  let r := darcais x (n + 2)
  have hp : 0 < p := darcais_pos hx n
  have hq : 0 < q := darcais_pos hx (n + 1)
  have hr : 0 < r := darcais_pos hx (n + 2)
  have ha : (n : ℝ) * Real.log q < ((n : ℝ) + 1) * Real.log p := by
    have h := Real.log_lt_log (pow_pos hq n) hroot
    simpa only [RootDecrease, p, q, Real.log_pow, Nat.cast_add, Nat.cast_one] using h
  have hb : Real.log p + Real.log r ≤ 2 * Real.log q := by
    change p * r ≤ q ^ 2 at ht
    have h := Real.log_le_log (mul_pos hp hr) ht
    simpa [Real.log_mul hp.ne' hr.ne', Real.log_pow] using h
  have hc : ((n : ℝ) + 1) * Real.log r < ((n : ℝ) + 2) * Real.log q := by
    nlinarith only [ha, mul_le_mul_of_nonneg_left hb (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply (Real.log_lt_log_iff (pow_pos hr _) (pow_pos hq _)).mp
  simpa [p, q, r, Real.log_pow, Nat.cast_add, add_assoc] using hc

theorem rootDecrease_of_logConcave {x : ℝ} (hx : 0 < x) {b : ℕ}
    (hbase : RootDecrease x b) (ht : ∀ n, b < n → TuranAt x n) :
    ∀ n, b ≤ n → RootDecrease x n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih => exact rootDecrease_succ hx ih (ht _ (Nat.lt_succ_of_le hn))

end OrdinaryDarcais
end

-- ===== from lean/Conjectures/OrdinaryDarcaisPacked.lean =====
section
/-! Exact coefficientwise comparison by base digits, with an explicit no-carry bound. -/

namespace OrdinaryDarcais

open Finset Polynomial

def compareDigits (base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, b => b == 0
  | fuel + 1, a, b =>
    decide (b % base ≤ a % base) && compareDigits base fuel (a / base) (b / base)

private theorem eval_split (p : ℕ[X]) (base : ℕ) :
    p.eval base = base * p.divX.eval base + p.coeff 0 := by
  simpa [mul_comm] using congrArg (Polynomial.eval base) (divX_mul_X_add p).symm

private theorem eval_mod_base {p : ℕ[X]} {base : ℕ} (h : p.coeff 0 < base) :
    p.eval base % base = p.coeff 0 := by
  rw [eval_split, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h]

private theorem eval_div_base {p : ℕ[X]} {base : ℕ} (h : p.coeff 0 < base) :
    p.eval base / base = p.divX.eval base := by
  rw [eval_split, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]

private theorem coeff_eq_digit {p : ℕ[X]} {base : ℕ}
    (h : ∀ j, p.coeff j < base) (k : ℕ) :
    p.coeff k = p.eval base / base ^ k % base := by
  induction k generalizing p with
  | zero => simpa using (eval_mod_base (h 0)).symm
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, eval_div_base (h 0)]
    exact (coeff_divX (p := p) (n := k)).symm.trans (ih fun j => by simpa only [coeff_divX] using h (j + 1))

theorem compareDigits_sound {base fuel : ℕ} {p q : ℕ[X]}
    (hp : ∀ j, p.coeff j < base) (hq : ∀ j, q.coeff j < base)
    (h : compareDigits base fuel (p.eval base) (q.eval base) = true) :
    ∀ k, q.coeff k ≤ p.coeff k := by
  induction fuel generalizing p q with
  | zero =>
    change (q.eval base == 0) = true at h
    intro k
    rw [coeff_eq_digit hq k, beq_iff_eq.mp h]
    simp
  | succ fuel ih =>
    simp only [compareDigits, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k
    cases k with
    | zero =>
      simpa only [eval_mod_base (hp 0), eval_mod_base (hq 0)] using h.1
    | succ k =>
      have h' := ih (p := p.divX) (q := q.divX)
        (fun j => by simpa only [coeff_divX] using hp (j + 1))
        (fun j => by simpa only [coeff_divX] using hq (j + 1))
        (by simpa only [eval_div_base (hp 0), eval_div_base (hq 0)] using h.2) k
      simpa only [coeff_divX] using h'

theorem coeff_le_eval_one (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  rcases le_or_gt k p.natDegree with h | h
  · rw [eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h]
    exact Nat.zero_le _

/-- A bounded digit comparison together with the strict units comparison implies
strict evaluation inequality at every nonnegative real argument. -/
theorem eval_lt_of_packed_check {p q : ℕ[X]} {base fuel : ℕ}
    (hp : p.eval 1 < base) (hq : q.eval 1 < base)
    (h : compareDigits base fuel (p.eval base) (q.eval base) = true)
    (h0 : q.eval base % base < p.eval base % base) {t : ℝ} (ht : 0 ≤ t) :
    q.eval₂ (Nat.castRingHom ℝ) t < p.eval₂ (Nat.castRingHom ℝ) t := by
  have hp' (j : ℕ) := (coeff_le_eval_one p j).trans_lt hp
  have hq' (j : ℕ) := (coeff_le_eval_one q j).trans_lt hq
  have hc := compareDigits_sound hp' hq' h
  have hconst : q.coeff 0 < p.coeff 0 := by
    simpa only [eval_mod_base (hp' 0), eval_mod_base (hq' 0)] using h0
  let N := max p.natDegree q.natDegree + 1
  rw [eval₂_eq_sum_range' _ (n := N) (by dsimp [N]; omega),
    eval₂_eq_sum_range' _ (n := N) (by dsimp [N]; omega)]
  apply Finset.sum_lt_sum
  · intro j _
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
    change (q.coeff j : ℝ) ≤ (p.coeff j : ℝ)
    exact_mod_cast hc j
  · refine ⟨0, mem_range.mpr (by dsimp [N]; omega), ?_⟩
    simpa using (show (q.coeff 0 : ℝ) < (p.coeff 0 : ℝ) by exact_mod_cast hconst)


def packedCheck (fuel : ℕ) (left right : ℕ → ℕ) : Bool :=
  let base := left 1 + right 1 + 1
  let a := left base
  let b := right base
  compareDigits base fuel a b && decide (b % base < a % base)

theorem packedCheck_sound {p q : ℕ[X]} {fuel : ℕ} {left right : ℕ → ℕ}
    (hl : ∀ d, left d = p.eval d) (hr : ∀ d, right d = q.eval d)
    (h : packedCheck fuel left right = true) {t : ℝ} (ht : 0 ≤ t) :
    q.eval₂ (Nat.castRingHom ℝ) t < p.eval₂ (Nat.castRingHom ℝ) t := by
  simp only [packedCheck, hl, hr, Bool.and_eq_true, decide_eq_true_eq] at h
  exact eval_lt_of_packed_check (by omega) (by omega) h.1 h.2 ht

end OrdinaryDarcais
end

-- ===== from lean/Conjectures/OrdinaryDarcaisRows.lean =====
section
/-! The factorial-cleared recurrence and its coefficient-list interpretation. -/

namespace OrdinaryDarcais

open Finset Polynomial

noncomputable def scaledValue (t : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * darcais (1 + t) n

def recurrenceWeight (n k : ℕ) : ℕ :=
  divisorSum (k + 1) * (n - k + 1).ascFactorial k

theorem scaledValue_succ (t : ℝ) (n : ℕ) :
    scaledValue t (n + 1) =
      (1 + t) * ∑ k ∈ range (n + 1), (recurrenceWeight n k : ℝ) * scaledValue t (n - k) := by
  have h := darcais_recurrence (1 + t) n
  unfold scaledValue
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ) (n.factorial : ℝ), mul_assoc, h,
    mul_left_comm ((n.factorial : ℕ) : ℝ) (1 + t), Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hf : (((n - k).factorial : ℕ) : ℝ) *
      (((n - k + 1).ascFactorial k : ℕ) : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial (n - k) k).trans
      (congrArg Nat.factorial (Nat.sub_add_cancel hkn))
  rw [recurrenceWeight, Nat.cast_mul, ← hf]
  ring

noncomputable def rowPoly : List ℕ → ℕ[X]
  | [] => 0
  | a :: as => C a + X * rowPoly as

def rowEval (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + t * rowEval t as

theorem rowPoly_eval (t : ℕ) (row : List ℕ) : (rowPoly row).eval t = rowEval t row := by
  induction row with
  | nil => simp [rowPoly, rowEval]
  | cons a as ih => simp [rowPoly, rowEval, ih]

def addRows : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addRows as bs

theorem rowPoly_addRows (a b : List ℕ) : rowPoly (addRows a b) = rowPoly a + rowPoly b := by
  induction a generalizing b with
  | nil => simp [addRows, rowPoly]
  | cons a as ih =>
    cases b with
    | nil => simp [addRows, rowPoly]
    | cons b bs =>
      simp only [addRows, rowPoly, ih, map_add, mul_add]
      ac_rfl

def scaleRow (a : ℕ) (row : List ℕ) : List ℕ := row.map (a * ·)

theorem rowPoly_scaleRow (a : ℕ) (row : List ℕ) :
    rowPoly (scaleRow a row) = C a * rowPoly row := by
  induction row with
  | nil => simp [scaleRow, rowPoly]
  | cons b bs ih =>
    simp only [scaleRow, List.map_cons, rowPoly, map_mul] at *
    rw [ih]
    ring

def sumRows (rows : List (List ℕ)) : List ℕ := rows.foldr addRows []

theorem rowPoly_sumRows_ofFn {n : ℕ} (rows : Fin n → List ℕ) :
    rowPoly (sumRows (List.ofFn rows)) = ∑ i, rowPoly (rows i) := by
  induction n with
  | zero => simp [sumRows, rowPoly]
  | succ n ih =>
    rw [List.ofFn_succ, show sumRows (rows 0 :: List.ofFn (fun i => rows i.succ)) =
      addRows (rows 0) (sumRows (List.ofFn (fun i => rows i.succ))) from rfl,
      rowPoly_addRows, Fin.sum_univ_succ, ih]

def nextRow (row : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  let s := sumRows (List.ofFn fun k : Fin (n + 1) =>
    scaleRow (recurrenceWeight n k.val) (row (n - k.val)))
  addRows s (0 :: s)

theorem rowPoly_nextRow (row : ℕ → List ℕ) (n : ℕ) :
    rowPoly (nextRow row n) =
      (1 + X) * ∑ k ∈ range (n + 1), C (recurrenceWeight n k) * rowPoly (row (n - k)) := by
  unfold nextRow
  rw [rowPoly_addRows, rowPoly, map_zero, zero_add, rowPoly_sumRows_ofFn, Finset.sum_range,
    add_mul, one_mul]
  simp only [rowPoly_scaleRow]

theorem rowPoly_matches {row : ℕ → List ℕ} {N : ℕ}
    (h₀ : row 0 = [1]) (hs : ∀ n < N, row (n + 1) = nextRow row n)
    (t : ℝ) {n : ℕ} (hn : n ≤ N) :
    (rowPoly (row n)).eval₂ (Nat.castRingHom ℝ) t = scaledValue t n := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simp [h₀, rowPoly, scaledValue, darcais_zero]
    | succ n =>
      rw [hs n (by omega), rowPoly_nextRow, scaledValue_succ]
      simp only [eval₂_mul, eval₂_add, eval₂_one, eval₂_X, eval₂_finsetSum, eval₂_C,
        Nat.coe_castRingHom]
      congr 1
      apply sum_congr rfl
      intro k _
      rw [ih _ (by omega) (by omega)]

end OrdinaryDarcais
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionRows.lean =====
section
/-! Factorial-cleared coefficients after shifting by either endpoint. -/

namespace PlanePartition

open Finset Polynomial
open OrdinaryDarcais (rowPoly rowEval addRows scaleRow sumRows rowPoly_addRows rowPoly_sumRows_ofFn
  rowPoly_scaleRow rowPoly_eval)

noncomputable def scaledValue (e : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * planePartition ((e : ℝ) + t) n

def recurrenceWeight (n k : ℕ) : ℕ :=
  divisorSquareSum (k + 1) * (n - k + 1).ascFactorial k

theorem scaledValue_succ (e : ℕ) (t : ℝ) (n : ℕ) :
    scaledValue e t (n + 1) =
      ((e : ℝ) + t) * ∑ k ∈ range (n + 1), (recurrenceWeight n k : ℝ) * scaledValue e t (n - k) := by
  have h := planePartition_recurrence ((e : ℝ) + t) n
  unfold scaledValue
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ) (n.factorial : ℝ), mul_assoc, h,
    mul_left_comm ((n.factorial : ℕ) : ℝ) ((e : ℝ) + t), Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hf : (((n - k).factorial : ℕ) : ℝ) *
      (((n - k + 1).ascFactorial k : ℕ) : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial (n - k) k).trans
      (congrArg Nat.factorial (Nat.sub_add_cancel hkn))
  rw [recurrenceWeight, Nat.cast_mul, ← hf]
  ring

def nextRow (e : ℕ) (row : ℕ → List ℕ) (n : ℕ) : List ℕ :=
  let s := sumRows (List.ofFn fun k : Fin (n + 1) =>
    scaleRow (recurrenceWeight n k.val) (row (n - k.val)))
  addRows (scaleRow e s) (0 :: s)

theorem rowPoly_nextRow (e : ℕ) (row : ℕ → List ℕ) (n : ℕ) :
    rowPoly (nextRow e row n) =
      (C e + X) * ∑ k ∈ range (n + 1), C (recurrenceWeight n k) * rowPoly (row (n - k)) := by
  unfold nextRow
  rw [rowPoly_addRows, rowPoly_scaleRow, rowPoly, map_zero, zero_add, rowPoly_sumRows_ofFn, Finset.sum_range,
    add_mul]
  simp only [rowPoly_scaleRow]

/-- Dynamic table of the coefficient lists of every scaled polynomial up to an index. -/
def rowTable (e : ℕ) : ℕ → Array (List ℕ)
  | 0 => #[[1]]
  | n + 1 =>
    let rows := rowTable e n
    rows.push (nextRow e (fun i => rows[i]?.getD []) n)

private theorem rowTable_size (e n : ℕ) : (rowTable e n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rowTable, ih]

/-- Every table entry evaluates to the corresponding scaled original coefficient. -/
theorem table_eval (e N : ℕ) (t : ℝ) {n : ℕ} (hn : n ≤ N) :
    (rowPoly ((rowTable e N)[n]?.getD [])).eval₂ (Nat.castRingHom ℝ) t = scaledValue e t n := by
  induction N generalizing n with
  | zero =>
    have h : n = 0 := by omega
    subst n
    simp [rowTable, rowPoly, scaledValue, planePartition_zero]
  | succ N ih =>
    by_cases h : n ≤ N
    · rw [rowTable, Array.getElem?_push, rowTable_size, if_neg (by omega : n ≠ N + 1)]
      exact ih h
    · have h' : n = N + 1 := by omega
      subst n
      rw [rowTable, Array.getElem?_push, rowTable_size, if_pos rfl, Option.getD_some,
        rowPoly_nextRow, scaledValue_succ]
      simp only [eval₂_mul, eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_C, Nat.coe_castRingHom]
      congr 1
      apply sum_congr rfl
      intro k _
      rw [ih (Nat.sub_le N k)]

def checkedRow (e n : ℕ) := (rowTable e n)[n]?.getD []

theorem checkedRow_eval (e : ℕ) (t : ℝ) (n : ℕ) :
    (rowPoly (checkedRow e n)).eval₂ (Nat.castRingHom ℝ) t = scaledValue e t n :=
  table_eval e n t le_rfl

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionChecks.lean =====
section
/-! Coefficient certificates for the two plane-partition polynomial inequalities. -/

namespace PlanePartition

open Polynomial
open OrdinaryDarcais (rowPoly rowEval rowPoly_eval packedCheck packedCheck_sound)

def rootCheck (e n : ℕ) : Bool :=
  packedCheck (n * (n + 1) + 1)
    (fun t => (n + 1) ^ n * rowEval t (checkedRow e n) ^ (n + 1))
    (fun t => n.factorial * rowEval t (checkedRow e (n + 1)) ^ n)

theorem rootCheck_sound {e n : ℕ}
    (h : rootCheck e n = true) {t : ℝ} (ht : 0 ≤ t) :
    RootDecrease ((e : ℝ) + t) n := by
  let p := rowPoly (checkedRow e n)
  let q := rowPoly (checkedRow e (n + 1))
  have hh := packedCheck_sound
    (p := C ((n + 1) ^ n) * p ^ (n + 1)) (q := C n.factorial * q ^ n)
    (fun _ => by simp [p, rowPoly_eval])
    (fun _ => by simp [q, rowPoly_eval]) h ht
  simp only [eval₂_mul, eval₂_pow, eval₂_C, Nat.coe_castRingHom, p, q] at hh
  rw [checkedRow_eval e t n, checkedRow_eval e t (n + 1)] at hh
  let a := (n.factorial : ℝ)
  let u := planePartition ((e : ℝ) + t) n
  let v := planePartition ((e : ℝ) + t) (n + 1)
  let c := ((n : ℝ) + 1) ^ n * a ^ (n + 1)
  have hc : 0 < c := by dsimp [c, a]; positivity
  have hleft : a * (scaledValue e t (n + 1)) ^ n = c * v ^ n := by
    simp only [scaledValue, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_pow, c, v, a]
    rw [pow_succ ((n.factorial : ℝ)) n]
    ring
  have hright : (((n + 1) ^ n : ℕ) : ℝ) * (scaledValue e t n) ^ (n + 1) = c * u ^ (n + 1) := by
    simp [scaledValue, c, a, u, mul_pow, mul_assoc]
  rw [show ((n.factorial : ℕ) : ℝ) = a from rfl, hleft, hright] at hh
  exact (mul_lt_mul_iff_right₀ hc).mp hh

/-- Cancel the identical positive factorial factor on both sides of a Turán comparison. -/
theorem strictTuran_of_scaled {e n : ℕ} {t : ℝ} (hn₀ : 0 < n)
    (hh : (n : ℝ) * scaledValue e t (n - 1) * scaledValue e t (n + 1) <
      ((n + 1 : ℕ) : ℝ) * scaledValue e t n ^ 2) :
    planePartition ((e : ℝ) + t) (n - 1) * planePartition ((e : ℝ) + t) (n + 1) <
      planePartition ((e : ℝ) + t) n ^ 2 := by
  let c := ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hef : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    have he : n - 1 + 1 = n := by omega
    calc
      _ = ((n - 1 + 1 : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by rw [he]
      _ = (((n - 1 + 1).factorial : ℕ) : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
      _ = _ := by rw [he]
  have hleft : (n : ℝ) * scaledValue e t (n - 1) * scaledValue e t (n + 1) =
      c * (planePartition ((e : ℝ) + t) (n - 1) * planePartition ((e : ℝ) + t) (n + 1)) := by
    simp only [scaledValue, Nat.factorial_succ, Nat.cast_mul, c]
    rw [← hef]
    ring
  have hright : ((n + 1 : ℕ) : ℝ) * (scaledValue e t n) ^ 2 =
      c * planePartition ((e : ℝ) + t) n ^ 2 := by
    simp [scaledValue, c, mul_pow, mul_assoc]
  rw [hleft, hright] at hh
  exact (mul_lt_mul_iff_right₀ hc).mp hh

/-- A certificate at the shift e gives the root inequality for all real x ≥ e. -/
theorem rootDecrease_of_check {e n : ℕ} (h : rootCheck e n = true) {x : ℝ} (hx : (e : ℝ) ≤ x) :
    RootDecrease x n := by
  simpa only [add_sub_cancel] using rootCheck_sound h (sub_nonneg.mpr hx)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionBoundary.lean =====
section
/-! The initial root comparisons on both real parameter ranges. -/

namespace PlanePartition

set_option maxRecDepth 10000

private theorem rootPair2 : rootCheck 5 2 = true := by decide +kernel

private theorem rootPair3 : rootCheck 5 3 = true := by decide +kernel

private theorem rootPair4 : rootCheck 5 4 = true := by decide +kernel

private theorem rootPair5 : rootCheck 5 5 = true := by decide +kernel

private theorem rootPair6 : rootCheck 1 6 = true := by decide +kernel

private theorem rootPair7 : rootCheck 1 7 = true := by decide +kernel

private theorem rootPair8 : rootCheck 1 8 = true := by decide +kernel

private theorem rootPair9 : rootCheck 1 9 = true := by decide +kernel

private theorem rootPair10 : rootCheck 1 10 = true := by decide +kernel

private theorem rootPair11 : rootCheck 1 11 = true := by decide +kernel

theorem rootDecrease_first_five {x : ℝ} (hx : 5 < x) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 5) :
    RootDecrease x n := by
  have h : (5 : ℕ) ≤ x := by exact_mod_cast hx.le
  interval_cases n
  · exact (rootDecrease_one_iff x (by linarith)).mpr hx
  · exact rootDecrease_of_check rootPair2 h
  · exact rootDecrease_of_check rootPair3 h
  · exact rootDecrease_of_check rootPair4 h
  · exact rootDecrease_of_check rootPair5 h

theorem rootDecrease_six_to_eleven {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 11) :
    RootDecrease x n := by
  have h : ((1 : ℕ) : ℝ) ≤ x := by simpa using hx
  interval_cases n
  · exact rootDecrease_of_check rootPair6 h
  · exact rootDecrease_of_check rootPair7 h
  · exact rootDecrease_of_check rootPair8 h
  · exact rootDecrease_of_check rootPair9 h
  · exact rootDecrease_of_check rootPair10 h
  · exact rootDecrease_of_check rootPair11 h

/-- Full original root conjecture follows from the polynomial Turán conjecture. -/
theorem original_root_of_turan
    (ht : ∀ (x : ℝ), 1 ≤ x → ∀ n ≥ 12, TuranAt x n) :
    (∀ (x : ℝ), 5 < x → ∀ n ≥ 1, RootDecrease x n) ∧
      (∀ (x : ℝ), 1 ≤ x → ∀ n ≥ 6, RootDecrease x n) := by
  have all {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 6 ≤ n) : RootDecrease x n := by
    by_cases h : n ≤ 11
    · exact rootDecrease_six_to_eleven hx hn h
    · exact rootDecrease_of_logConcave (by linarith)
        (rootDecrease_six_to_eleven hx (by decide) le_rfl)
        (fun m hm => ht x hx m (by omega)) n (by omega)
  refine ⟨?_, fun _ hx _ hn => all hx hn⟩
  intro x hx n hn
  by_cases h : n ≤ 5
  · exact rootDecrease_first_five hx hn h
  · exact all (by linarith) (by omega)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionScalar.lean =====
section
/-! Exact evaluation of the scaled rows at a natural argument. Horner's rule for
the factorial factors needs only products by the individual indices. -/

namespace PlanePartition

open Finset Polynomial
open OrdinaryDarcais (rowPoly packedCheck)

def nestedSum (n : ℕ) (row : ℕ → ℕ) : ℕ → ℕ
  | 0 => divisorSquareSum (n + 1) * row 0
  | m + 1 => divisorSquareSum (n - m) * row (m + 1) + (m + 1) * nestedSum n row m

def scalarTable (z : ℕ) : ℕ → Array ℕ
  | 0 => #[1]
  | n + 1 =>
    let rows := scalarTable z n
    rows.push (z * nestedSum n (fun i => rows[i]?.getD 0) n)

private theorem nestedSum_eq (n : ℕ) (row : ℕ → ℕ) (m : ℕ) :
    nestedSum n row m = ∑ i ∈ range (m + 1),
      divisorSquareSum (n + 1 - i) * (i + 1).ascFactorial (m - i) * row i := by
  induction m with
  | zero => simp [nestedSum]
  | succ m ih =>
    rw [nestedSum, ih, Finset.mul_sum, sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, Nat.ascFactorial_zero, mul_one, Nat.add_sub_add_right]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show m + 1 - i = (m - i) + 1 by omega, Nat.ascFactorial_succ,
      show i + 1 + (m - i) = m + 1 by omega]
    ring

private theorem nestedSum_recurrence (n : ℕ) (row : ℕ → ℕ) :
    nestedSum n row n = ∑ k ∈ range (n + 1), recurrenceWeight n k * row (n - k) := by
  rw [nestedSum_eq, ← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [Nat.add_sub_cancel, recurrenceWeight]
  rw [show n + 1 - (n - k) = k + 1 by omega, show n - (n - k) = k by omega]


/-- A scalar witness table satisfying the recurrence evaluates the genuine shifted polynomial. -/
theorem scalarCandidate_eval {e d N : ℕ} {a : ℕ → ℕ} (h₀ : a 0 = 1)
    (hs : ∀ n < N, a (n + 1) = (e + d) * nestedSum n a n) {n : ℕ} (hn : n ≤ N) :
    a n = (rowPoly (checkedRow e n)).eval d := by
  have hv {j : ℕ} (hj : j ≤ N) : (a j : ℝ) = scaledValue e (d : ℝ) j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [h₀, scaledValue, planePartition_zero]
      | succ j =>
        rw [hs j (by omega), nestedSum_recurrence, Nat.cast_mul, Nat.cast_add, Nat.cast_sum,
          scaledValue_succ]
        congr 1
        apply sum_congr rfl
        intro k _
        rw [Nat.cast_mul, ih (j - k) (by omega) (by omega)]
  have h := (hv hn).trans (checkedRow_eval e d n).symm
  change (a n : ℝ) = (rowPoly (checkedRow e n)).eval₂ (Nat.castRingHom ℝ) (Nat.castRingHom ℝ d) at h
  rw [Polynomial.eval₂_hom] at h
  exact Nat.cast_injective (R := ℝ) h

end PlanePartition
end

-- ===== New for Prove2Me: a divisor table, Horner evaluation and the data =====
section
/-! The repository generates the stored values `massAt n`, `packedAt n` with a custom elaborator
(`elab`) that runs `scalarTable` at compile time and emits the numbers. Here they are instead
defined by the recurrence itself, evaluated with `hornerRev`: `genRev z n` is the list
`[a n, ..., a 0]` of the scalar table at `z`, and `genVal z n` its head. `genVal_succ` shows that
`genVal z` satisfies the recurrence `a (n+1) = z * nestedSum n a n` of the source. The divisor
square sums are read from the packed table `dssPack`, checked once against `divisorSquareSum`. -/

namespace PlanePartition

open Finset

def dssAux (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => dssAux k d + (if k % (d + 1) = 0 then (d + 1) * (d + 1) else 0)

theorem dssAux_eq (k m : ℕ) :
    dssAux k m = ∑ d ∈ Ico 1 (m + 1), if d ∣ k then d ^ 2 else 0 := by
  induction m with
  | zero => simp [dssAux]
  | succ m ih =>
    rw [dssAux, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    congr 1
    simp only [Nat.dvd_iff_mod_eq_zero, sq]

theorem dssAux_self (k : ℕ) : dssAux k k = divisorSquareSum k := by
  rw [dssAux_eq, divisorSquareSum, Nat.divisors, Finset.sum_filter]

/-- `divisorSquareSum k` for `k ≤ 252`, as base-`2^32` digits. -/
def dssPack : ℕ := 0x1753e0000f61a00013de400010d2400013f6a0000f064000148840000f8ee000131520001037e000120570000e2e200015a540000df2200011b340000f3d400011da20000e07400012e260000d412000117920000ee4800010d240000ccda000128f40000c94a0000f96a0000e76900010a9a0000c24200010b940000c094000104340000d0340000e8120000bbe4000110440000bbe40000dfa20000c4f40000e6820000adea0000fde80000ac840000e2720000bc660000cf3a0000aad40000ede40000a4740000c7420000af640000d82700009ab20000d8d60000979a0000c90f0000aca80000b7ca000091820000d55200008e820000b7d40000a0280000b54a00008a340000bbe400008b240000affa000091640000a60400007ffa0000c21600007d2a00009aba000088040000a28200007f260000a474000074ea000097c2000080ae000093440000703b0000a60400006cf20000869200007be8000089fa000067ca000090290000678400008aa200006dc4000079ea0000604a00008b74000061b40000772400006716000078320000591200007f26000056ba0000706200005fbe0000681a0000558400007937000051040000627a0000565400006aa400004b7a00006784000049520000604a00005348000057b2000046b4000064140000430a00005654000048440000555500003f02000058de00003f9400004eea000041b4000048b2000039ab00005654000038a40000440200003c6e00004512000035d4000046b4000031e20000429a0000358400003df400002e6a0000434400002cba000036e2000032c80000387200002972000038a4000027da0000356700002b5e00002fdf000024c200003552000024c400002b2a0000259400002b7a0000213400002e3600001ef200002882000020e40000242200001d740000290400001aea000020da00001cd5000022a20000186200002134000017d400001db20000196e00001ac2000014d200001e37000013b200001964000014b4000017ca0000118a000017d40000114400001555000011c6000012ca00000e8a0000155400000d9a0000107200000e240000109a00000c640000100400000afa00000df200000b5400000cb70000099300000d52000008a200000a5a0000093e00000a020000073a000009c400000692000008a2000006a4000007120000055a0000077700000514000005aa000004c400000555000003c2000005140000034a0000041a00000334000003520000028b000003520000021200000262000001f4000002220000016a000001c7000001220000015500000104000000fa000000aa000000d20000007a000000820000005b0000005500000032000000320000001a000000150000000a000000050000000100000000

def dssAt (k : ℕ) : ℕ := dssPack / Nat.pow 2 (32 * k) % Nat.pow 2 32

def dssOK : ℕ → Bool
  | 0 => true
  | k + 1 => dssOK k && Nat.beq (dssAt (k + 1)) (dssAux (k + 1) (k + 1))

theorem dssOK_sound {N : ℕ} (h : dssOK N = true) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    dssAt k = divisorSquareSum k := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [dssOK, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
    · exact ih h.1 (by omega)
    · rw [show k = N + 1 by omega, h.2, dssAux_self]

theorem dss_checked : dssOK 252 = true := by decide +kernel

theorem dssAt_eq {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 252) : dssAt k = divisorSquareSum k :=
  dssOK_sound dss_checked hk1 hk

/-- `revRows row m = [row m, row (m-1), ..., row 0]`. -/
def revRows (row : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [row 0]
  | m + 1 => row (m + 1) :: revRows row m

/-- The nested sum of `nestedSum n row m`, read from `revRows row m`. -/
def hornerRev (n : ℕ) : ℕ → List ℕ → ℕ
  | k, g :: gs => dssAt (n + 1 - k) * g + k * hornerRev n (k - 1) gs
  | _, [] => 0

theorem hornerRev_eq (n : ℕ) (row : ℕ → ℕ) (hn : n ≤ 251) {m : ℕ} (hm : m ≤ n) :
    hornerRev n m (revRows row m) = nestedSum n row m := by
  induction m with
  | zero => simp [hornerRev, revRows, nestedSum, dssAt_eq (by omega : 1 ≤ n + 1) (by omega)]
  | succ m ih =>
    rw [revRows, hornerRev, Nat.add_sub_cancel, ih (by omega), nestedSum,
      show n + 1 - (m + 1) = n - m by omega, dssAt_eq (by omega) (by omega)]

/-- The scalar table at `z`, newest value first. -/
def genRev (z : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => z * hornerRev n n (genRev z n) :: genRev z n

/-- The `n`-th value of the scalar table at `z`. -/
def genVal (z n : ℕ) : ℕ := (genRev z n).headD 0

theorem genRev_eq (z : ℕ) : ∀ n, genRev z n = revRows (genVal z) n
  | 0 => rfl
  | n + 1 => by
    rw [revRows, ← genRev_eq z n]
    rfl

theorem genVal_succ (z : ℕ) {n : ℕ} (hn : n ≤ 251) :
    genVal z (n + 1) = z * nestedSum n (genVal z) n := by
  show (genRev z (n + 1)).headD 0 = _
  rw [genRev, List.headD_cons, genRev_eq, hornerRev_eq n (genVal z) hn le_rfl]

end PlanePartition
end


-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionData.lean =====
section
/-! Two exact scalar evaluations of each shifted polynomial. (Changed for Prove2Me: the values
are defined by the recurrence through `genVal` above, instead of being emitted by an `elab`.) -/

namespace PlanePartition

def digitBase : ℕ := 2 ^ 4096

def massAt (n : ℕ) : ℕ := genVal 2 n

/-- `2^4096`, written with `Nat.pow` so that the kernel evaluates it in one step. -/
def digitBase' : ℕ := Nat.pow 2 4096

def packedAt (n : ℕ) : ℕ := genVal (1 + digitBase') n

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionCertificate.lean =====
section
/-! An integer certificate simultaneously checks the two evaluations and the
coefficientwise comparison for all real parameters at and above one. -/

namespace PlanePartition

open Polynomial
open OrdinaryDarcais (rowPoly compareDigits eval_lt_of_packed_check)

def turanLeft (a : ℕ → ℕ) (n : ℕ) := (n + 1) * a n ^ 2

def turanRight (a : ℕ → ℕ) (n : ℕ) := n * a (n - 1) * a (n + 1)

/-- Exact bounds on every base digit and the strict constant coefficient. -/
def SignCertificate (n : ℕ) : Prop :=
  turanLeft massAt n < digitBase ∧ turanRight massAt n < digitBase ∧
  compareDigits digitBase (2 * n + 1) (turanLeft packedAt n) (turanRight packedAt n) = true ∧
  turanRight packedAt n % digitBase < turanLeft packedAt n % digitBase

instance (n : ℕ) : Decidable (SignCertificate n) := by unfold SignCertificate; infer_instance

def IndexCertificate (n : ℕ) : Prop :=
  massAt (n + 1) = 2 * nestedSum n massAt n ∧
  packedAt (n + 1) = (1 + digitBase) * nestedSum n packedAt n ∧
  (12 ≤ n → SignCertificate n)

instance (n : ℕ) : Decidable (IndexCertificate n) := by unfold IndexCertificate; infer_instance

theorem strictTuran_of_certificates {N : ℕ} (h₀ : massAt 0 = 1 ∧ packedAt 0 = 1)
    (cert : ∀ j < N, IndexCertificate j) {n : ℕ} (hn : 12 ≤ n) (hn' : n < N)
    {x : ℝ} (hx : 1 ≤ x) :
    planePartition x (n - 1) * planePartition x (n + 1) < planePartition x n ^ 2 := by
  let p (i : ℕ) := rowPoly (checkedRow 1 i)
  have mass (j : ℕ) (hj : j ≤ N) : massAt j = (p j).eval 1 :=
    scalarCandidate_eval (e := 1) h₀.1 (fun k hk => (cert k hk).1) hj
  have packed (j : ℕ) (hj : j ≤ N) : packedAt j = (p j).eval digitBase :=
    scalarCandidate_eval (e := 1) h₀.2 (fun k hk => (cert k hk).2.1) hj
  let l := C (n + 1) * p n ^ 2
  let r := C n * p (n - 1) * p (n + 1)
  have Hl {a : ℕ → ℕ} {d : ℕ} (ha : ∀ j, j ≤ N → a j = (p j).eval d) :
      turanLeft a n = l.eval d := by
    simp [turanLeft, l, ha n (by omega)]
  have Hr {a : ℕ → ℕ} {d : ℕ} (ha : ∀ j, j ≤ N → a j = (p j).eval d) :
      turanRight a n = r.eval d := by
    simp [turanRight, r, ha (n - 1) (by omega), ha (n + 1) (by omega)]
  obtain ⟨hL, hR, hd, hstrict⟩ := (cert n hn').2.2 hn
  rw [Hl mass] at hL
  rw [Hr mass] at hR
  rw [Hl packed, Hr packed] at hd
  rw [Hl packed, Hr packed] at hstrict
  have hh := eval_lt_of_packed_check hL hR hd hstrict (sub_nonneg.mpr hx)
  simp only [l, r, p, eval₂_mul, eval₂_pow, eval₂_C, Nat.coe_castRingHom, checkedRow_eval] at hh
  have h := strictTuran_of_scaled (by omega : 0 < n) hh
  simpa only [Nat.cast_one, add_sub_cancel] using h

end PlanePartition
end


-- ===== New for Prove2Me: one fast walk over the sign certificates =====
section
/-! The repository proves `IndexCertificate n` for each `n < 251` by a separate
`decide +kernel` (868 kernel evaluations, each of time quadratic in `n`). With the values defined
by `genVal`, the two recurrence conditions hold by `genVal_succ`. The sign certificates for
`12 ≤ n ≤ 250` are checked by one Boolean walk `signWalk`, which reads the three newest values
from `genRev` and compares base-`2^4096` digits with guard bits (`guard_digits`) instead of
digit by digit; `signWalk_sound` turns its value into `SignCertificate n`. -/

namespace PlanePartition

theorem digitBase'_eq : digitBase' = digitBase := by
  rw [digitBase', digitBase, Nat.pow_eq]

/-- `guardMask H B D = H + H*B + ... + H*B^(D-1)`: the top bit of each of `D` base-`B` digits. -/
def guardMask (H B : ℕ) : ℕ → ℕ
  | 0 => 0
  | D + 1 => H + B * guardMask H B D

/-- `powSum B D = 1 + B + ... + B^(D-1)`. -/
def powSum (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | D + 1 => 1 + B * powSum B D

theorem guardMask_eq (H B D : ℕ) : guardMask H B D = H * powSum B D := by
  induction D with
  | zero => rfl
  | succ D ih => rw [guardMask, powSum, ih]; ring

theorem powSum_mul (B D : ℕ) (hB : 1 ≤ B) : powSum B D * (B - 1) + 1 = B ^ D := by
  induction D with
  | zero => simp [powSum]
  | succ D ih =>
    rw [powSum, pow_succ]
    zify [hB] at ih ⊢
    linear_combination (B : ℤ) * ih

theorem powSum_eq (B D : ℕ) (hB : 2 ≤ B) : powSum B D = (B ^ D - 1) / (B - 1) := by
  have h := powSum_mul B D (by omega)
  exact (Nat.div_eq_of_eq_mul_left (by omega) (by omega)).symm

theorem and_two_pow_eq {x k : ℕ} : x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  split_ifs with h
  · rw [Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi; simp [h]
    · simp [hi]
  · by_cases hi : k = i
    · subst hi; simp [h]
    · simp [hi]

theorem testBit_top {x w : ℕ} (hx : x < 2 ^ (w + 1)) : x.testBit w = decide (2 ^ w ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : x / 2 ^ w < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hx; omega
  by_cases h : 2 ^ w ≤ x
  · have : 1 ≤ x / 2 ^ w := (Nat.one_le_div_iff (by positivity)).mpr h
    simp [h, show x / 2 ^ w = 1 by omega]
  · have : x / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, this]

/-- The guard-bit comparison: if all digits of `a` and `b` have a clear top bit, and adding the
guard bits to `a` and subtracting `b` leaves every guard bit set, then every digit of `b` is at
most the corresponding digit of `a`. -/
theorem guard_digits {w : ℕ} : ∀ (D a b : ℕ), a < (2 ^ (w + 1)) ^ D → b < (2 ^ (w + 1)) ^ D →
    a &&& guardMask (2 ^ w) (2 ^ (w + 1)) D = 0 → b &&& guardMask (2 ^ w) (2 ^ (w + 1)) D = 0 →
    (a + guardMask (2 ^ w) (2 ^ (w + 1)) D - b) &&& guardMask (2 ^ w) (2 ^ (w + 1)) D =
      guardMask (2 ^ w) (2 ^ (w + 1)) D →
    b ≤ guardMask (2 ^ w) (2 ^ (w + 1)) D ∧
      ∀ k < D, b / (2 ^ (w + 1)) ^ k % 2 ^ (w + 1) ≤ a / (2 ^ (w + 1)) ^ k % 2 ^ (w + 1) := by
  intro D
  induction D with
  | zero =>
    intro a b _ hb _ _ _
    simp only [pow_zero, Nat.lt_one_iff] at hb
    subst hb
    exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ D ih =>
    intro a b ha hb hA hB hX
    set H := 2 ^ w
    set B := 2 ^ (w + 1)
    set G := guardMask H B D
    have hHB : B = 2 * H := by simp only [B, H, pow_succ]; ring
    have hH : 0 < H := by positivity
    have hGm : guardMask H B (D + 1) = H + B * G := rfl
    have hGmod : (H + B * G) % B = H := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hGdiv : (H + B * G) / B = G := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hGm] at hA hB hX
    -- low digits and high parts
    have hA0 := congrArg (· % B) hA
    have hA1 := congrArg (· / B) hA
    have hB0 := congrArg (· % B) hB
    have hB1 := congrArg (· / B) hB
    simp only [B, Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.zero_mod, Nat.zero_div] at hA0 hA1 hB0 hB1
    rw [← show B = 2 ^ (w + 1) from rfl, hGmod] at hA0 hB0
    rw [← show B = 2 ^ (w + 1) from rfl, hGdiv] at hA1 hB1
    have ha0 : a % B < H := by
      have hlt : a % B < 2 ^ (w + 1) := Nat.mod_lt _ (by positivity)
      have := and_two_pow_eq (x := a % B) (k := w)
      rw [testBit_top hlt] at this
      rw [this] at hA0
      by_contra hc
      simp [show 2 ^ w ≤ a % B by simpa [H] using hc] at hA0
    have hb0 : b % B < H := by
      have hlt : b % B < 2 ^ (w + 1) := Nat.mod_lt _ (by positivity)
      have := and_two_pow_eq (x := b % B) (k := w)
      rw [testBit_top hlt] at this
      rw [this] at hB0
      by_contra hc
      simp [show 2 ^ w ≤ b % B by simpa [H] using hc] at hB0
    have ha' : a / B < B ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact ha
    have hb' : b / B < B ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hb
    have hbG : b / B ≤ G := by
      -- from the inductive hypothesis applied to (b / B, b / B): b / B has clear top bits
      have h := ih (b / B) (b / B) hb' hb' hB1 hB1 (by
        rw [show b / B + G - b / B = G by omega]
        apply Nat.eq_of_testBit_eq; intro i; simp)
      exact h.1
    -- the difference, digit by digit
    have hsplitA : a = a % B + B * (a / B) := (Nat.mod_add_div a B).symm
    have hsplitB : b = b % B + B * (b / B) := (Nat.mod_add_div b B).symm
    have hXe : a + (H + B * G) - b = (a % B + H - b % B) + B * (a / B + G - b / B) := by
      have e1 : B * (a / B + G - b / B) + B * (b / B) = B * (a / B) + B * G := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hbG.trans (Nat.le_add_left _ _)), Nat.mul_add]
      omega
    have hX0lt : a % B + H - b % B < B := by omega
    have hXmod : (a + (H + B * G) - b) % B = a % B + H - b % B := by
      rw [hXe, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX0lt]
    have hXdiv : (a + (H + B * G) - b) / B = a / B + G - b / B := by
      rw [hXe, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hX0lt, zero_add]
    have hX0 := congrArg (· % B) hX
    have hX1 := congrArg (· / B) hX
    simp only [B, Nat.and_mod_two_pow, Nat.and_div_two_pow] at hX0 hX1
    rw [← show B = 2 ^ (w + 1) from rfl, hXmod, hGmod] at hX0
    rw [← show B = 2 ^ (w + 1) from rfl, hXdiv, hGdiv] at hX1
    have hd0 : b % B ≤ a % B := by
      have hlt : a % B + H - b % B < 2 ^ (w + 1) := hX0lt
      have := and_two_pow_eq (x := a % B + H - b % B) (k := w)
      rw [testBit_top hlt] at this
      rw [this] at hX0
      by_contra hc
      have : ¬ (2 ^ w ≤ a % B + H - b % B) := by simp only [H] at *; omega
      simp only [this, decide_false, Bool.false_eq_true, ite_false] at hX0
      exact absurd hX0.symm (by positivity)
    obtain ⟨_, hrest⟩ := ih (a / B) (b / B) ha' hb' hA1 hB1 hX1
    have hbB : B * (b / B) ≤ B * G := Nat.mul_le_mul_left _ hbG
    refine ⟨by rw [hGm]; omega, fun k hk => ?_⟩
    cases k with
    | zero => simpa using hd0
    | succ k =>
      have := hrest k (by omega)
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at this

theorem compareDigits_of_digits {B : ℕ} : ∀ {F a b : ℕ},
    (∀ k < F, b / B ^ k % B ≤ a / B ^ k % B) → b < B ^ F →
    OrdinaryDarcais.compareDigits B F a b = true := by
  intro F
  induction F with
  | zero =>
    intro a b _ hb
    simp only [OrdinaryDarcais.compareDigits, beq_iff_eq]
    simpa using hb
  | succ F ih =>
    intro a b hd hb
    simp only [OrdinaryDarcais.compareDigits, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa using hd 0 (by omega), ih (fun k hk => ?_) ?_⟩
    · have := hd (k + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    · rw [Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos B with hB | hB
        · subst hB; simp at hb
        · exact hB)]
      rwa [← pow_succ]

/-- The sign certificate from the values `m0 m1 m2 = massAt (n-1), massAt n, massAt (n+1)`
and `p0 p1 p2 = packedAt (n-1), packedAt n, packedAt (n+1)`, with the digit comparison done by
the guard bits `G` of `2n+1` digits in base `B = 2^4096`. -/
def signOK (B G n m0 m1 m2 p0 p1 p2 : ℕ) : Bool :=
  let L := (n + 1) * (p1 * p1)
  let R := n * p0 * p2
  let P := Nat.pow B (2 * n + 1)
  Nat.blt ((n + 1) * (m1 * m1)) B && Nat.blt (n * m0 * m2) B &&
    (Nat.blt L P && Nat.blt R P && Nat.beq (L &&& G) 0 && Nat.beq (R &&& G) 0 &&
      Nat.beq ((L + G - R) &&& G) G) &&
    Nat.blt (R % B) (L % B)

/-- The guard bits of `2n+1` digits in base `2^4096`, computed in closed form. -/
def guardFor (n : ℕ) : ℕ := Nat.pow 2 4095 * ((Nat.pow (Nat.pow 2 4096) (2 * n + 1) - 1) / (Nat.pow 2 4096 - 1))

theorem guardFor_eq (n : ℕ) : guardFor n = guardMask (2 ^ 4095) (2 ^ (4095 + 1)) (2 * n + 1) := by
  rw [guardFor, guardMask_eq, powSum_eq _ _ (Nat.le_self_pow (by norm_num) 2)]
  simp only [Nat.pow_eq]

theorem signCertificate_of_signOK {n : ℕ}
    (h : signOK digitBase (guardFor n) n (massAt (n - 1)) (massAt n) (massAt (n + 1))
      (packedAt (n - 1)) (packedAt n) (packedAt (n + 1)) = true) : SignCertificate n := by
  unfold SignCertificate turanLeft turanRight
  simp only [signOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.pow_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, ⟨⟨⟨⟨hL, hR⟩, hLG⟩, hRG⟩, hX⟩⟩, h4⟩ := h
  have hdb : digitBase = 2 ^ (4095 + 1) := rfl
  rw [guardFor_eq] at hLG hRG hX
  rw [hdb] at hL hR
  have hd := (guard_digits (w := 4095) (2 * n + 1) _ _ hL hR hLG hRG hX).2
  simp only [sq]
  refine ⟨h1, h2, ?_, h4⟩
  rw [hdb]
  exact compareDigits_of_digits hd hR

/-- The three newest entries of a list. -/
def head3 : List ℕ → ℕ × ℕ × ℕ
  | a :: b :: c :: _ => (a, b, c)
  | _ => (0, 0, 0)

theorem head3_revRows (f : ℕ → ℕ) (k : ℕ) : head3 (revRows f (k + 2)) = (f (k + 2), f (k + 1), f k) := by
  cases k <;> rfl

/-- The sign certificates at `n, n+1, ..., n+fuel-1`. -/
def signWalk (n : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    signOK digitBase' (guardFor n) n (head3 (genRev 2 (n + 1))).2.2 (head3 (genRev 2 (n + 1))).2.1
      (head3 (genRev 2 (n + 1))).1 (head3 (genRev (1 + digitBase') (n + 1))).2.2
      (head3 (genRev (1 + digitBase') (n + 1))).2.1 (head3 (genRev (1 + digitBase') (n + 1))).1 &&
    signWalk (n + 1) fuel

theorem massAt_eq (n : ℕ) : massAt n = genVal 2 n := rfl

theorem packedAt_eq (n : ℕ) : packedAt n = genVal (1 + digitBase') n := rfl

theorem signWalk_sound {fuel n : ℕ} (h1 : 1 ≤ n) (h : signWalk n fuel = true) :
    ∀ j, n ≤ j → j < n + fuel → SignCertificate j := by
  induction fuel generalizing n with
  | zero => intro j a b; omega
  | succ fuel ih =>
    simp only [signWalk, Bool.and_eq_true] at h
    obtain ⟨hs, hrest⟩ := h
    have here : SignCertificate n := by
      apply signCertificate_of_signOK
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [genRev_eq, genRev_eq, show k + 1 + 1 = k + 2 by omega, head3_revRows, head3_revRows,
        digitBase'_eq] at hs
      simpa only [massAt_eq, packedAt_eq, digitBase'_eq, Nat.add_sub_cancel,
        show k + 1 + 1 = k + 2 by omega] using hs
    have tail := ih (n := n + 1) (by omega) hrest
    intro j hj1 hj2
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj1
    · exact here
    · exact tail j (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem signWalk_5 : signWalk 240 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem signWalk_4 : signWalk 228 12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem signWalk_3 : signWalk 215 13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem signWalk_2 : signWalk 195 20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem signWalk_1 : signWalk 160 35 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem signWalk_0 : signWalk 12 148 = true := by
  decide +kernel

theorem signCertificates {n : ℕ} (h12 : 12 ≤ n) (hn : n < 251) : SignCertificate n := by
  by_cases h0 : n < 160
  · exact signWalk_sound (by norm_num) signWalk_0 n (by omega) (by omega)
  by_cases h1 : n < 195
  · exact signWalk_sound (by norm_num) signWalk_1 n (by omega) (by omega)
  by_cases h2 : n < 215
  · exact signWalk_sound (by norm_num) signWalk_2 n (by omega) (by omega)
  by_cases h3 : n < 228
  · exact signWalk_sound (by norm_num) signWalk_3 n (by omega) (by omega)
  by_cases h4 : n < 240
  · exact signWalk_sound (by norm_num) signWalk_4 n (by omega) (by omega)
  · exact signWalk_sound (by norm_num) signWalk_5 n (by omega) (by omega)

theorem allCertificates' (n : ℕ) (hn : n < 251) : IndexCertificate n := by
  refine ⟨genVal_succ 2 (by omega), ?_, fun h12 => signCertificates h12 hn⟩
  show genVal (1 + digitBase') (n + 1) = (1 + digitBase) * nestedSum n (genVal (1 + digitBase')) n
  rw [genVal_succ _ (by omega), digitBase'_eq]

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionFinite.lean =====
section
/-! Finite ranges of both plane-partition conjectures and the remaining unbounded implication. -/

namespace PlanePartition

private theorem allCertificates (n : ℕ) (hn : n < 251) : IndexCertificate n :=
  allCertificates' n hn

/-- The original strict Turán inequality for every real x ≥ 1 through index 250. -/
theorem strictTuran_finite {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 12 ≤ n) (hn' : n ≤ 250) :
    planePartition x (n - 1) * planePartition x (n + 1) < planePartition x n ^ 2 :=
  strictTuran_of_certificates (N := 251) (by decide +kernel) allCertificates hn (by omega) hx

theorem rootDecrease_through_250 {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 250) :
    RootDecrease x n := by
  by_cases h : n ≤ 11
  · exact rootDecrease_six_to_eleven hx hn h
  · have step (m : ℕ) (hm : 11 ≤ m) : m ≤ 250 → RootDecrease x m := by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => rootDecrease_six_to_eleven hx (by decide) le_rfl
      | succ m hm ih =>
        intro hm'
        exact rootDecrease_succ (by linarith) (ih (by omega)) (strictTuran_finite hx (by omega) hm').le
    exact step n (by omega) hn'

/-- Both real-parameter ranges through the last finite index of the published proof. -/
theorem original_root_finite :
    (∀ (x : ℝ), 5 < x → ∀ n, 1 ≤ n → n ≤ 250 → RootDecrease x n) ∧
    (∀ (x : ℝ), 1 ≤ x → ∀ n, 6 ≤ n → n ≤ 250 → RootDecrease x n) := by
  refine ⟨?_, fun _ hx _ hn hn' => rootDecrease_through_250 hx hn hn'⟩
  intro x hx n hn hn'
  by_cases h : n ≤ 5
  · exact rootDecrease_first_five hx hn h
  · exact rootDecrease_through_250 (by linarith) (by omega) hn'

/-- Only the Turán tail starting at 251 is needed to obtain both full root clauses. -/
theorem original_root_of_turan_tail
    (tail : ∀ (x : ℝ), 1 ≤ x → ∀ n ≥ 251, TuranAt x n) :
    (∀ (x : ℝ), 5 < x → ∀ n ≥ 1, RootDecrease x n) ∧
    (∀ (x : ℝ), 1 ≤ x → ∀ n ≥ 6, RootDecrease x n) := by
  apply original_root_of_turan
  intro x hx n hn
  by_cases h : n ≤ 250
  · exact (strictTuran_finite hx hn h).le
  · exact tail x hx n (by omega)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMoments.lean =====
section
/-! Explicit bounds for the divisor-square weights in the Fourier moments. -/

namespace PlanePartition

open Finset

private noncomputable def reciprocalSquareSum (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), (1 : ℝ) / (i : ℝ) ^ 2

private theorem reciprocalSquare_tail (n : ℕ) (hn : 10 ≤ n) :
    reciprocalSquareSum n + 1 / (n : ℝ) ≤ 33 / 20 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [reciprocalSquareSum, sum_range_succ]
  | succ n hn ih =>
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have step : 1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := by
      field_simp
      nlinarith [sq_nonneg (n : ℝ)]
    rw [reciprocalSquareSum, sum_range_succ]
    change (reciprocalSquareSum n + 1 / ((n + 1 : ℕ) : ℝ) ^ 2) +
      1 / ((n + 1 : ℕ) : ℝ) ≤ 33 / 20
    push_cast
    linarith

private theorem reciprocalSquare_bound (n : ℕ) : reciprocalSquareSum n ≤ 33 / 20 := by
  by_cases h : 10 ≤ n
  · exact (le_add_of_nonneg_right (by positivity)).trans (reciprocalSquare_tail n h)
  · interval_cases n <;> norm_num [reciprocalSquareSum, sum_range_succ]

theorem divisorSquareSum_lower (n : ℕ) : n ^ 2 ≤ divisorSquareSum n := by
  by_cases h : n = 0
  · simp [h, divisorSquareSum]
  · exact single_le_sum (f := fun d : ℕ => d ^ 2) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n, h⟩)

/-- The finite reciprocal-square sum already gives the constant 33/20. -/
theorem divisorSquareSum_upper (n : ℕ) : (divisorSquareSum n : ℝ) ≤ (33 / 20) * (n : ℝ) ^ 2 := by
  unfold divisorSquareSum
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [← Nat.sum_div_divisors n (fun i : ℕ => (i : ℝ) ^ 2)]
  calc
    _ = (n : ℝ) ^ 2 * ∑ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      have h₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 h₀, div_pow]
      ring
    _ ≤ (n : ℝ) ^ 2 * reciprocalSquareSum n := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le hd))
      · intro _ _ _
        positivity
    _ ≤ _ := by rw [mul_comm (33 / 20)]; exact mul_le_mul_of_nonneg_left (reciprocalSquare_bound n) (sq_nonneg _)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionSaddle.lean =====
section
/-! Moment convergence and the unique positive saddle radius for the original weights. -/

namespace PlanePartition

open Set

noncomputable def momentTerm (j k : ℕ) (r : ℝ) : ℝ :=
  (k : ℝ) ^ j * (divisorSquareSum k : ℝ) * r ^ k

noncomputable def moment (j : ℕ) (r : ℝ) : ℝ := ∑' k : ℕ, momentTerm j k r

theorem momentTerm_nonneg (j k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ momentTerm j k r := by
  unfold momentTerm
  positivity

theorem moment_summable (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun k : ℕ => momentTerm j k r) := by
  have hgeo := (summable_pow_mul_geometric_of_norm_lt_one (j + 2)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr' : ‖r‖ < 1)).mul_left (33 / 20 : ℝ)
  refine Summable.of_nonneg_of_le (fun k => momentTerm_nonneg j k hr) (fun k => ?_) hgeo
  calc
    _ ≤ ((k : ℝ) ^ j * ((33 / 20) * (k : ℝ) ^ 2)) * r ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (divisorSquareSum_upper k) (by positivity)) (pow_nonneg hr _)
    _ = _ := by rw [pow_add]; ring

theorem moment_continuousOn (j : ℕ) {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) :
    ContinuousOn (moment j) (Icc 0 R) := by
  apply continuousOn_tsum (u := fun k => momentTerm j k R)
  · intro k
    exact (show Continuous (momentTerm j k) by unfold momentTerm; fun_prop).continuousOn
  · exact moment_summable j hR hR'
  · intro k r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (momentTerm_nonneg j k hr.1)]
    unfold momentTerm
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 k) (by positivity)

theorem moment_strictMono (j : ℕ) : StrictMonoOn (moment j) (Ico 0 1) := by
  intro a ha b hb hab
  apply (moment_summable j ha.1 ha.2).tsum_lt_tsum
  · intro k
    unfold momentTerm
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hab.le k) (by positivity)
  · exact (show momentTerm j 1 a < momentTerm j 1 b by simpa [momentTerm] using hab)
  · exact moment_summable j hb.1 hb.2

@[simp] theorem moment_zero (j : ℕ) : moment j 0 = 0 := by
  have hz (k : ℕ) : momentTerm j k 0 = 0 := by
    cases k <;> simp [momentTerm, divisorSquareSum]
  simp [moment, hz]

theorem geometric_le_mean {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (1 - r)⁻¹ ≤ 1 + moment 0 r := by
  have hg := summable_geometric_of_lt_one hr hr'
  have hm := moment_summable 0 hr hr'
  rw [← tsum_geometric_of_lt_one hr hr', hg.tsum_eq_zero_add, moment, hm.tsum_eq_zero_add]
  have hz : momentTerm 0 0 r = 0 := by simp [momentTerm, divisorSquareSum]
  simp only [pow_zero, hz, zero_add]
  apply add_le_add_right
  apply (summable_nat_add_iff 1).mpr hg |>.tsum_le_tsum
  · intro k
    have hlow : 1 ≤ divisorSquareSum (k + 1) := by
      exact (by positivity : 0 < (k + 1) ^ 2).trans_le (divisorSquareSum_lower _)
    have hreal : (1 : ℝ) ≤ (divisorSquareSum (k + 1) : ℝ) := by exact_mod_cast hlow
    simpa [momentTerm] using mul_le_mul_of_nonneg_right hreal (pow_nonneg hr (k + 1))
  · exact (summable_nat_add_iff 1).mpr hm

/-- The positive radius where the tilted mean equals n exists and is unique. -/
theorem existsUnique_saddle {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ x * moment 0 r = n := by
  let R := n / (n + x)
  have hs : 0 < n + x := by positivity
  have hR : 0 < R := div_pos hn hs
  have hR' : R < 1 := (div_lt_one hs).mpr (by linarith)
  have hmean : n ≤ x * moment 0 R := by
    have h := mul_le_mul_of_nonneg_left (geometric_le_mean hR.le hR') hx.le
    have hbase : x * (1 - R)⁻¹ = n + x := by
      dsimp [R]
      rw [show 1 - n / (n + x) = x / (n + x) by field_simp [hs.ne']; ring, inv_div]
      field_simp [hx.ne']
    rw [hbase] at h
    linarith
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hR.le
    (continuousOn_const.mul (moment_continuousOn 0 hR.le hR')) (show n ∈ Icc (x * moment 0 0) (x * moment 0 R) by
      simpa using And.intro hn.le hmean)
  change x * moment 0 r = n at he
  have hrpos : 0 < r := by
    rcases eq_or_lt_of_le hr.1 with hz | h
    · rw [← hz, moment_zero, mul_zero] at he
      linarith
    · exact h
  have hr1 := hr.2.trans_lt hR'
  refine ⟨r, ⟨⟨hrpos, hr1⟩, he⟩, ?_⟩
  rintro s ⟨hs', he'⟩
  apply (moment_strictMono 0).injOn ⟨hs'.1.le, hs'.2⟩ ⟨hrpos.le, hr1⟩
  exact mul_left_cancel₀ hx.ne' (he'.trans he.symm)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMomentBounds.lean =====
section
/-! A common absolutely convergent enclosure for the three saddle moments
at every radius through nine tenths. -/

namespace PlanePartition

open Finset

def momentWeight (j i : ℕ) := (i + 1)^j * divisorSquareSum (i + 1)

noncomputable def shiftedMomentTerm (j : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  (momentWeight j i : ℝ) * r ^ i

noncomputable def partialMoment (j N : ℕ) (r : ℝ) :=
  ∑ i ∈ range N, shiftedMomentTerm j r i

private theorem unshift_moment (j : ℕ) (r : ℝ) (i : ℕ) :
    momentTerm j (i + 1) r = r * shiftedMomentTerm j r i := by
  simp only [momentTerm, shiftedMomentTerm, momentWeight, Nat.cast_mul, Nat.cast_pow, pow_succ r]
  ring

theorem shiftedMoment_summable (j : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (shiftedMomentTerm j r) := by
  have h := (summable_nat_add_iff 1).2 (moment_summable j hr.le hr')
  simp only [unshift_moment] at h
  simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using h.mul_left r⁻¹

theorem moment_eq_shifted (j : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    moment j r = r * ∑' i, shiftedMomentTerm j r i := by
  rw [moment, (moment_summable j hr.le hr').tsum_eq_zero_add]
  have hz : momentTerm j 0 r = 0 := by simp [momentTerm, divisorSquareSum]
  simp only [hz, zero_add, unshift_moment, tsum_mul_left]

private theorem polynomial_decay (i : ℕ) :
    ((i : ℝ) + 251)^4 * (9/10 : ℝ)^(i+250) ≤
      251^4 * (9/10 : ℝ)^250 * (15/16 : ℝ)^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have hi : 0 ≤ (i : ℝ) := by positivity
    have hpol : ((i : ℝ) + 252)^4 * (9/10) ≤ ((i : ℝ) + 251)^4 * (15/16) := by
      ring_nf
      nlinarith only [hi, sq_nonneg (i : ℝ), pow_nonneg hi 3, pow_nonneg hi 4]
    calc
      _ = (((i : ℝ) + 252)^4 * (9/10)) * (9/10 : ℝ)^(i+250) := by
        rw [show i+1+250 = i+250+1 by omega, pow_succ]
        push_cast
        ring
      _ ≤ (((i : ℝ) + 251)^4 * (15/16)) * (9/10 : ℝ)^(i+250) :=
        mul_le_mul_of_nonneg_right hpol (by positivity)
      _ = (((i : ℝ) + 251)^4 * (9/10 : ℝ)^(i+250)) * (15/16) := by ring
      _ ≤ _ := by rw [pow_succ (15/16 : ℝ), ← mul_assoc]; gcongr

private noncomputable def tailMajorant (i : ℕ) : ℝ :=
  ((33/20) * 251^4 * (9/10)^250) * (15/16)^i

private theorem tail_term_bound {j : ℕ} (hj : j ≤ 2) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 9/10) (i : ℕ) :
    shiftedMomentTerm j r (i+250) ≤ tailMajorant i := by
  let k := i+250+1
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hg := divisorSquareSum_upper k
  have hp : (k : ℝ)^j ≤ (k : ℝ)^2 := pow_le_pow_right₀ h1 hj
  have hc : (momentWeight j (i+250) : ℝ) ≤ (33/20) * ((i : ℝ)+251)^4 := by
    change ((k^j * divisorSquareSum k : ℕ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (k : ℝ)^2 * ((33/20)*(k : ℝ)^2) := by gcongr
      _ = _ := by dsimp [k]; push_cast; ring
  calc
    _ ≤ ((33/20) * ((i : ℝ)+251)^4) * (9/10 : ℝ)^(i+250) := by
      unfold shiftedMomentTerm
      gcongr
    _ = (33/20) * (((i : ℝ)+251)^4 * (9/10 : ℝ)^(i+250)) := by ring
    _ ≤ (33/20) * (251^4 * (9/10 : ℝ)^250 * (15/16)^i) :=
      mul_le_mul_of_nonneg_left (polynomial_decay i) (by norm_num)
    _ = _ := by unfold tailMajorant; ring

theorem shiftedMoment_enclosure {j : ℕ} (hj : j ≤ 2) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 9/10) :
    partialMoment j 250 r ≤ ∑' i, shiftedMomentTerm j r i ∧
      ∑' i, shiftedMomentTerm j r i ≤ partialMoment j 250 r + 1 := by
  have hs := shiftedMoment_summable j hr (show r < 1 by linarith)
  have h := hs.sum_add_tsum_nat_add 250
  have hh : Summable tailMajorant := (summable_geometric_of_norm_lt_one
    (by norm_num : ‖(15/16 : ℝ)‖ < 1)).mul_left _
  have hmaj : ∑' i, tailMajorant i ≤ 1 := by
    simp only [tailMajorant, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num)]
    norm_num
  have htail := ((summable_nat_add_iff 250).2 hs).tsum_le_tsum (tail_term_bound hj hr.le hr') hh
  have hpos : 0 ≤ ∑' i, shiftedMomentTerm j r (i+250) := tsum_nonneg (fun i => by unfold shiftedMomentTerm; positivity)
  unfold partialMoment
  constructor <;> linarith

theorem partialMoment_mono (j N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    partialMoment j N a ≤ partialMoment j N b := by
  unfold partialMoment shiftedMomentTerm
  gcongr

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMomentCells.lean =====
section
/-! Homogeneous integer evaluation and the moment inequality on a rational radius interval. -/

namespace PlanePartition

open Finset

def momentNumerator (j a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1000 * (momentNumerator j a n + momentWeight j n * a^n)

theorem momentNumerator_eq (j a N : ℕ) :
    (momentNumerator j a N : ℝ) = (1000 : ℝ)^N * partialMoment j N ((a : ℝ)/1000) := by
  induction N with
  | zero => simp [momentNumerator, partialMoment]
  | succ n ih =>
    rw [momentNumerator]
    push_cast
    rw [ih]
    simp only [partialMoment, sum_range_succ, shiftedMomentTerm, pow_succ (1000 : ℝ), div_pow]
    field_simp

def MomentCell (a b : ℕ) : Prop :=
  let U := momentNumerator 0 b 250 + 1000^250
  let K := momentNumerator 2 b 250 + 1000^250
  let V := momentNumerator 1 a 250
  9*K^2*U ≤ 251*V^3 ∨ 9*K^2*1000^250*1000 ≤ a*V^3

instance (a b : ℕ) : Decidable (MomentCell a b) := by unfold MomentCell; infer_instance

private theorem cell_real {a b : ℕ} (h : MomentCell a b) :
    let U := partialMoment 0 250 ((b : ℝ)/1000) + 1
    let K := partialMoment 2 250 ((b : ℝ)/1000) + 1
    let V := partialMoment 1 250 ((a : ℝ)/1000)
    9*K^2*U ≤ 251*V^3 ∨ 9*K^2 ≤ ((a : ℝ)/1000)*V^3 := by
  let T := (1000 : ℝ)^250
  have ht : 0 < T := by dsimp [T]; positivity
  unfold MomentCell at h
  rcases h with h|h
  · left
    have hc : 9 * ((momentNumerator 2 b 250 : ℝ) + T)^2 * ((momentNumerator 0 b 250 : ℝ) + T)
        ≤ 251 * (momentNumerator 1 a 250 : ℝ)^3 := by dsimp [T]; exact_mod_cast h
    simp only [momentNumerator_eq] at hc
    change 9 * (T * _ + T)^2 * (T * _ + T) ≤ 251 * (T * _)^3 at hc
    refine le_of_mul_le_mul_left (a := T^3) ?_ (pow_pos ht _)
    convert hc using 1 <;> first | ring | rfl | with_reducible_and_instances rfl | (dsimp only; ring)
  · right
    have hc : 9 * ((momentNumerator 2 b 250 : ℝ) + T)^2 * T * 1000
        ≤ (a : ℝ) * (momentNumerator 1 a 250 : ℝ)^3 := by dsimp [T]; exact_mod_cast h
    simp only [momentNumerator_eq] at hc
    change 9 * (T * _ + T)^2 * T * 1000 ≤ _ * (T * _)^3 at hc
    refine le_of_mul_le_mul_left (a := 1000*T^3) ?_ (by positivity)
    convert hc using 1 <;> first | ring | rfl | with_reducible_and_instances rfl | (dsimp only; ring)

theorem thirdMoment_of_cell {x r : ℝ} {a b : ℕ} (hx : 1 ≤ x)
    (hr : 0 < r) (hr' : r ≤ 9/10) (hn : 251 ≤ x * moment 0 r)
    (ha : (a : ℝ)/1000 ≤ r) (hb : r ≤ (b : ℝ)/1000) (hc : MomentCell a b) :
    9 * (x * moment 2 r)^2 ≤ (x * moment 1 r)^3 := by
  let D (j : ℕ) := ∑' i, shiftedMomentTerm j r i
  let U := partialMoment 0 250 ((b : ℝ)/1000) + 1
  let K := partialMoment 2 250 ((b : ℝ)/1000) + 1
  let V := partialMoment 1 250 ((a : ℝ)/1000)
  let y := x*r
  have hx₀ : 0 < x := by linarith
  have hy : 0 < y := mul_pos hx₀ hr
  have he (j : ℕ) : x * moment j r = y * D j := by
    rw [moment_eq_shifted j hr (by linarith)]
    exact (mul_assoc ..).symm
  have hU : D 0 ≤ U := (shiftedMoment_enclosure (by decide : 0 ≤ 2) hr hr').2.trans
    (add_le_add (partialMoment_mono 0 250 hr.le hb) le_rfl)
  have hK : D 2 ≤ K := (shiftedMoment_enclosure (by decide : 2 ≤ 2) hr hr').2.trans
    (add_le_add (partialMoment_mono 2 250 hr.le hb) le_rfl)
  have hV : V ≤ D 1 := (partialMoment_mono 1 250 (by positivity) ha).trans
    (shiftedMoment_enclosure (by decide : 1 ≤ 2) hr hr').1
  have hV₀ : 0 ≤ V := sum_nonneg fun _ _ => by unfold shiftedMomentTerm; positivity
  have hD₀ (j : ℕ) : 0 ≤ D j := tsum_nonneg fun k => by unfold shiftedMomentTerm; positivity
  have hU₀ : 0 < U := by
    have h : 0 ≤ partialMoment 0 250 ((b : ℝ)/1000) := sum_nonneg fun _ _ => by unfold shiftedMomentTerm; positivity
    dsimp [U]; linarith
  have hbase : 9*K^2 ≤ y*V^3 := by
    rcases cell_real hc with hc|hc
    · have hN : 251 ≤ y*U := (he 0 ▸ hn).trans (mul_le_mul_of_nonneg_left hU hy.le)
      apply le_of_mul_le_mul_right (a := U) _ hU₀
      calc
        _ ≤ 251*V^3 := hc
        _ ≤ (y*U)*V^3 := mul_le_mul_of_nonneg_right hN (pow_nonneg hV₀ _)
        _ = _ := by ring
    · exact hc.trans (mul_le_mul_of_nonneg_right (ha.trans (le_mul_of_one_le_left hr.le hx)) (pow_nonneg hV₀ _))
  rw [he 1, he 2]
  calc
    _ ≤ 9*(y*K)^2 := by gcongr; exact mul_nonneg hy.le (hD₀ 2)
    _ = y^2*(9*K^2) := by ring
    _ ≤ y^2*(y*V^3) := mul_le_mul_of_nonneg_left hbase (sq_nonneg y)
    _ = (y*V)^3 := by ring
    _ ≤ _ := by gcongr

end PlanePartition
end

-- ===== New for Prove2Me: fast evaluation of the moment cells =====
section
/-! `momentNumerator` computes `momentWeight j n = (n+1)^j * divisorSquareSum (n+1)` through
`Nat.divisors` and `a ^ n` through repeated multiplication, which the kernel evaluates slowly.
`momentNumF` reads the divisor square sums from `dssAt` and uses `Nat.pow`; `momentNumF_eq`
shows that it agrees with `momentNumerator`, and `MomentCell_of_F` derives `MomentCell a b` from
the same inequality evaluated with `momentNumF`. -/

namespace PlanePartition

def momentNumF (j a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1000 * (momentNumF j a n + Nat.pow (n + 1) j * dssAt (n + 1) * Nat.pow a n)

theorem momentNumF_eq (j a : ℕ) {n : ℕ} (hn : n ≤ 251) : momentNumF j a n = momentNumerator j a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [momentNumF, momentNumerator, ih (by omega), momentWeight, dssAt_eq (by omega) (by omega),
      Nat.pow_eq, Nat.pow_eq]

def MomentCellF (a b : ℕ) : Prop :=
  let U := momentNumF 0 b 250 + Nat.pow 1000 250
  let K := momentNumF 2 b 250 + Nat.pow 1000 250
  let V := momentNumF 1 a 250
  9*K^2*U ≤ 251*V^3 ∨ 9*K^2*Nat.pow 1000 250*1000 ≤ a*V^3

instance (a b : ℕ) : Decidable (MomentCellF a b) := by unfold MomentCellF; infer_instance

theorem MomentCell_of_F {a b : ℕ} (h : MomentCellF a b) : MomentCell a b := by
  unfold MomentCellF at h
  unfold MomentCell
  simp only [momentNumF_eq _ _ (show 250 ≤ 251 by norm_num), Nat.pow_eq] at h
  exact h

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMomentCellsOne.lean =====
section
/-! Exact integer moment comparisons on the indicated radius intervals in thousandths. -/

namespace PlanePartition

set_option maxRecDepth 4000

theorem gammaCell000To056 : MomentCell 0 56 := MomentCell_of_F (by decide +kernel)
theorem gammaCell056To124 : MomentCell 56 124 := MomentCell_of_F (by decide +kernel)
theorem gammaCell124To197 : MomentCell 124 197 := MomentCell_of_F (by decide +kernel)
theorem gammaCell197To268 : MomentCell 197 268 := MomentCell_of_F (by decide +kernel)
theorem gammaCell268To333 : MomentCell 268 333 := MomentCell_of_F (by decide +kernel)
theorem gammaCell333To392 : MomentCell 333 392 := MomentCell_of_F (by decide +kernel)
theorem gammaCell392To443 : MomentCell 392 443 := MomentCell_of_F (by decide +kernel)
theorem gammaCell443To488 : MomentCell 443 488 := MomentCell_of_F (by decide +kernel)
theorem gammaCell488To527 : MomentCell 488 527 := MomentCell_of_F (by decide +kernel)
theorem gammaCell527To561 : MomentCell 527 561 := MomentCell_of_F (by decide +kernel)
theorem gammaCell561To590 : MomentCell 561 590 := MomentCell_of_F (by decide +kernel)
theorem gammaCell590To616 : MomentCell 590 616 := MomentCell_of_F (by decide +kernel)
theorem gammaCell616To638 : MomentCell 616 638 := MomentCell_of_F (by decide +kernel)
theorem gammaCell638To658 : MomentCell 638 658 := MomentCell_of_F (by decide +kernel)
theorem gammaCell658To675 : MomentCell 658 675 := MomentCell_of_F (by decide +kernel)
theorem gammaCell675To690 : MomentCell 675 690 := MomentCell_of_F (by decide +kernel)
theorem gammaCell690To703 : MomentCell 690 703 := MomentCell_of_F (by decide +kernel)
theorem gammaCell703To715 : MomentCell 703 715 := MomentCell_of_F (by decide +kernel)
theorem gammaCell715To725 : MomentCell 715 725 := MomentCell_of_F (by decide +kernel)
theorem gammaCell725To734 : MomentCell 725 734 := MomentCell_of_F (by decide +kernel)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMomentCellsTwo.lean =====
section
/-! Exact integer moment comparisons on the indicated radius intervals in thousandths. -/

namespace PlanePartition

set_option maxRecDepth 4000

theorem gammaCell734To742 : MomentCell 734 742 := MomentCell_of_F (by decide +kernel)
theorem gammaCell742To749 : MomentCell 742 749 := MomentCell_of_F (by decide +kernel)
theorem gammaCell749To756 : MomentCell 749 756 := MomentCell_of_F (by decide +kernel)
theorem gammaCell756To762 : MomentCell 756 762 := MomentCell_of_F (by decide +kernel)
theorem gammaCell762To767 : MomentCell 762 767 := MomentCell_of_F (by decide +kernel)
theorem gammaCell767To772 : MomentCell 767 772 := MomentCell_of_F (by decide +kernel)
theorem gammaCell772To776 : MomentCell 772 776 := MomentCell_of_F (by decide +kernel)
theorem gammaCell776To780 : MomentCell 776 780 := MomentCell_of_F (by decide +kernel)
theorem gammaCell780To784 : MomentCell 780 784 := MomentCell_of_F (by decide +kernel)
theorem gammaCell784To787 : MomentCell 784 787 := MomentCell_of_F (by decide +kernel)
theorem gammaCell787To790 : MomentCell 787 790 := MomentCell_of_F (by decide +kernel)
theorem gammaCell790To793 : MomentCell 790 793 := MomentCell_of_F (by decide +kernel)
theorem gammaCell793To795 : MomentCell 793 795 := MomentCell_of_F (by decide +kernel)
theorem gammaCell795To797 : MomentCell 795 797 := MomentCell_of_F (by decide +kernel)
theorem gammaCell797To799 : MomentCell 797 799 := MomentCell_of_F (by decide +kernel)
theorem gammaCell799To801 : MomentCell 799 801 := MomentCell_of_F (by decide +kernel)
theorem gammaCell801To803 : MomentCell 801 803 := MomentCell_of_F (by decide +kernel)
theorem gammaCell803To804 : MomentCell 803 804 := MomentCell_of_F (by decide +kernel)
theorem gammaCell804To805 : MomentCell 804 805 := MomentCell_of_F (by decide +kernel)
theorem gammaCell805To806 : MomentCell 805 806 := MomentCell_of_F (by decide +kernel)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMomentCellsThree.lean =====
section
/-! Exact integer moment comparisons on the indicated radius intervals in thousandths. -/

namespace PlanePartition

set_option maxRecDepth 4000

theorem gammaCell806To807 : MomentCell 806 807 := MomentCell_of_F (by decide +kernel)
theorem gammaCell807To808 : MomentCell 807 808 := MomentCell_of_F (by decide +kernel)
theorem gammaCell808To809 : MomentCell 808 809 := MomentCell_of_F (by decide +kernel)
theorem gammaCell809To810 : MomentCell 809 810 := MomentCell_of_F (by decide +kernel)
theorem gammaCell810To812 : MomentCell 810 812 := MomentCell_of_F (by decide +kernel)
theorem gammaCell812To814 : MomentCell 812 814 := MomentCell_of_F (by decide +kernel)
theorem gammaCell814To816 : MomentCell 814 816 := MomentCell_of_F (by decide +kernel)
theorem gammaCell816To819 : MomentCell 816 819 := MomentCell_of_F (by decide +kernel)
theorem gammaCell819To822 : MomentCell 819 822 := MomentCell_of_F (by decide +kernel)
theorem gammaCell822To826 : MomentCell 822 826 := MomentCell_of_F (by decide +kernel)
theorem gammaCell826To831 : MomentCell 826 831 := MomentCell_of_F (by decide +kernel)
theorem gammaCell831To836 : MomentCell 831 836 := MomentCell_of_F (by decide +kernel)
theorem gammaCell836To842 : MomentCell 836 842 := MomentCell_of_F (by decide +kernel)
theorem gammaCell842To849 : MomentCell 842 849 := MomentCell_of_F (by decide +kernel)
theorem gammaCell849To857 : MomentCell 849 857 := MomentCell_of_F (by decide +kernel)
theorem gammaCell857To866 : MomentCell 857 866 := MomentCell_of_F (by decide +kernel)
theorem gammaCell866To876 : MomentCell 866 876 := MomentCell_of_F (by decide +kernel)
theorem gammaCell876To887 : MomentCell 876 887 := MomentCell_of_F (by decide +kernel)
theorem gammaCell887To899 : MomentCell 887 899 := MomentCell_of_F (by decide +kernel)
theorem gammaCell899To900 : MomentCell 899 900 := MomentCell_of_F (by decide +kernel)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionLargeRadius.lean =====
section
/-! An unconditional third-moment bound for saddle radii at least nine tenths. -/

namespace PlanePartition

open Finset

private theorem geometric_cube {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 3 * r ^ k = r * (1 + 4*r + r^2) / (1-r)^4 := by
  exact pp_geometric_pow3 hr hr'

private theorem geometric_fourth {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 4 * r ^ k = r * (1 + 11*r + 11*r^2 + r^3) / (1-r)^5 := by
  exact pp_geometric_pow4 hr hr'

theorem variance_ge_geometric {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    r * (1 + 4*r + r^2) / (1-r)^4 ≤ moment 1 r := by
  rw [← geometric_cube hr hr']
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  apply (summable_pow_mul_geometric_of_norm_lt_one 3 hnorm).tsum_le_tsum _ (moment_summable 1 hr hr')
  intro k
  have h : (k : ℝ)^2 ≤ divisorSquareSum k := by exact_mod_cast divisorSquareSum_lower k
  simp only [momentTerm, pow_one]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem thirdMoment_le_geometric {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    moment 2 r ≤ (33/20) * (r * (1 + 11*r + 11*r^2 + r^3) / (1-r)^5) := by
  rw [← geometric_fourth hr hr', ← tsum_mul_left]
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  apply (moment_summable 2 hr hr').tsum_le_tsum _ ((summable_pow_mul_geometric_of_norm_lt_one 4 hnorm).mul_left _)
  intro k
  unfold momentTerm
  rw [← mul_assoc (33 / 20 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  nlinarith only [mul_le_mul_of_nonneg_left (divisorSquareSum_upper k) (sq_nonneg (k : ℝ))]

theorem largeRadius_thirdMoment {x r : ℝ} (hx : 1 ≤ x) (hr : (9/10 : ℝ) ≤ r) (hr' : r < 1) :
    9 * (x * moment 2 r)^2 ≤ (x * moment 1 r)^3 := by
  have hx₀ : 0 < x := by linarith
  have hr₀ : 0 < r := by linarith
  have hd : 0 < 1-r := by linarith
  have hd' : (1-r)^2 ≤ (1/10 : ℝ)^2 := by gcongr; linarith
  have hpoly : 541/100 ≤ 1+4*r+r^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ r - 9/10) (by linarith : 0 ≤ r + 9/10)]
  have hpoly' : 1+11*r+11*r^2+r^3 ≤ 24 := by
    have h₂ : r^2 ≤ (1 : ℝ)^2 := by gcongr
    have h₃ : r^3 ≤ (1 : ℝ)^3 := by gcongr
    linarith
  have hK : x * moment 2 r ≤ (x*r) * ((33/20)*24) / (1-r)^5 := by
    calc
      _ ≤ x * ((33/20) * (r * (1+11*r+11*r^2+r^3)/(1-r)^5)) :=
        mul_le_mul_of_nonneg_left (thirdMoment_le_geometric hr₀.le hr') hx₀.le
      _ ≤ x * ((33/20) * (r * 24 / (1-r)^5)) := by gcongr
      _ = _ := by ring
  have hV : (x*r) * (541/100) / (1-r)^4 ≤ x * moment 1 r := by
    calc
      _ = x * (r * (541/100) / (1-r)^4) := by ring
      _ ≤ x * (r * (1+4*r+r^2) / (1-r)^4) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (variance_ge_geometric hr₀.le hr') hx₀.le
  have hrx : 9/10 ≤ x*r := hr.trans (le_mul_of_one_le_left hr₀.le hx)
  have hnum : 9*((33/20 : ℝ)*24)^2*(1-r)^2 ≤ (x*r)*(541/100)^3 := by nlinarith only [hd', hrx]
  have hK₀ : 0 ≤ x * moment 2 r := mul_nonneg hx₀.le (tsum_nonneg (fun k => momentTerm_nonneg 2 k hr₀.le))
  calc
    _ ≤ 9 * ((x*r) * ((33/20)*24) / (1-r)^5)^2 := by gcongr
    _ ≤ ((x*r)*(541/100)/(1-r)^4)^3 := by
      have hmul := mul_le_mul_of_nonneg_left hnum (sq_nonneg (x*r))
      calc
        _ = ((x*r)^2*(9*((33/20)*24)^2*(1-r)^2))/(1-r)^12 := by field_simp [hd.ne']
        _ ≤ ((x*r)^2*((x*r)*(541/100)^3))/(1-r)^12 := div_le_div_of_nonneg_right hmul (pow_nonneg hd.le _)
        _ = _ := by field_simp [hd.ne']
    _ ≤ _ := by gcongr

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionPowerSeries.lean =====
section
/-! Absolute Cauchy products for the original plane-partition generating series. -/

namespace PlanePartition

open Finset PowerSeries
open scoped PowerSeries

section Evaluation

variable {S : Type*} [NormedCommRing S] [Algebra ℝ S]

noncomputable def weightedCoefficient (p : ℝ⟦X⟧) (z : S) (n : ℕ) : S :=
  algebraMap ℝ S (coeff n p) * z ^ n

theorem weightedCoefficient_mul (p q : ℝ⟦X⟧) (z : S) (n : ℕ) :
    weightedCoefficient (p * q) z n = ∑ ij ∈ antidiagonal n,
      weightedCoefficient p z ij.1 * weightedCoefficient q z ij.2 := by
  rw [weightedCoefficient, coeff_mul, map_sum, sum_mul]
  apply sum_congr rfl
  intro ij hij
  rw [map_mul, ← mem_antidiagonal.mp hij, pow_add]
  unfold weightedCoefficient
  ring

theorem weightedCoefficient_pow [CompleteSpace S] (p : ℝ⟦X⟧) (z : S)
    (hs : Summable fun k => ‖weightedCoefficient p z k‖) (m : ℕ) :
    Summable (fun k => ‖weightedCoefficient (p ^ m) z k‖) ∧
      ∑' k, weightedCoefficient (p ^ m) z k = (∑' k, weightedCoefficient p z k) ^ m := by
  induction m with
  | zero =>
    have one (k : ℕ) : weightedCoefficient (1 : ℝ⟦X⟧) z k = if k = 0 then 1 else 0 := by
      by_cases h : k = 0 <;> simp [weightedCoefficient, coeff_one, h]
    simp only [pow_zero, one, apply_ite, norm_zero]
    exact ⟨(hasSum_ite_eq 0 ‖(1 : S)‖).summable, tsum_ite_eq ..⟩
  | succ m ih =>
    constructor
    · simp only [pow_succ, weightedCoefficient_mul]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm ih.1 hs
    · rw [pow_succ, pow_succ, ← ih.2, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 hs]
      simp only [weightedCoefficient_mul]

end Evaluation

theorem exponentSeries_coeff_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ coeff k (exponentSeries x) := by
  simp only [exponentSeries, coeff_mk]
  split <;> positivity

theorem exponentSeries_pow_coeff_nonneg {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    0 ≤ coeff n (exponentSeries x ^ m) := by
  induction m generalizing n with
  | zero => simp only [pow_zero, coeff_one]; split <;> positivity
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact sum_nonneg (fun p _ => mul_nonneg (ih p.1) (exponentSeries_coeff_nonneg hx p.2))

theorem planePartition_tsum_coeff (x : ℝ) (n : ℕ) :
    planePartition x n = ∑' m : ℕ, (m.factorial : ℝ)⁻¹ * coeff n (exponentSeries x ^ m) := by
  have hc : PowerSeries.HasSubst (exponentSeries x) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [exponentSeries])
  rw [planePartition, coeff_subst' hc, ← tsum_eq_finsum (L := .unconditional ℕ) (coeff_subst_finite' hc (PowerSeries.exp ℝ) n)]
  simp [coeff_exp]

theorem exponent_weighted_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (m n : ℕ) :
    0 ≤ weightedCoefficient (exponentSeries x ^ m) r n :=
  mul_nonneg (exponentSeries_pow_coeff_nonneg hx m n) (pow_nonneg hr _)

end PlanePartition
end

-- ===== from lean/Conjectures/OrdinaryDarcaisCentral.lean =====
section
/-! The central lower integral in the ordinary D’Arcais Fourier estimate. -/

namespace OrdinaryDarcais

open Real Finset Set
open scoped Interval

private noncomputable def expTrunc (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), y ^ k / (k.factorial : ℝ)

private theorem expTrunc_deriv (n : ℕ) (y : ℝ) :
    HasDerivAt (expTrunc (n + 1)) (expTrunc n y) y := by
  have hsplit (x : ℝ) : expTrunc (n + 1) x =
      (∑ k ∈ range (n + 1), x ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    rw [expTrunc, Finset.sum_range_succ']
    simp
  have hd k : HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1).factorial : ℝ))
      (y ^ k / (k.factorial : ℝ)) y := by
    have h := ((hasDerivAt_id y).fun_pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    rw [id_eq, Nat.add_sub_cancel, mul_one] at h
    refine h.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul,
      mul_div_mul_left _ _ (show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
  rw [show expTrunc (n + 1) = _ from funext hsplit]
  exact (HasDerivAt.fun_sum (fun k _ => hd k)).add_const 1

private noncomputable def signedRemainder (n : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (expTrunc n (-y) - exp (-y))

private theorem signedRemainder_deriv (n : ℕ) (y : ℝ) :
    HasDerivAt (signedRemainder (n + 1)) (signedRemainder n y) y := by
  have h₁ := (expTrunc_deriv n (-y)).comp y (hasDerivAt_neg y)
  have h₂ := (hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  refine ((h₁.sub h₂).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv ?_
  simp only [signedRemainder, pow_succ]
  ring

private theorem signedRemainder_zero (n : ℕ) : signedRemainder n 0 = 0 := by
  rw [signedRemainder, neg_zero, exp_zero, expTrunc]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

private theorem signedRemainder_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ signedRemainder n y := by
  induction n generalizing y with
  | zero =>
    simpa [signedRemainder, expTrunc] using (exp_le_one_iff.mpr (neg_nonpos.mpr hy))
  | succ n ih =>
    have hm : MonotoneOn (signedRemainder (n + 1)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact fun z _ => (signedRemainder_deriv n z).continuousAt.continuousWithinAt
      · exact fun z _ => (signedRemainder_deriv n z).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        rw [(signedRemainder_deriv n z).deriv]
        exact ih hz.le
    have hh := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show y ∈ Set.Ici 0 from hy) hy
    rwa [signedRemainder_zero] at hh

private theorem expTrunc11_le {y : ℝ} (hy : 0 ≤ y) :
    expTrunc 11 (-y) ≤ exp (-y) := by
  have h := signedRemainder_nonneg 11 hy
  norm_num [signedRemainder] at h
  linarith

/-- The explicit pointwise lower bound used on the central interval. -/
noncomputable def mainLower (u : ℝ) : ℝ :=
  (239 / 288) * (1 - 1 / 1503) * (u ^ 2 / 2) * exp (-(u ^ 2 / 2))

/-- The universal central lower integral exceeds the written rational threshold. -/
theorem central_lower_integral :
    (19 / 50 : ℝ) < ∫ u in (0 : ℝ)..2, mainLower u := by
  let c : ℝ := (239 / 288) * (1 - 1 / 1503)
  let terms := fun k (u : ℝ) =>
    (c * (-1) ^ k / (2 ^ (k + 1) * (k.factorial : ℝ))) * u ^ (2 * k + 2)
  have hEq (u : ℝ) :
      c * (u ^ 2 / 2) * expTrunc 11 (-(u ^ 2 / 2)) = ∑ k ∈ range 12, terms k u := by
    rw [expTrunc, mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp [terms]
    rw [show -(u ^ 2 / 2) = (-1 : ℝ) * (u ^ 2 / 2) by ring,
      mul_pow, div_pow, ← pow_mul, pow_add u, pow_succ (2 : ℝ) k]
    ring
  have hl : (19 / 50 : ℝ) < ∫ u in (0 : ℝ)..2, ∑ k ∈ range 12, terms k u := by
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [terms, intervalIntegral.integral_const_mul, integral_pow]
      norm_num [c, Finset.sum_range_succ, Nat.factorial]
    · intro k _
      exact (show Continuous (terms k) by dsimp [terms]; fun_prop).intervalIntegrable ..
  refine hl.trans_le (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun u _ => ?_))
  · exact (continuous_finsetSum _ fun k _ => (show Continuous (terms k) by dsimp [terms]; fun_prop)).intervalIntegrable ..
  · exact (show Continuous mainLower by unfold mainLower; fun_prop).intervalIntegrable ..
  · rw [← hEq u]
    exact mul_le_mul_of_nonneg_left (expTrunc11_le (by positivity)) (by dsimp [c]; positivity)

private theorem cosineDefect_lower {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - cos t := by
  let f (s : ℝ) := sin s - s + s ^ 3 / 6
  have hf (s : ℝ) : HasDerivAt f (cos s - 1 + s ^ 2 / 2) s := by
    refine (((hasDerivAt_sin s).sub (hasDerivAt_id s)).add
      (((hasDerivAt_id s).fun_pow 3).div_const 6)).congr_deriv ?_
    norm_num <;> ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s _ => (hf s).continuousAt.continuousWithinAt
    · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hf s).deriv]
      linarith [one_sub_sq_div_two_le_cos (x := s)]
  have hf₀ (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f s := by
    have hh := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show s ∈ Set.Ici 0 from hs) hs
    have hfzero : f 0 = 0 := by simp [f]
    rwa [hfzero] at hh
  let g (s : ℝ) := 1 - cos s - s ^ 2 / 2 + s ^ 4 / 24
  have hg (s : ℝ) : HasDerivAt g (f s) s := by
    refine ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_cos s)).sub
      (((hasDerivAt_id s).fun_pow 2).div_const 2)).add
      (((hasDerivAt_id s).fun_pow 4).div_const 24)).congr_deriv ?_
    norm_num [f] <;> ring
  have hmono' : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s _ => (hg s).continuousAt.continuousWithinAt
    · exact fun s _ => (hg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hg s).deriv]
      exact hf₀ s hs.le
  have hh := hmono' (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show t ∈ Set.Ici 0 from ht) ht
  change g 0 ≤ g t at hh
  simp only [g, cos_zero, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), zero_div, add_zero] at hh
  linarith

/-- The Fourier integrand in the variable `u = t √V`, including its normalization. -/
noncomputable def normalizedIntegrand (V : ℝ) (A θ : ℝ → ℝ) (u : ℝ) : ℝ :=
  V * (1 - cos (u / sqrt V)) * exp (-A (u / sqrt V)) * cos (θ (u / sqrt V))

private theorem mainLower_le {V u : ℝ} {A θ : ℝ → ℝ} (hV : 501 ≤ V)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (hA : A (u / sqrt V) ≤ u ^ 2 / 2)
    (hθ : |θ (u / sqrt V)| ≤ (7 / 16) * u ^ 3 / 6) :
    mainLower u ≤ normalizedIntegrand V A θ u := by
  have hV₀ : 0 < V := by linarith
  have hs : 0 < sqrt V := sqrt_pos.mpr hV₀
  have ht : 0 ≤ u / sqrt V := div_nonneg hu hs.le
  have hsq : u ^ 2 ≤ 4 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have htsq : (u / sqrt V) ^ 2 ≤ 4 / 501 := by
    rw [div_pow, sq_sqrt hV₀.le, div_le_div_iff₀ hV₀ (by norm_num : (0 : ℝ) < 501)]
    linarith
  have hdef : (u ^ 2 / 2) * (1 - 1 / 1503) ≤ V * (1 - cos (u / sqrt V)) := by
    have htV : V * (u / sqrt V) ^ 2 = u ^ 2 := by
      rw [div_pow, sq_sqrt hV₀.le, mul_div_cancel₀ _ hV₀.ne']
    have h := mul_le_mul_of_nonneg_left (cosineDefect_lower ht) hV₀.le
    have h₁ := mul_le_mul_of_nonneg_left htsq (sq_nonneg u)
    rw [show V * ((u / sqrt V) ^ 2 / 2 - (u / sqrt V) ^ 4 / 24) =
      (V * (u / sqrt V) ^ 2) / 2 - (V * (u / sqrt V) ^ 2) * (u / sqrt V) ^ 2 / 24 by ring,
      htV] at h
    linarith
  have hcub : u ^ 3 ≤ 8 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')]
  have habs : |θ (u / sqrt V)| ≤ 7 / 12 := by linarith
  have hθsq : (θ (u / sqrt V)) ^ 2 ≤ (7 / 12 : ℝ) ^ 2 := by
    rw [← sq_abs (θ (u / sqrt V))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcos : (239 / 288 : ℝ) ≤ cos (θ (u / sqrt V)) := by
    linarith [one_sub_sq_div_two_le_cos (x := θ (u / sqrt V))]
  have hexp : exp (-(u ^ 2 / 2)) ≤ exp (-A (u / sqrt V)) := exp_le_exp.mpr (neg_le_neg hA)
  have hh := mul_le_mul hdef hexp (exp_pos _).le
    (mul_nonneg hV₀.le (sub_nonneg.mpr (cos_le_one _)))
  have hh' := mul_le_mul hh hcos (by norm_num : (0 : ℝ) ≤ 239 / 288)
    (mul_nonneg (mul_nonneg hV₀.le (sub_nonneg.mpr (cos_le_one _))) (exp_pos _).le)
  simpa only [mainLower, normalizedIntegrand, mul_assoc, mul_left_comm, mul_comm] using hh'

/-- Under the variance and centered exponent bounds, the normalized Fourier
integral on `[0,2]` exceeds the threshold used by the written proof. -/
theorem central_fourier_bound {V : ℝ} {A θ : ℝ → ℝ} (hV : 501 ≤ V)
    (hAcont : Continuous A) (hθcont : Continuous θ)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) 2, A (u / sqrt V) ≤ u ^ 2 / 2)
    (hθ : ∀ u ∈ Set.Icc (0 : ℝ) 2, |θ (u / sqrt V)| ≤ (7 / 16) * u ^ 3 / 6) :
    (19 / 50 : ℝ) < ∫ u in (0 : ℝ)..2, normalizedIntegrand V A θ u := by
  refine central_lower_integral.trans_le (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_)
  · exact (show Continuous mainLower by unfold mainLower; fun_prop).intervalIntegrable ..
  · exact (show Continuous (normalizedIntegrand V A θ) by unfold normalizedIntegrand; fun_prop).intervalIntegrable ..
  · exact fun u hu => mainLower_le hV hu.1 hu.2 (hA u hu) (hθ u hu)

/-- The centered phase bound and a tail lower bound give a positive normalized
Fourier integral. The applied saddle estimates are supplied as hypotheses. -/
theorem normalized_fourier_pos_of_tail {V b : ℝ} {A θ : ℝ → ℝ} (hV : 501 ≤ V)
    (hAcont : Continuous A) (hθcont : Continuous θ)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) 2, A (u / sqrt V) ≤ u ^ 2 / 2)
    (hθ : ∀ u ∈ Set.Icc (0 : ℝ) (11 / 4), |θ (u / sqrt V)| ≤ (7 / 16) * u ^ 3 / 6)
    (htail : -(19 / 50 : ℝ) ≤ ∫ u in (11 / 4 : ℝ)..b, normalizedIntegrand V A θ u) :
    0 < ∫ u in (0 : ℝ)..b, normalizedIntegrand V A θ u := by
  let f := normalizedIntegrand V A θ
  have hcont : Continuous f := by unfold f normalizedIntegrand; fun_prop
  have hcentral := central_fourier_bound hV hAcont hθcont hA
    (fun u hu => hθ u ⟨hu.1, hu.2.trans (by norm_num)⟩)
  have hmiddle : 0 ≤ ∫ u in (2 : ℝ)..(11 / 4 : ℝ), f u := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    have hu₀ : 0 ≤ u := by linarith [hu.1]
    have huc := pow_le_pow_left₀ hu₀ hu.2 3
    have hphase := hθ u ⟨hu₀, hu.2⟩
    have hcos : 0 ≤ cos (θ (u / sqrt V)) := by
      apply cos_nonneg_of_mem_Icc
      apply abs_le.mp
      norm_num at huc
      linarith [pi_gt_d2]
    have hdef : 0 ≤ 1 - cos (u / sqrt V) := sub_nonneg.mpr (cos_le_one _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hdef) (exp_pos _).le) hcos
  change 0 < ∫ u in (0 : ℝ)..b, f u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (11 / 4)) (hcont.intervalIntegrable (11 / 4) b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 2) (hcont.intervalIntegrable 2 (11 / 4))]
  change 19 / 50 < ∫ u in (0 : ℝ)..2, f u at hcentral
  change -(19 / 50 : ℝ) ≤ ∫ u in (11 / 4 : ℝ)..b, f u at htail
  linarith

end OrdinaryDarcais
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionFourierCentral.lean =====
section
/-! The central Fourier contribution for the divisor-square saddle, including
the variance threshold 251 and the remaining tail threshold two fifths. -/

namespace PlanePartition

open Real Finset Set
open scoped Interval
open OrdinaryDarcais (normalizedIntegrand)

noncomputable def mainLower (u : ℝ) : ℝ :=
  (73 / 81) * (1 - 1 / 753) * (u ^ 2 / 2) * exp (-(u ^ 2 / 2))

theorem central_lower_integral :
    (2 / 5 : ℝ) < ∫ u in (0 : ℝ)..2, mainLower u := by
  let c : ℝ := ((73 / 81) * (1 - 1 / 753)) / ((239 / 288) * (1 - 1 / 1503))
  have h (u : ℝ) : mainLower u = c * OrdinaryDarcais.mainLower u := by
    unfold mainLower OrdinaryDarcais.mainLower c
    ring
  simp_rw [h, intervalIntegral.integral_const_mul]
  exact lt_trans (by norm_num [c] : (2 / 5 : ℝ) < c * (19 / 50))
    (mul_lt_mul_of_pos_left OrdinaryDarcais.central_lower_integral (by norm_num [c]))

/-- Integrating the cubic lower bound for sine gives the quartic lower bound. -/
theorem cosineDefect_lower {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - cos t := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := t) ht
    ((show Continuous (fun s : ℝ => s - s ^ 3 / 6) by fun_prop).intervalIntegrable ..)
    (continuous_sin.intervalIntegrable ..)
    (fun s hs => (lt_or_eq_of_le hs.1).elim (fun h => (sin_gt_sub_cube h).le) (fun h => by simp [← h]))
  rw [intervalIntegral.integral_sub (f := fun s : ℝ => s) (g := fun s => s ^ 3 / 6) (continuous_id.intervalIntegrable ..)
    ((show Continuous (fun s : ℝ => s ^ 3 / 6) by fun_prop).intervalIntegrable ..),
    integral_id, intervalIntegral.integral_div, integral_pow, integral_sin, cos_zero] at h
  norm_num at h
  linarith

private theorem mainLower_le {V u : ℝ} {A θ : ℝ → ℝ} (hV : 251 ≤ V)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (hA : A (u / sqrt V) ≤ u ^ 2 / 2)
    (hθ : |θ (u / sqrt V)| ≤ (1 / 3) * u ^ 3 / 6) :
    mainLower u ≤ normalizedIntegrand V A θ u := by
  have hV₀ : 0 < V := by linarith
  have hs : 0 < sqrt V := sqrt_pos.mpr hV₀
  have ht : 0 ≤ u / sqrt V := div_nonneg hu hs.le
  have hsq : u ^ 2 ≤ 4 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  have htsq : (u / sqrt V) ^ 2 ≤ 4 / 251 := by
    rw [div_pow, sq_sqrt hV₀.le, div_le_div_iff₀ hV₀ (by norm_num : (0 : ℝ) < 251)]
    linarith
  have hdef : (u ^ 2 / 2) * (1 - 1 / 753) ≤ V * (1 - cos (u / sqrt V)) := by
    have htV : V * (u / sqrt V) ^ 2 = u ^ 2 := by
      rw [div_pow, sq_sqrt hV₀.le, mul_div_cancel₀ _ hV₀.ne']
    have h := mul_le_mul_of_nonneg_left (cosineDefect_lower ht) hV₀.le
    have h₁ := mul_le_mul_of_nonneg_left htsq (sq_nonneg u)
    rw [show V * ((u / sqrt V) ^ 2 / 2 - (u / sqrt V) ^ 4 / 24) =
      (V * (u / sqrt V) ^ 2) / 2 - (V * (u / sqrt V) ^ 2) * (u / sqrt V) ^ 2 / 24 by ring,
      htV] at h
    linarith
  have hcub : u ^ 3 ≤ 8 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')]
  have habs : |θ (u / sqrt V)| ≤ 4 / 9 := by linarith
  have hθsq : (θ (u / sqrt V)) ^ 2 ≤ (4 / 9 : ℝ) ^ 2 := by
    rw [← sq_abs (θ (u / sqrt V))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcos : (73 / 81 : ℝ) ≤ cos (θ (u / sqrt V)) := by
    linarith [one_sub_sq_div_two_le_cos (x := θ (u / sqrt V))]
  have hexp : exp (-(u ^ 2 / 2)) ≤ exp (-A (u / sqrt V)) := exp_le_exp.mpr (neg_le_neg hA)
  have hh := mul_le_mul hdef hexp (exp_pos _).le
    (mul_nonneg hV₀.le (sub_nonneg.mpr (cos_le_one _)))
  have hh' := mul_le_mul hh hcos (by norm_num : (0 : ℝ) ≤ 73 / 81)
    (mul_nonneg (mul_nonneg hV₀.le (sub_nonneg.mpr (cos_le_one _))) (exp_pos _).le)
  simpa only [mainLower, normalizedIntegrand, mul_assoc, mul_left_comm, mul_comm] using hh'

/-- Under the variance and centered exponent bounds, the normalized Fourier
integral on `[0,2]` exceeds the threshold used by the written proof. -/
theorem central_fourier_bound {V : ℝ} {A θ : ℝ → ℝ} (hV : 251 ≤ V)
    (hAcont : Continuous A) (hθcont : Continuous θ)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) 2, A (u / sqrt V) ≤ u ^ 2 / 2)
    (hθ : ∀ u ∈ Set.Icc (0 : ℝ) 2, |θ (u / sqrt V)| ≤ (1 / 3) * u ^ 3 / 6) :
    (2 / 5 : ℝ) < ∫ u in (0 : ℝ)..2, normalizedIntegrand V A θ u := by
  refine central_lower_integral.trans_le (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_)
  · exact (show Continuous mainLower by unfold mainLower; fun_prop).intervalIntegrable ..
  · exact (show Continuous (normalizedIntegrand V A θ) by unfold normalizedIntegrand; fun_prop).intervalIntegrable ..
  · exact fun u hu => mainLower_le hV hu.1 hu.2 (hA u hu) (hθ u hu)

/-- The centered phase bound and a tail lower bound give a positive normalized
Fourier integral. The applied saddle estimates are supplied as hypotheses. -/
theorem normalized_fourier_pos_of_tail {V b : ℝ} {A θ : ℝ → ℝ} (hV : 251 ≤ V)
    (hAcont : Continuous A) (hθcont : Continuous θ)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) 2, A (u / sqrt V) ≤ u ^ 2 / 2)
    (hθ : ∀ u ∈ Set.Icc (0 : ℝ) (3), |θ (u / sqrt V)| ≤ (1 / 3) * u ^ 3 / 6)
    (htail : -(2 / 5 : ℝ) ≤ ∫ u in (3 : ℝ)..b, normalizedIntegrand V A θ u) :
    0 < ∫ u in (0 : ℝ)..b, normalizedIntegrand V A θ u := by
  let f := normalizedIntegrand V A θ
  have hcont : Continuous f := by unfold f normalizedIntegrand; fun_prop
  have hcentral := central_fourier_bound hV hAcont hθcont hA
    (fun u hu => hθ u ⟨hu.1, hu.2.trans (by norm_num)⟩)
  have hmiddle : 0 ≤ ∫ u in (2 : ℝ)..(3 : ℝ), f u := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    have hu₀ : 0 ≤ u := by linarith [hu.1]
    have huc := pow_le_pow_left₀ hu₀ hu.2 3
    have hphase := hθ u ⟨hu₀, hu.2⟩
    have hcos : 0 ≤ cos (θ (u / sqrt V)) := by
      apply cos_nonneg_of_mem_Icc
      apply abs_le.mp
      norm_num at huc
      linarith [pi_gt_d2]
    have hdef : 0 ≤ 1 - cos (u / sqrt V) := sub_nonneg.mpr (cos_le_one _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hdef) (exp_pos _).le) hcos
  change 0 < ∫ u in (0 : ℝ)..b, f u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (3)) (hcont.intervalIntegrable (3) b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 2) (hcont.intervalIntegrable 2 (3))]
  change 2 / 5 < ∫ u in (0 : ℝ)..2, f u at hcentral
  change -(2 / 5 : ℝ) ≤ ∫ u in (3 : ℝ)..b, f u at htail
  linarith

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionFourier.lean =====
section
/-! Damping and centered phase of the Fourier transform at a positive radius. -/

namespace PlanePartition

open Real

noncomputable def intensity (x r : ℝ) (k : ℕ) : ℝ :=
  x * (divisorSquareSum k : ℝ) * r ^ k / k

private theorem intensity_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ intensity x r k := by unfold intensity; positivity

theorem intensity_summable {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (intensity x r) := by
  refine Summable.of_nonneg_of_le (intensity_nonneg hx hr) (fun k => ?_) ((moment_summable 0 hr hr').mul_left x)
  cases k with
  | zero => simp [intensity, momentTerm, divisorSquareSum]
  | succ k =>
    simp only [intensity, momentTerm, pow_zero, one_mul, ← mul_assoc]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))

theorem intensity_mul_power (x r : ℝ) (k j : ℕ) :
    intensity x r k * (k : ℝ) ^ (j + 1) = x * momentTerm j k r := by
  by_cases hk : k = 0
  · simp [hk, intensity, momentTerm, divisorSquareSum]
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold intensity momentTerm
  rw [pow_succ]
  field_simp

noncomputable def damping (x r t : ℝ) : ℝ :=
  ∑' k : ℕ, intensity x r k * (1 - cos (k * t))

noncomputable def phase (x r t : ℝ) : ℝ :=
  (∑' k : ℕ, intensity x r k * sin (k * t)) - x * moment 0 r * t

private theorem damping_norm {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (k : ℕ) (t : ℝ) :
    ‖intensity x r k * (1 - cos (k * t))‖ ≤ 2 * intensity x r k := by
  have hi := intensity_nonneg hx hr k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi (sub_nonneg.mpr (cos_le_one _)))]
  nlinarith only [mul_nonneg hi (by linarith [neg_one_le_cos ((k : ℝ) * t)] : 0 ≤ 1 + cos ((k : ℝ) * t))]

private theorem sine_norm {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (k : ℕ) (t : ℝ) :
    ‖intensity x r k * sin (k * t)‖ ≤ intensity x r k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (intensity_nonneg hx hr k)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one ((k : ℝ) * t)) (intensity_nonneg hx hr k)

theorem damping_continuous {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (damping x r) :=
  continuous_tsum (fun k => by fun_prop) ((intensity_summable hx hr hr').mul_left 2) (damping_norm hx hr)

theorem phase_continuous {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (phase x r) := by
  unfold phase
  exact (continuous_tsum (fun k => by fun_prop) (intensity_summable hx hr hr') (sine_norm hx hr)).sub
    (continuous_const.mul continuous_id)

theorem damping_bound {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    damping x r t ≤ (x * moment 1 r) * t ^ 2 / 2 := by
  have hI := intensity_summable hx hr hr'
  have hD : Summable (fun k : ℕ => intensity x r k * (1 - cos (k * t))) :=
    (hI.mul_left 2).of_norm_bounded (fun k => damping_norm hx hr k t)
  have hM := ((moment_summable 1 hr hr').mul_left x).mul_right (t ^ 2 / 2)
  have h (k : ℕ) : intensity x r k * (1 - cos (k * t)) ≤
      (x * momentTerm 1 k r) * (t ^ 2 / 2) := by
    rw [← intensity_mul_power x r k 1]
    calc
      _ ≤ intensity x r k * (((k : ℝ) * t) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [one_sub_sq_div_two_le_cos (x := (k : ℝ) * t)]) (intensity_nonneg hx hr k)
      _ = _ := by ring
  have hs := hD.tsum_le_tsum h hM
  simpa only [damping, moment, tsum_mul_right, tsum_mul_left, mul_div_assoc] using hs

theorem phase_bound {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    |phase x r t| ≤ (x * moment 2 r) * |t| ^ 3 / 6 := by
  have hI := intensity_summable hx hr hr'
  have hS : Summable (fun k : ℕ => intensity x r k * sin (k * t)) :=
    hI.of_norm_bounded (fun k => sine_norm hx hr k t)
  have hM := ((moment_summable 0 hr hr').mul_left x).mul_right t
  have hK := ((moment_summable 2 hr hr').mul_left x).mul_right (|t| ^ 3 / 6)
  have hEq : phase x r t = ∑' k : ℕ,
      (intensity x r k * sin (k * t) - (x * momentTerm 0 k r) * t) := by
    rw [hS.tsum_sub hM]
    simp only [phase, moment, tsum_mul_right, tsum_mul_left]
  have h (k : ℕ) : ‖intensity x r k * sin (k * t) - (x * momentTerm 0 k r) * t‖ ≤
      (x * momentTerm 2 k r) * (|t| ^ 3 / 6) := by
    rw [← intensity_mul_power x r k 0, ← intensity_mul_power x r k 2]
    simp only [Nat.zero_add, pow_one, Nat.reduceAdd, Real.norm_eq_abs, mul_assoc, ← mul_sub,
      abs_mul, abs_of_nonneg (intensity_nonneg hx hr k)]
    have hs := abs_sub_sin_le ((k : ℝ) * t)
    rw [abs_sub_comm ((k : ℝ) * t)] at hs
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) by positivity)] at hs
    calc
      _ ≤ intensity x r k * (((k : ℝ) * |t|) ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left hs (intensity_nonneg hx hr k)
      _ = _ := by ring
  rw [hEq, ← Real.norm_eq_abs]
  have hs := tsum_of_norm_bounded hK.hasSum h
  simpa only [moment, tsum_mul_right, tsum_mul_left, mul_div_assoc] using hs

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionCharacteristic.lean =====
section
/-! Absolute evaluation of the original exponential generating product at every
complex point in the open unit disk. -/

namespace PlanePartition

open PowerSeries

theorem weighted_exponent (x r : ℝ) (n : ℕ) :
    weightedCoefficient (exponentSeries x) r n = intensity x r n := by
  by_cases hn : n = 0
  · simp [weightedCoefficient, exponentSeries, intensity, hn]
  · simp [weightedCoefficient, exponentSeries, intensity, hn]
    ring

private theorem norm_pow_weight {x : ℝ} (hx : 0 ≤ x) (z : ℂ) (m n : ℕ) :
    ‖weightedCoefficient (exponentSeries x ^ m) z n‖ =
      weightedCoefficient (exponentSeries x ^ m) ‖z‖ n := by
  simp [weightedCoefficient, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (exponentSeries_pow_coeff_nonneg hx m n)]

private theorem norm_exponent_weight {x : ℝ} (hx : 0 ≤ x) (z : ℂ) (n : ℕ) :
    ‖weightedCoefficient (exponentSeries x) z n‖ = intensity x ‖z‖ n := by
  simpa only [pow_one, weighted_exponent] using norm_pow_weight hx z 1 n

private theorem real_exponent_summable {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun n => ‖weightedCoefficient (exponentSeries x) r n‖ := by
  have hi (k : ℕ) : 0 ≤ intensity x r k := by unfold intensity; positivity
  simpa only [weighted_exponent, Real.norm_eq_abs, abs_of_nonneg (hi _)] using intensity_summable hx hr hr'

private noncomputable def majorant (x r : ℝ) (p : ℕ × ℕ) : ℝ :=
  weightedCoefficient (exponentSeries x ^ p.1) r p.2 / p.1.factorial

private theorem majorant_summable {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (majorant x r) := by
  have hs := weightedCoefficient_pow (exponentSeries x) r (real_exponent_summable hx hr hr')
  apply (summable_prod_of_nonneg (f := majorant x r) (fun p =>
    div_nonneg (exponent_weighted_nonneg hx hr p.1 p.2) (by positivity))).2
  constructor
  · intro m
    change Summable (fun n => weightedCoefficient (exponentSeries x ^ m) r n / (m.factorial : ℝ))
    exact ((hs m).1.of_norm).div_const (m.factorial : ℝ)
  · change Summable (fun m : ℕ => ∑' n, weightedCoefficient (exponentSeries x ^ m) r n / (m.factorial : ℝ))
    simp only [tsum_div_const, (hs _).2]
    exact (NormedSpace.expSeries_div_hasSum_exp _).summable

private noncomputable def complexTerm (x : ℝ) (z : ℂ) (m n : ℕ) : ℂ :=
  weightedCoefficient (exponentSeries x ^ m) z n / m.factorial

private theorem complexTerm_summable {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (Function.uncurry (complexTerm x z)) := by
  apply Summable.of_norm
  have h := majorant_summable hx (norm_nonneg z) hz
  convert h using 1
  funext p
  simp only [Function.uncurry, complexTerm, norm_div, Complex.norm_natCast, norm_pow_weight hx,
    majorant]

private theorem complexTerm_coeff (x : ℝ) (z : ℂ) (n : ℕ) :
    ∑' m : ℕ, complexTerm x z m n = (planePartition x n : ℂ) * z ^ n := by
  rw [planePartition_tsum_coeff, Complex.ofReal_tsum, ← tsum_mul_right]
  congr 1
  funext m
  simp [complexTerm, weightedCoefficient, div_eq_mul_inv]
  ring

/-- The formal coefficients and the analytic exponential agree throughout the unit disk. -/
theorem planePartition_hasSum {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (planePartition x n : ℂ) * z ^ n)
      (Complex.exp (∑' n, weightedCoefficient (exponentSeries x) z n)) := by
  have h := complexTerm_summable hx hz
  have hbase : Summable fun n => ‖weightedCoefficient (exponentSeries x) z n‖ := by
    simpa only [norm_exponent_weight hx] using intensity_summable hx (norm_nonneg z) hz
  have hs := weightedCoefficient_pow (exponentSeries x) z hbase
  have hrow (m : ℕ) : ∑' n, complexTerm x z m n =
      (∑' n, weightedCoefficient (exponentSeries x) z n) ^ m / m.factorial := by
    simp only [complexTerm, tsum_div_const, (hs m).2]
  have hconv : Summable (fun n => (planePartition x n : ℂ) * z ^ n) := by
    have hh : Summable fun n => ∑' m, complexTerm x z m n := h.prod_symm.prod
    simpa only [complexTerm_coeff] using hh
  apply hconv.hasSum_iff.mpr
  simp_rw [← complexTerm_coeff, h.tsum_comm, hrow]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionFourierSign.lean =====
section
/-! Apply the normalized central integral to the actual divisor-square means and phases. -/

namespace PlanePartition

open Real
open scoped Interval
open OrdinaryDarcais (normalizedIntegrand)

theorem mean_le_variance {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    moment 0 r ≤ moment 1 r := by
  apply (moment_summable 0 hr hr').tsum_le_tsum _ (moment_summable 1 hr hr')
  intro k
  cases k with
  | zero => simp [momentTerm, divisorSquareSum]
  | succ k =>
    unfold momentTerm
    simp only [pow_zero, pow_one, one_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    simpa using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      (Nat.cast_nonneg (divisorSquareSum (k + 1)) (α := ℝ))

/-- The normalized sign is positive once its third-moment and outer-tail bounds hold. -/
theorem positive_integral_at_saddle {x r n : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ n) (hsaddle : x * moment 0 r = n)
    (hγ : 9 * (x * moment 2 r) ^ 2 ≤ (x * moment 1 r) ^ 3)
    (htail : -(2 / 5 : ℝ) ≤ ∫ u in (3 : ℝ)..(π * sqrt (x * moment 1 r)),
      normalizedIntegrand (x * moment 1 r) (damping x r) (phase x r) u) :
    0 < ∫ u in (0 : ℝ)..(π * sqrt (x * moment 1 r)),
      normalizedIntegrand (x * moment 1 r) (damping x r) (phase x r) u := by
  let V := x * moment 1 r
  let K := x * moment 2 r
  have hx₀ : 0 ≤ x := by linarith
  have hV : 251 ≤ V := hn.trans (hsaddle ▸ mul_le_mul_of_nonneg_left (mean_le_variance hr.1.le hr.2) hx₀)
  have hV₀ : 0 < V := by linarith
  have hK₀ : 0 ≤ K := mul_nonneg hx₀ (tsum_nonneg (fun k => momentTerm_nonneg 2 k hr.1.le))
  have hs := sqrt_pos.mpr hV₀
  have hVpow : (sqrt V) ^ 3 = V * sqrt V := by rw [pow_succ, sq_sqrt hV₀.le]
  have hK : 3 * K ≤ (sqrt V) ^ 3 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [hVpow, mul_pow, sq_sqrt hV₀.le]
    change 9 * K ^ 2 ≤ V ^ 3 at hγ
    nlinarith only [hγ]
  apply normalized_fourier_pos_of_tail hV (damping_continuous hx₀ hr.1.le hr.2)
    (phase_continuous hx₀ hr.1.le hr.2) _ _ htail
  · intro u _
    have h := damping_bound hx₀ hr.1.le hr.2 (u / sqrt V)
    change damping x r (u / sqrt V) ≤ V * (u / sqrt V) ^ 2 / 2 at h
    rwa [div_pow, sq_sqrt hV₀.le, mul_div_cancel₀ _ hV₀.ne'] at h
  · intro u hu
    have hp := phase_bound hx₀ hr.1.le hr.2 (u / sqrt V)
    rw [abs_of_nonneg (div_nonneg hu.1 hs.le), div_pow] at hp
    change |phase x r (u / sqrt V)| ≤ K * (u ^ 3 / (sqrt V) ^ 3) / 6 at hp
    have hpos : 0 < (sqrt V) ^ 3 := pow_pos hs _
    have hk : K / (sqrt V) ^ 3 ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
      linarith
    calc
      _ ≤ K * (u ^ 3 / (sqrt V) ^ 3) / 6 := hp
      _ = (K / (sqrt V) ^ 3) * u ^ 3 / 6 := by ring
      _ ≤ _ := by gcongr; exact pow_nonneg hu.1 _

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTilt.lean =====
section
/-! The remaining analytic estimates and inversion identity imply strict Turán
for the original plane-partition coefficient, with the precise exponential tilt. -/

namespace PlanePartition

open Real
open scoped Interval
open OrdinaryDarcais (normalizedIntegrand)

/-- A positive centered difference of the geometrically tilted coefficients
implies the strict Turán inequality after canceling the tilt. -/
theorem strictTuran_of_tilted_center {x r c : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (h : (c * r ^ (n - 1) * planePartition x (n - 1) + c * r ^ (n + 1) * planePartition x (n + 1)) / 2 <
      c * r ^ n * planePartition x n) :
    planePartition x (n - 1) * planePartition x (n + 1) < planePartition x n ^ 2 := by
  let a := c * r ^ (n - 1) * planePartition x (n - 1)
  let b := c * r ^ n * planePartition x n
  let d := c * r ^ (n + 1) * planePartition x (n + 1)
  have ha : 0 < a := mul_pos (mul_pos hc (pow_pos hr _)) (planePartition_pos hx _)
  have hd : 0 < d := mul_pos (mul_pos hc (pow_pos hr _)) (planePartition_pos hx _)
  change (a + d) / 2 < b at h
  have hap : 0 ≤ (a + d) / 2 := by positivity
  have hprod : a * d < b ^ 2 := by
    have hmean : a * d ≤ ((a + d) / 2) ^ 2 := by nlinarith [sq_nonneg (a - d)]
    exact hmean.trans_lt (pow_lt_pow_left₀ h hap (by decide))
  have hp : r ^ (n - 1) * r ^ (n + 1) = r ^ n * r ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h₁ : a * d = (c * r ^ n) ^ 2 * (planePartition x (n - 1) * planePartition x (n + 1)) := by
    calc
      _ = c ^ 2 * (r ^ (n - 1) * r ^ (n + 1)) * (planePartition x (n - 1) * planePartition x (n + 1)) := by
        dsimp [a, d]; ring
      _ = _ := by rw [hp]; ring
  have h₂ : b ^ 2 = (c * r ^ n) ^ 2 * planePartition x n ^ 2 := by simp [b, mul_pow]
  rw [h₁, h₂] at hprod
  exact (mul_lt_mul_iff_right₀ (by positivity)).mp hprod

noncomputable def tiltConstant (x r : ℝ) : ℝ := exp (-(∑' k : ℕ, intensity x r k))

theorem strictTuran_of_saddle_estimates {x r : ℝ} {n : ℕ} (hx : 1 ≤ x)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hn : 251 ≤ n) (hsaddle : x * moment 0 r = n)
    (hγ : 9 * (x * moment 2 r) ^ 2 ≤ (x * moment 1 r) ^ 3)
    (htail : -(2 / 5 : ℝ) ≤ ∫ u in (3 : ℝ)..(π * sqrt (x * moment 1 r)),
      normalizedIntegrand (x * moment 1 r) (damping x r) (phase x r) u)
    (hinv : tiltConstant x r * r ^ n * planePartition x n -
      (tiltConstant x r * r ^ (n - 1) * planePartition x (n - 1) +
       tiltConstant x r * r ^ (n + 1) * planePartition x (n + 1)) / 2 =
      π⁻¹ * ∫ t in (0 : ℝ)..π, (1 - cos t) * exp (-damping x r t) * cos (phase x r t)) :
    planePartition x (n - 1) * planePartition x (n + 1) < planePartition x n ^ 2 := by
  have hnormalized := positive_integral_at_saddle hx hr (by exact_mod_cast hn) hsaddle hγ htail
  let V := x * moment 1 r
  let A := damping x r
  let θ := phase x r
  let f (t : ℝ) := (1 - cos t) * exp (-A t) * cos (θ t)
  have hV₀ : 0 < V := by
    have hv := mul_le_mul_of_nonneg_left (mean_le_variance hr.1.le hr.2) (show 0 ≤ x by linarith)
    rw [hsaddle] at hv
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hv
  have hs : 0 < sqrt V := sqrt_pos.mpr hV₀
  have hchange : (∫ u in (0 : ℝ)..(π * sqrt V), f (u / sqrt V)) =
      sqrt V * ∫ t in (0 : ℝ)..π, f t := by
    rw [intervalIntegral.integral_comp_div f hs.ne']
    simp [hs.ne', smul_eq_mul]
  change 0 < ∫ u in (0 : ℝ)..(π * sqrt V), normalizedIntegrand V A θ u at hnormalized
  simp_rw [show normalizedIntegrand V A θ = fun u => V * f (u / sqrt V) by
    funext u; unfold normalizedIntegrand f; ring] at hnormalized
  rw [intervalIntegral.integral_const_mul, hchange, ← mul_assoc] at hnormalized
  have hpos : 0 < ∫ t in (0 : ℝ)..π, f t :=
    pos_of_mul_pos_right hnormalized (mul_nonneg hV₀.le hs.le)
  apply strictTuran_of_tilted_center (c := tiltConstant x r) (by linarith) hr.1 (exp_pos _) (by omega : 0 < n)
  apply sub_pos.mp
  rw [hinv]
  exact mul_pos (inv_pos.mpr pi_pos) hpos

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionCosineInversion.lean =====
section
/-! Fourier inversion of the centered second difference for an absolutely
summable discrete mass sequence. -/

namespace PlanePartition

open Real Set MeasureTheory
open scoped Interval

private theorem integral_integer_cos (k : ℤ) :
    (∫ t in (0 : ℝ)..π, cos ((k : ℝ) * t)) = if k = 0 then π else 0 := by
  by_cases h : k = 0
  · simp [h]
  · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left cos hk]
    simp [h, integral_cos, sin_int_mul_pi]

private noncomputable def integerMass (k : ℤ) : ℝ := if k = 0 then π else 0

private noncomputable def cosineWeight (k : ℤ) : ℝ :=
  integerMass k - (integerMass (k + 1) + integerMass (k - 1)) / 2

private noncomputable def kernelTerm (k : ℤ) (t : ℝ) :=
  (1 - cos t) * cos ((k : ℝ) * t)

private theorem kernelTerm_continuous (k : ℤ) : Continuous (kernelTerm k) := by
  unfold kernelTerm
  fun_prop

private theorem kernelTerm_integral (k : ℤ) :
    (∫ t in (0 : ℝ)..π, kernelTerm k t) = cosineWeight k := by
  let f (j : ℤ) (t : ℝ) := cos ((j : ℝ) * t)
  have hi (j : ℤ) : IntervalIntegrable (f j) volume 0 π :=
    (show Continuous (f j) by unfold f; fun_prop).intervalIntegrable ..
  have he (t : ℝ) : kernelTerm k t = f k t - (f (k + 1) t + f (k - 1) t) / 2 := by
    simp only [kernelTerm, f, Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul,
      cos_add, cos_sub]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hi k) (((hi (k + 1)).add (hi (k - 1))).div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_add (hi (k + 1)) (hi (k - 1))]
  simp only [f, integral_integer_cos, cosineWeight, integerMass]

private theorem kernelTerm_norm (k : ℤ) (t : ℝ) : ‖kernelTerm k t‖ ≤ 2 := by
  rw [kernelTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  calc
    _ ≤ (1 - cos t) * 1 :=
      mul_le_mul_of_nonneg_left (abs_cos_le_one _) (sub_nonneg.mpr (cos_le_one _))
    _ ≤ _ := by linarith [neg_one_le_cos t]

/-- Integrate the centered cosine series term by term. The kernel retains
exactly the central mass and its two neighbors. -/
theorem centered_cosine_inversion (a : ℕ → ℝ) (ha : Summable (fun k => |a k|))
    {n : ℕ} (hn : 0 < n) :
    (∫ t in (0 : ℝ)..π, (1 - cos t) * ∑' k : ℕ, a k * cos (((k : ℤ) - n : ℤ) * t)) =
      π * (a n - (a (n - 1) + a (n + 1)) / 2) := by
  let F (k : ℕ) (t : ℝ) := a k * kernelTerm ((k : ℤ) - n) t
  have hi (k : ℕ) : IntervalIntegrable (F k) volume 0 π :=
    (continuous_const.mul (kernelTerm_continuous ((k : ℤ) - n))).intervalIntegrable ..
  have hnorm (k : ℕ) (t : ℝ) : ‖F k t‖ ≤ |a k| * 2 := by
    rw [show F k t = a k * kernelTerm ((k : ℤ) - n) t from rfl, norm_mul, Real.norm_eq_abs (a k)]
    exact mul_le_mul_of_nonneg_left (kernelTerm_norm _ _) (abs_nonneg _)
  have hsum : Summable (fun k => ∫ t in Ioc (0 : ℝ) π, ‖F k t‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (ha.mul_right (2 * π))
    intro k
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) π, |a k| * 2 :=
        integral_mono (hi k).1.norm (integrableOn_const (by simp : volume (Ioc (0 : ℝ) π) ≠ ⊤)) (hnorm k)
      _ = _ := by simp [Real.volume_real_Ioc_of_le pi_pos.le]; ring
  have he (t : ℝ) :
      (1 - cos t) * ∑' k : ℕ, a k * cos (((k : ℤ) - n : ℤ) * t) = ∑' k : ℕ, F k t := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    unfold F kernelTerm
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_of_le pi_pos.le, ← integral_tsum_of_summable_integral_norm (fun k => (hi k).1) hsum]
  simp_rw [← intervalIntegral.integral_of_le pi_pos.le, F, intervalIntegral.integral_const_mul, kernelTerm_integral]
  rw [tsum_eq_sum (s := {n - 1, n, n + 1})]
  · have ha₁ : n - 1 ≠ n := by omega
    have ha₂ : n - 1 ≠ n + 1 := by omega
    have hminus : ((n - 1 : ℕ) : ℤ) - n = -1 := by omega
    simp [ha₁, ha₂, hminus, cosineWeight, integerMass]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [cosineWeight, integerMass]
    rw [if_neg (by omega : (k : ℤ) - n ≠ 0),
      if_neg (by omega : (k : ℤ) - n + 1 ≠ 0), if_neg (by omega : (k : ℤ) - n - 1 ≠ 0)]
    ring

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionInversion.lean =====
section
/-! Fourier inversion for the actual geometrically tilted plane-partition coefficients. -/

namespace PlanePartition

open Real
open scoped Interval

private noncomputable def unitAngle (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

private theorem unitAngle_re (t : ℝ) : (unitAngle t).re = cos t := Complex.exp_ofReal_mul_I_re _
private theorem unitAngle_im (t : ℝ) : (unitAngle t).im = sin t := Complex.exp_ofReal_mul_I_im _

private theorem unitAngle_add (a b : ℝ) : unitAngle a * unitAngle b = unitAngle (a + b) := by
  rw [unitAngle, unitAngle, unitAngle, ← Complex.exp_add, Complex.ofReal_add, add_mul]

private theorem unitAngle_pow (t : ℝ) (k : ℕ) : unitAngle t ^ k = unitAngle (k * t) := by
  rw [unitAngle, unitAngle, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private noncomputable def onCircle (r t : ℝ) := (r : ℂ) * unitAngle t

private theorem onCircle_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖onCircle r t‖ = r := by
  simp [onCircle, unitAngle, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, hr]

private theorem weight_onCircle (p : PowerSeries ℝ) (r t : ℝ) (k : ℕ) :
    weightedCoefficient p (onCircle r t) k =
      ((weightedCoefficient p r k : ℝ) : ℂ) * unitAngle (k * t) := by
  simp [weightedCoefficient, onCircle, mul_pow, unitAngle_pow, mul_assoc]

private noncomputable def exponentAtAngle (x r t : ℝ) (k : ℕ) : ℂ :=
  (intensity x r k : ℂ) * unitAngle (k * t)

private theorem exponentAtAngle_sum {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    Summable (exponentAtAngle x r t) := by
  apply Summable.of_norm
  have hi (k : ℕ) : 0 ≤ intensity x r k := by unfold intensity; positivity
  simpa only [exponentAtAngle, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hi _), unitAngle, Complex.norm_exp_ofReal_mul_I, mul_one] using intensity_summable hx hr hr'

private theorem centered_exponent {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1)
    {n : ℕ} (hs : x * moment 0 r = n) (t : ℝ) :
    let w := (∑' k, exponentAtAngle x r t k) - (∑' k, intensity x r k : ℝ) -
      ((n : ℝ) * t : ℝ) * Complex.I
    w.re = -damping x r t ∧ w.im = phase x r t := by
  have hz := exponentAtAngle_sum hx hr hr' t
  have hrterm (k : ℕ) : (exponentAtAngle x r t k).re = intensity x r k * cos (k * t) := by
    simp only [exponentAtAngle, Complex.re_ofReal_mul, unitAngle_re]
  have hiterm (k : ℕ) : (exponentAtAngle x r t k).im = intensity x r k * sin (k * t) := by
    simp only [exponentAtAngle, Complex.im_ofReal_mul, unitAngle_im]
  have hcos := (Complex.hasSum_re hz.hasSum).summable
  simp only [hrterm] at hcos
  constructor
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      sub_zero, Complex.re_tsum hz, hrterm, damping]
    rw [← hcos.tsum_sub (intensity_summable hx hr hr'), ← tsum_neg]
    congr 1
    funext k
    ring
  · simp [Complex.im_tsum hz, hiterm, phase, hs]

private noncomputable def tiltedMass (x r : ℝ) (k : ℕ) := tiltConstant x r * r ^ k * planePartition x k

private theorem tiltedMass_summable {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr' : r < 1) :
    Summable fun k => |tiltedMass x r k| := by
  have hz : ‖(r : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr'
  have h := (Complex.hasSum_re (planePartition_hasSum hx.le hz)).summable
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have ha (k : ℕ) : 0 < tiltedMass x r k :=
    mul_pos (mul_pos (exp_pos _) (pow_pos hr _)) (planePartition_pos hx _)
  simp only [abs_of_pos (ha _)]
  simpa only [tiltedMass, mul_assoc, mul_comm (r ^ _) (planePartition x _)] using
    h.mul_left (tiltConstant x r)

private theorem tiltedMass_cosine {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1)
    {n : ℕ} (hs : x * moment 0 r = n) (t : ℝ) :
    ∑' k : ℕ, tiltedMass x r k * cos (((k : ℤ) - n : ℤ) * t) =
      exp (-damping x r t) * cos (phase x r t) := by
  let A := ∑' k, exponentAtAngle x r t k
  let L := ∑' k, intensity x r k
  have hz : ‖onCircle r t‖ < 1 := (onCircle_norm hr _).symm ▸ hr'
  have h := planePartition_hasSum hx hz
  simp only [weight_onCircle, weighted_exponent] at h
  change HasSum _ (Complex.exp A) at h
  let center := (exp (-L) : ℂ) * unitAngle (-(n * t))
  have hcenter : Complex.exp A * center = Complex.exp (A - (L : ℂ) - ((n : ℝ) * t : ℝ) * Complex.I) := by
    simp only [center, unitAngle, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hm (k : ℕ) : ((planePartition x k : ℂ) * onCircle r t ^ k * center).re =
      tiltedMass x r k * cos (((k : ℤ) - n : ℤ) * t) := by
    have hangle : (k : ℝ) * t + -(n * t) = (((k : ℤ) - n : ℤ) : ℝ) * t := by push_cast; ring
    have he : (planePartition x k : ℂ) * onCircle r t ^ k * center =
        (tiltedMass x r k : ℂ) * (unitAngle (k * t) * unitAngle (-(n * t))) := by
      simp only [onCircle, center, mul_pow, unitAngle_pow, tiltedMass, tiltConstant, Complex.ofReal_mul, Complex.ofReal_pow, L]
      ring
    rw [he, unitAngle_add, hangle]
    simp only [Complex.re_ofReal_mul, unitAngle_re]
  have hres := (Complex.hasSum_re (h.mul_right center)).tsum_eq
  have hw := centered_exponent hx hr hr' hs t
  simpa only [hm, hcenter, Complex.exp_re, A, L, hw.1, hw.2] using hres

/-- Exact centered second-difference inversion for the original coefficients. -/
theorem planePartition_fourier_inversion {x r : ℝ} (hx : 0 < x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) (hs : x * moment 0 r = n) :
    tiltConstant x r * r ^ n * planePartition x n -
      (tiltConstant x r * r ^ (n - 1) * planePartition x (n - 1) +
       tiltConstant x r * r ^ (n + 1) * planePartition x (n + 1)) / 2 =
      π⁻¹ * ∫ t in (0 : ℝ)..π, (1 - cos t) * exp (-damping x r t) * cos (phase x r t) := by
  have h := centered_cosine_inversion _ (tiltedMass_summable hx hr.1 hr.2) hn
  simp_rw [tiltedMass_cosine hx.le hr.1.le hr.2 hs, ← mul_assoc] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ pi_ne_zero, one_mul]
  rfl

/-- Only the normalized third moment and outer integral estimates remain. -/
theorem strictTuran_of_two_saddle_bounds {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : 251 ≤ n)
    (hγ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, x * moment 0 r = n →
      9 * (x * moment 2 r) ^ 2 ≤ (x * moment 1 r) ^ 3)
    (htail : ∀ r ∈ Set.Ioo (0 : ℝ) 1, x * moment 0 r = n →
      -(2 / 5 : ℝ) ≤ ∫ u in (3 : ℝ)..(π * sqrt (x * moment 1 r)),
        OrdinaryDarcais.normalizedIntegrand (x * moment 1 r) (damping x r) (phase x r) u) :
    planePartition x (n - 1) * planePartition x (n + 1) < planePartition x n ^ 2 := by
  have hx' : 0 < x := by linarith
  have hn' : 0 < n := by omega
  obtain ⟨r, ⟨hr, hs⟩, _⟩ := existsUnique_saddle hx' (show (0 : ℝ) < n by exact_mod_cast hn')
  exact strictTuran_of_saddle_estimates hx hr hn hs (hγ r hr hs) (htail r hr hs)
    (planePartition_fourier_inversion hx' hr hn' hs)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionThirdMoment.lean =====
section
/-! The third-moment inequality for the entire saddle domain. -/

namespace PlanePartition

open Real
open scoped Interval

private def Covers (a : ℕ) : List ℕ → Prop
  | [] => 900 ≤ a
  | b :: rest => MomentCell a b ∧ Covers b rest

private theorem cover_bound {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) (hr' : r < 9/10)
    (hn : 251 ≤ x * moment 0 r) {a : ℕ} {bs : List ℕ} (h : Covers a bs)
    (ha : (a : ℝ)/1000 ≤ r) : 9 * (x * moment 2 r)^2 ≤ (x * moment 1 r)^3 := by
  induction bs generalizing a with
  | nil =>
    have hb : (900 : ℝ) ≤ a := by exact_mod_cast (show 900 ≤ a from h)
    linarith
  | cons b rest ih =>
    by_cases hb : r ≤ (b : ℝ)/1000
    · exact thirdMoment_of_cell hx hr hr'.le hn ha hb h.1
    · exact ih h.2 (le_of_lt (not_le.mp hb))

/-- The centered third-moment bound holds for every allowed radius and parameter. -/
theorem thirdMoment_at_saddle {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x * moment 0 r) : 9 * (x * moment 2 r)^2 ≤ (x * moment 1 r)^3 := by
  by_cases h : (9/10 : ℝ) ≤ r
  · exact largeRadius_thirdMoment hx h hr.2
  · have hcover : Covers 0 [56, 124, 197, 268, 333, 392, 443, 488, 527, 561, 590, 616, 638, 658, 675, 690, 703, 715, 725, 734, 742, 749, 756, 762, 767, 772, 776, 780, 784, 787, 790, 793, 795, 797, 799, 801, 803, 804, 805, 806, 807, 808, 809, 810, 812, 814, 816, 819, 822, 826, 831, 836, 842, 849, 857, 866, 876, 887, 899, 900] :=
      ⟨gammaCell000To056,
       gammaCell056To124,
       gammaCell124To197,
       gammaCell197To268,
       gammaCell268To333,
       gammaCell333To392,
       gammaCell392To443,
       gammaCell443To488,
       gammaCell488To527,
       gammaCell527To561,
       gammaCell561To590,
       gammaCell590To616,
       gammaCell616To638,
       gammaCell638To658,
       gammaCell658To675,
       gammaCell675To690,
       gammaCell690To703,
       gammaCell703To715,
       gammaCell715To725,
       gammaCell725To734,
       gammaCell734To742,
       gammaCell742To749,
       gammaCell749To756,
       gammaCell756To762,
       gammaCell762To767,
       gammaCell767To772,
       gammaCell772To776,
       gammaCell776To780,
       gammaCell780To784,
       gammaCell784To787,
       gammaCell787To790,
       gammaCell790To793,
       gammaCell793To795,
       gammaCell795To797,
       gammaCell797To799,
       gammaCell799To801,
       gammaCell801To803,
       gammaCell803To804,
       gammaCell804To805,
       gammaCell805To806,
       gammaCell806To807,
       gammaCell807To808,
       gammaCell808To809,
       gammaCell809To810,
       gammaCell810To812,
       gammaCell812To814,
       gammaCell814To816,
       gammaCell816To819,
       gammaCell819To822,
       gammaCell822To826,
       gammaCell826To831,
       gammaCell831To836,
       gammaCell836To842,
       gammaCell842To849,
       gammaCell849To857,
       gammaCell857To866,
       gammaCell866To876,
       gammaCell876To887,
       gammaCell887To899,
       gammaCell899To900, Nat.le_refl 900⟩
    exact cover_bound hx hr.1 (not_le.mp h) hn hcover (by simpa using hr.1.le)

/-- The unbounded Turán claim reduces to one explicit bound on the outer integral. -/
theorem strictTuran_of_outer_integral {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : 251 ≤ n)
    (htail : ∀ r ∈ Set.Ioo (0 : ℝ) 1, x * moment 0 r = n →
      -(2 / 5 : ℝ) ≤ ∫ u in (3 : ℝ)..(π * sqrt (x * moment 1 r)),
        OrdinaryDarcais.normalizedIntegrand (x * moment 1 r) (damping x r) (phase x r) u) :
    planePartition x (n - 1) * planePartition x (n + 1) < planePartition x n ^ 2 := by
  apply strictTuran_of_two_saddle_bounds hx hn _ htail
  intro r hr hs
  apply thirdMoment_at_saddle hx hr
  rw [hs]
  exact_mod_cast hn

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailCellArithmetic.lean =====
section
/-! Exact rational interval tests for the large-angle and middle integral bounds. -/

namespace PlanePartition

def gridPoint (a : ℕ) : ℚ := (a : ℚ)/1000

def gridMoment (j a : ℕ) : ℚ := (momentNumerator j a 250 : ℚ)/1000^250

def boxMass (a b : ℕ) : ℚ := max (gridPoint a) (251/(gridMoment 0 b+1))

def boxDamping (a b : ℕ) : ℚ :=
  let A := gridPoint a
  let B := gridPoint b
  ((11/24)*(1+A^2)+(11/6)*A+(121/144)*A^2)/(1+(11/12)*B)^2

def TailCell (a b : ℕ) : Prop :=
  let A := gridPoint a
  let B := gridPoint b
  let Y := boxMass a b
  39/2 ≤ Y/(1-A)^2*boxDamping a b ∧ (b ≤ 250 ∨
    ((7/10)*(gridMoment 1 b+1)*(1-A)^4 ≤ 1+4*A+A^2 ∧
     145*B ≤ Y*(1-B)^2*gridMoment 1 a))

instance (a b : ℕ) : Decidable (TailCell a b) := by unfold TailCell; infer_instance

theorem gridPoint_cast (a : ℕ) : (gridPoint a : ℝ) = (a : ℝ)/1000 := by
  simp [gridPoint]

theorem gridMoment_cast (j a : ℕ) : (gridMoment j a : ℝ) = partialMoment j 250 ((a : ℝ)/1000) := by
  simp only [gridMoment, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, momentNumerator_eq]
  field_simp

end PlanePartition
end

-- ===== New for Prove2Me: fast evaluation of the tail cells =====
section
/-! As for the moment cells: `TailCellF` is `TailCell` with `gridMoment` evaluated through
`momentNumF` and `Nat.pow`, and `TailCell_of_F` derives `TailCell a b` from it. -/

namespace PlanePartition

def gridMomentF (j a : ℕ) : ℚ := (momentNumF j a 250 : ℚ) / ((Nat.pow 1000 250 : ℕ) : ℚ)

theorem gridMomentF_eq (j a : ℕ) : gridMomentF j a = gridMoment j a := by
  rw [gridMomentF, gridMoment, momentNumF_eq _ _ (show 250 ≤ 251 by norm_num), Nat.pow_eq]
  push_cast
  rfl

def boxMassF (a b : ℕ) : ℚ := max (gridPoint a) (251/(gridMomentF 0 b+1))

def TailCellF (a b : ℕ) : Prop :=
  let A := gridPoint a
  let B := gridPoint b
  let Y := boxMassF a b
  39/2 ≤ Y/(1-A)^2*boxDamping a b ∧ (b ≤ 250 ∨
    ((7/10)*(gridMomentF 1 b+1)*(1-A)^4 ≤ 1+4*A+A^2 ∧
     145*B ≤ Y*(1-B)^2*gridMomentF 1 a))

instance (a b : ℕ) : Decidable (TailCellF a b) := by unfold TailCellF; infer_instance

theorem TailCell_of_F {a b : ℕ} (h : TailCellF a b) : TailCell a b := by
  unfold TailCellF boxMassF at h
  unfold TailCell boxMass
  simp only [gridMomentF_eq] at h
  exact h

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailCellsOne.lean =====
section
/-! Rational bounds for the listed radius intervals in thousandths. -/

namespace PlanePartition

set_option maxRecDepth 4000

theorem tailCell000To228 : TailCell 0 228 := TailCell_of_F (by decide +kernel)
theorem tailCell228To250 : TailCell 228 250 := TailCell_of_F (by decide +kernel)
theorem tailCell250To261 : TailCell 250 261 := TailCell_of_F (by decide +kernel)
theorem tailCell261To273 : TailCell 261 273 := TailCell_of_F (by decide +kernel)
theorem tailCell273To285 : TailCell 273 285 := TailCell_of_F (by decide +kernel)
theorem tailCell285To298 : TailCell 285 298 := TailCell_of_F (by decide +kernel)
theorem tailCell298To312 : TailCell 298 312 := TailCell_of_F (by decide +kernel)
theorem tailCell312To327 : TailCell 312 327 := TailCell_of_F (by decide +kernel)
theorem tailCell327To342 : TailCell 327 342 := TailCell_of_F (by decide +kernel)
theorem tailCell342To358 : TailCell 342 358 := TailCell_of_F (by decide +kernel)
theorem tailCell358To374 : TailCell 358 374 := TailCell_of_F (by decide +kernel)
theorem tailCell374To391 : TailCell 374 391 := TailCell_of_F (by decide +kernel)
theorem tailCell391To408 : TailCell 391 408 := TailCell_of_F (by decide +kernel)
theorem tailCell408To425 : TailCell 408 425 := TailCell_of_F (by decide +kernel)
theorem tailCell425To442 : TailCell 425 442 := TailCell_of_F (by decide +kernel)
theorem tailCell442To459 : TailCell 442 459 := TailCell_of_F (by decide +kernel)
theorem tailCell459To476 : TailCell 459 476 := TailCell_of_F (by decide +kernel)
theorem tailCell476To493 : TailCell 476 493 := TailCell_of_F (by decide +kernel)
theorem tailCell493To510 : TailCell 493 510 := TailCell_of_F (by decide +kernel)
theorem tailCell510To526 : TailCell 510 526 := TailCell_of_F (by decide +kernel)
theorem tailCell526To542 : TailCell 526 542 := TailCell_of_F (by decide +kernel)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailCellsTwo.lean =====
section
/-! Rational bounds for the listed radius intervals in thousandths. -/

namespace PlanePartition

set_option maxRecDepth 4000

theorem tailCell542To558 : TailCell 542 558 := TailCell_of_F (by decide +kernel)
theorem tailCell558To573 : TailCell 558 573 := TailCell_of_F (by decide +kernel)
theorem tailCell573To588 : TailCell 573 588 := TailCell_of_F (by decide +kernel)
theorem tailCell588To603 : TailCell 588 603 := TailCell_of_F (by decide +kernel)
theorem tailCell603To617 : TailCell 603 617 := TailCell_of_F (by decide +kernel)
theorem tailCell617To631 : TailCell 617 631 := TailCell_of_F (by decide +kernel)
theorem tailCell631To644 : TailCell 631 644 := TailCell_of_F (by decide +kernel)
theorem tailCell644To657 : TailCell 644 657 := TailCell_of_F (by decide +kernel)
theorem tailCell657To670 : TailCell 657 670 := TailCell_of_F (by decide +kernel)
theorem tailCell670To682 : TailCell 670 682 := TailCell_of_F (by decide +kernel)
theorem tailCell682To694 : TailCell 682 694 := TailCell_of_F (by decide +kernel)
theorem tailCell694To705 : TailCell 694 705 := TailCell_of_F (by decide +kernel)
theorem tailCell705To716 : TailCell 705 716 := TailCell_of_F (by decide +kernel)
theorem tailCell716To727 : TailCell 716 727 := TailCell_of_F (by decide +kernel)
theorem tailCell727To737 : TailCell 727 737 := TailCell_of_F (by decide +kernel)
theorem tailCell737To747 : TailCell 737 747 := TailCell_of_F (by decide +kernel)
theorem tailCell747To756 : TailCell 747 756 := TailCell_of_F (by decide +kernel)
theorem tailCell756To765 : TailCell 756 765 := TailCell_of_F (by decide +kernel)
theorem tailCell765To774 : TailCell 765 774 := TailCell_of_F (by decide +kernel)
theorem tailCell774To782 : TailCell 774 782 := TailCell_of_F (by decide +kernel)
theorem tailCell782To790 : TailCell 782 790 := TailCell_of_F (by decide +kernel)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailCellsThree.lean =====
section
/-! Rational bounds for the listed radius intervals in thousandths. -/

namespace PlanePartition

set_option maxRecDepth 4000

theorem tailCell790To797 : TailCell 790 797 := TailCell_of_F (by decide +kernel)
theorem tailCell797To803 : TailCell 797 803 := TailCell_of_F (by decide +kernel)
theorem tailCell803To807 : TailCell 803 807 := TailCell_of_F (by decide +kernel)
theorem tailCell807To813 : TailCell 807 813 := TailCell_of_F (by decide +kernel)
theorem tailCell813To820 : TailCell 813 820 := TailCell_of_F (by decide +kernel)
theorem tailCell820To827 : TailCell 820 827 := TailCell_of_F (by decide +kernel)
theorem tailCell827To833 : TailCell 827 833 := TailCell_of_F (by decide +kernel)
theorem tailCell833To839 : TailCell 833 839 := TailCell_of_F (by decide +kernel)
theorem tailCell839To845 : TailCell 839 845 := TailCell_of_F (by decide +kernel)
theorem tailCell845To851 : TailCell 845 851 := TailCell_of_F (by decide +kernel)
theorem tailCell851To857 : TailCell 851 857 := TailCell_of_F (by decide +kernel)
theorem tailCell857To862 : TailCell 857 862 := TailCell_of_F (by decide +kernel)
theorem tailCell862To867 : TailCell 862 867 := TailCell_of_F (by decide +kernel)
theorem tailCell867To872 : TailCell 867 872 := TailCell_of_F (by decide +kernel)
theorem tailCell872To877 : TailCell 872 877 := TailCell_of_F (by decide +kernel)
theorem tailCell877To882 : TailCell 877 882 := TailCell_of_F (by decide +kernel)
theorem tailCell882To886 : TailCell 882 886 := TailCell_of_F (by decide +kernel)
theorem tailCell886To890 : TailCell 886 890 := TailCell_of_F (by decide +kernel)
theorem tailCell890To894 : TailCell 890 894 := TailCell_of_F (by decide +kernel)
theorem tailCell894To898 : TailCell 894 898 := TailCell_of_F (by decide +kernel)
theorem tailCell898To900 : TailCell 898 900 := TailCell_of_F (by decide +kernel)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionGeometricDamping.lean =====
section
/-! Explicit lower envelope for the damping of the plane-partition Fourier series. -/

namespace PlanePartition

open Real

private noncomputable def zetaAt (r t : ℝ) : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private theorem zetaAt_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖zetaAt r t‖ = r := by
  simp [zetaAt, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, hr]

private theorem cosine_term (r t : ℝ) (k : ℕ) :
    ((k : ℂ) * zetaAt r t ^ k).re = k * r ^ k * cos (k*t) := by
  have he : Complex.exp ((t : ℂ)*Complex.I) ^ k = Complex.exp (((k : ℝ)*t : ℝ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [zetaAt, mul_pow, he, ← mul_assoc]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

private theorem generating_real {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ)*r^k*cos (k*t))
      (zetaAt r t / (1 - zetaAt r t)^2).re := by
  have hz : ‖zetaAt r t‖ < 1 := by rwa [zetaAt_norm hr]
  simpa only [cosine_term] using Complex.hasSum_re (hasSum_coe_mul_geometric_of_norm_lt_one hz)

private theorem kernel_real (r t : ℝ) :
    (zetaAt r t / (1 - zetaAt r t)^2).re =
      r*((1+r^2)*cos t - 2*r) / ((1-r)^2+2*r*(1-cos t))^2 := by
  let z := zetaAt r t
  have h₁ : z.re = r*cos t := by simp [z, zetaAt]
  have h₂ : z.im = r*sin t := by simp [z, zetaAt]
  have hQ : Complex.normSq (1-z) = (1-r)^2+2*r*(1-cos t) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h₁, h₂]
    linear_combination r^2 * sin_sq_add_cos_sq t
  change (z / (1-z)^2).re = _
  rw [Complex.div_re, map_pow, hQ, ← add_div]
  congr 1
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h₁, h₂]
  have hh := sin_sq_add_cos_sq t
  linear_combination r^3*cos t*hh + (-2*r^2)*hh

noncomputable def envelopeB (x r : ℝ) := x*r/(1-r)^2
noncomputable def envelopeS (r t : ℝ) := 2*r*(1-cos t)/(1-r)^2
noncomputable def envelopeA (r : ℝ) := (1+r^2)/(2*r)
noncomputable def envelopeDamping (x r t : ℝ) :=
  let s := envelopeS r t
  envelopeB x r * (s * (2+envelopeA r+s)/(1+s)^2)

theorem envelopeDamping_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    envelopeDamping x r t ≤ damping x r t := by
  have hd : 0 < 1-r := by linarith
  have ht : 0 ≤ 1-cos t := sub_nonneg.mpr (cos_le_one t)
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr.le] using hr'
  have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hn).sub (generating_real hr.le hr' t)
  have hs (k : ℕ) : (k : ℝ)*r^k - k*r^k*cos (k*t) = k*r^k*(1-cos (k*t)) := by ring
  simp only [hs, kernel_real] at h0
  have hreal : x*(r/(1-r)^2 - r*((1+r^2)*cos t - 2*r)/((1-r)^2+2*r*(1-cos t))^2) =
      envelopeDamping x r t := by
    have hden : 0 < (1-r)^2+2*r*(1-cos t) := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (by positivity)
    unfold envelopeDamping envelopeS envelopeA envelopeB
    field_simp [hd.ne', hr.ne', hden.ne']
    ring
  rw [← hreal, ← h0.tsum_eq, ← tsum_mul_left]
  apply (h0.summable.mul_left x).tsum_le_tsum
  · intro k
    have hl : x*(k*r^k) ≤ intensity x r k := by
      by_cases hk : k = 0
      · simp [hk, intensity]
      have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [intensity, le_div_iff₀ hk']
      have hg : (k : ℝ)^2 ≤ divisorSquareSum k := by exact_mod_cast divisorSquareSum_lower k
      nlinarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hx (pow_nonneg hr.le k))]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (cos_le_one _))
  · have hi := intensity_summable hx hr.le hr'
    apply (hi.mul_left 2).of_norm_bounded
    intro k
    have hk : 0 ≤ intensity x r k := by unfold intensity; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr (cos_le_one _)))]
    nlinarith only [mul_nonneg hk (by linarith [neg_one_le_cos ((k : ℝ)*t)] : 0 ≤ 1+cos ((k : ℝ)*t))]

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionDampingBounds.lean =====
section
/-! Lower bounds on the Fourier damping in the inner and outer angle ranges. -/

namespace PlanePartition

open Real Finset

noncomputable def baseVariance (x r : ℝ) := x*r*(1+4*r+r^2)/(1-r)^4

theorem baseVariance_ge {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r < 1) :
    (20/33) * (x * moment 1 r) ≤ baseVariance x r := by
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  have hg : ∑' k : ℕ, (k : ℝ)^3*r^k = r*(1+4*r+r^2)/(1-r)^4 := by
    exact pp_geometric_pow3 hr hr'
  have h : moment 1 r ≤ (33/20) * ∑' k : ℕ, (k : ℝ)^3*r^k := by
    rw [← tsum_mul_left]
    apply (moment_summable 1 hr hr').tsum_le_tsum _ ((summable_pow_mul_geometric_of_norm_lt_one 3 hn).mul_left _)
    intro k
    simp only [momentTerm, pow_one, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    nlinarith only [mul_le_mul_of_nonneg_left (divisorSquareSum_upper k) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [hg] at h
  calc
    _ = ((20/33)*x)*moment 1 r := by ring
    _ ≤ ((20/33)*x) * ((33/20) * (r*(1+4*r+r^2)/(1-r)^4)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold baseVariance; ring

theorem damping_ge_defect {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hr' : r < 1) (t : ℝ) :
    baseVariance x r * (1-cos t)/(1+envelopeS r t)^2 ≤ damping x r t := by
  have hd : 0 < 1-r := by linarith
  have ht : 0 ≤ 1-cos t := sub_nonneg.mpr (cos_le_one t)
  have hs : 0 ≤ envelopeS r t := by unfold envelopeS; positivity
  have hB : 0 ≤ envelopeB x r := by unfold envelopeB; positivity
  calc
    _ = envelopeB x r * (envelopeS r t*(2+envelopeA r)/(1+envelopeS r t)^2) := by
      unfold baseVariance envelopeB envelopeA
      rw [mul_div_assoc']
      congr 1
      unfold envelopeS
      field_simp [hd.ne', hr.ne']; ring
    _ ≤ envelopeDamping x r t := by
      dsimp only [envelopeDamping]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) hs) (sq_nonneg _)) hB
    _ ≤ _ := envelopeDamping_le hx hr hr' t

theorem defect_small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (11/24)*t^2 ≤ 1-cos t := by
  have h : t^2 ≤ (1 : ℝ)^2 := by gcongr
  nlinarith only [cosineDefect_lower ht, mul_le_mul_of_nonneg_left h (sq_nonneg t)]

noncomputable def outerNumerator (r : ℝ) :=
  (11/24)*(1+r^2)+(11/6)*r+(121/144)*r^2

noncomputable def outerMultiplier (r : ℝ) := outerNumerator r/(1+(11/12)*r)^2

theorem outerMultiplier_ge {r : ℝ} (hr : 0 ≤ r) : 2/5 ≤ outerMultiplier r := by
  unfold outerMultiplier outerNumerator
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hr, sq_nonneg r]

private theorem factor_mono_before_one {s g a : ℝ} (hg : 0 ≤ g) (hsg : g ≤ s)
    (ha : 0 ≤ a) (hag : a*g ≤ 1) :
    g*(2+a+g)/(1+g)^2 ≤ s*(2+a+s)/(1+s)^2 := by
  have hs : 0 ≤ s := hg.trans hsg
  have hden : (1+g)^2 ≤ (1+s)^2 := by gcongr
  have hf (q : ℝ) (hq : 0 ≤ q) : q*(2+a+q)/(1+q)^2 = 1 - (1-a*q)/(1+q)^2 := by
    field_simp [show 1+q ≠ 0 by linarith]; ring
  rw [hf g hg, hf s hs]
  have hnum : 1-a*s ≤ 1-a*g := by nlinarith only [mul_le_mul_of_nonneg_left hsg ha]
  have hfrac : (1-a*s)/(1+s)^2 ≤ (1-a*g)/(1+g)^2 := by
    calc
      _ ≤ (1-a*g)/(1+s)^2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity) hden
  linarith

theorem damping_ge_outer {x r t : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hr' : r < 1)
    (ht : 1-r ≤ t) (ht' : t ≤ π) :
    envelopeB x r * outerMultiplier r ≤ damping x r t := by
  have hd : 0 < 1-r := by linarith
  have hcos := cos_le_cos_of_nonneg_of_le_pi hd.le ht' ht
  have hdef := defect_small hd.le (show 1-r ≤ 1 by linarith)
  let g := (11/12)*r
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hs : g ≤ envelopeS r t := by
    unfold envelopeS
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    dsimp [g]
    nlinarith only [mul_le_mul_of_nonneg_left (hdef.trans (sub_le_sub_left hcos 1)) hr.le]
  have ha : 0 ≤ envelopeA r := by unfold envelopeA; positivity
  have hag : envelopeA r*g ≤ 1 := by
    have he : envelopeA r*g = (11/24)*(1+r^2) := by unfold envelopeA g; field_simp [hr.ne']; ring
    rw [he]
    have hh : r^2 ≤ (1 : ℝ)^2 := by gcongr
    linarith
  have he : outerMultiplier r = g*(2+envelopeA r+g)/(1+g)^2 := by
    unfold outerMultiplier outerNumerator envelopeA g
    congr 1
    field_simp [hr.ne']; ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (factor_mono_before_one hg hs ha hag)
    (show 0 ≤ envelopeB x r by unfold envelopeB; positivity)).trans (envelopeDamping_le hx hr hr' t)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailParameters.lean =====
section
/-! Radius-independent outer-tail scales and the two middle-tail regimes. -/

namespace PlanePartition

open Real

noncomputable def variance (x r : ℝ) := x * moment 1 r

/-- Uniform constants for the finite middle integral and the large-angle damping. -/
structure TailParameters (x r : ℝ) : Prop where
  outer : 39/2 ≤ envelopeB x r * outerMultiplier r
  middle : ((7/10)*variance x r ≤ baseVariance x r ∧ 145*r ≤ (1-r)^2*variance x r) ∨
    ((20/33)*variance x r ≤ baseVariance x r ∧ 400*r ≤ (1-r)^2*variance x r)

theorem saddle_variance_lower {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x * moment 0 r) : 251 ≤ variance x r :=
  hn.trans (mul_le_mul_of_nonneg_left (mean_le_variance hr.1.le hr.2) (by linarith))

private theorem mean_upper {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    moment 0 r ≤ (33/20) * (r*(1+r)/(1-r)^3) := by
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hr] using hr'
  rw [← tsum_sq_mul_geometric_of_norm_lt_one hnorm, ← tsum_mul_left]
  apply (moment_summable 0 hr.le hr').tsum_le_tsum _ ((summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).mul_left _)
  intro k
  simp only [momentTerm, pow_zero, one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (divisorSquareSum_upper k) (pow_nonneg hr.le _)

theorem saddle_xr_lower {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x * moment 0 r) : 3/4 ≤ x*r := by
  have hx₀ : 0 ≤ x := by linarith
  by_cases h : 3/4 ≤ r
  · exact h.trans (le_mul_of_one_le_left hr.1.le hx)
  · have hd : (1/4 : ℝ)^3 ≤ (1-r)^3 := by gcongr; linarith
    have hfrac : (1+r)/(1-r)^3 ≤ (7/4)/(1/4 : ℝ)^3 :=
      div_le_div₀ (by linarith [hr.1] : (0 : ℝ) ≤ 7/4) (by linarith) (by positivity) hd
    have hm := (mean_upper hr.1 hr.2).trans
      (show (33/20)*(r*(1+r)/(1-r)^3) ≤ (33/20)*r*((7/4)/(1/4 : ℝ)^3) by
        calc
          _ = (33/20)*r*((1+r)/(1-r)^3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by norm_num) hr.1.le))
    have hbound := hn.trans (mul_le_mul_of_nonneg_left hm hx₀)
    nlinarith only [hbound]

theorem saddle_variance_upper {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x * moment 0 r) : variance x r ≤ 16*(envelopeB x r)^2 := by
  have hx₀ : 0 ≤ x := by linarith
  have hy := saddle_xr_lower hx hr hn
  have hd : 0 < 1-r := by linarith [hr.2]
  have hp : 1+4*r+r^2 ≤ 6 := by
    have hsq : r^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ hr.1.le hr.2.le 2
    linarith [hr.2]
  have hnum : x*r*(1+4*r+r^2) ≤ (20/33)*16*(x*r)^2 := by
    have h₀ : 0 ≤ x*r := mul_nonneg hx₀ hr.1.le
    have h₁ := mul_le_mul_of_nonneg_left hp h₀
    have h₂ := mul_le_mul_of_nonneg_left hy h₀
    nlinarith only [h₁, h₂]
  have hscale := div_le_div_of_nonneg_right hnum (pow_nonneg hd.le 4)
  have hbound : baseVariance x r ≤ (20/33)*(16*(envelopeB x r)^2) := by
    calc
      _ ≤ ((20/33)*16*(x*r)^2)/(1-r)^4 := hscale
      _ = _ := by unfold envelopeB; field_simp [hd.ne']
  have hcmp := (baseVariance_ge hx₀ hr.1.le hr.2).trans hbound
  unfold variance
  linarith

theorem small_radius_middle {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x * moment 0 r) (h : r ≤ 1/4) :
    (20/33)*variance x r ≤ baseVariance x r ∧ 400*r ≤ (1-r)^2*variance x r := by
  refine ⟨baseVariance_ge (by linarith) hr.1.le hr.2, ?_⟩
  have hd : (3/4 : ℝ)^2 ≤ (1-r)^2 := by gcongr; linarith
  have hm : (3/4 : ℝ)^2*251 ≤ (1-r)^2*variance x r :=
    mul_le_mul hd (saddle_variance_lower hx hr hn) (by norm_num) (sq_nonneg _)
  linarith

theorem large_radius_tail {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h : 9/10 ≤ r) : TailParameters x r := by
  have hd : 0 < 1-r := by linarith [hr.2]
  have hd₂ : (1-r)^2 ≤ (1/10 : ℝ)^2 := by gcongr; linarith
  have hx₀ : 0 ≤ x := by linarith
  have hy : 9/10 ≤ x*r := h.trans (le_mul_of_one_le_left hr.1.le hx)
  have hB : 90 ≤ envelopeB x r := by unfold envelopeB; rw [le_div_iff₀ (sq_pos_of_pos hd)]; linarith
  refine ⟨?_, Or.inr ⟨baseVariance_ge hx₀ hr.1.le hr.2, ?_⟩⟩
  · have hc := mul_le_mul hB (outerMultiplier_ge hr.1.le) (by norm_num : (0 : ℝ) ≤ 2/5) (by linarith : 0 ≤ envelopeB x r)
    linarith
  · have hp : 400*(1-r)^2 ≤ 1+4*r+r^2 := by nlinarith only [hd₂, h, sq_nonneg r]
    have hnum := mul_le_mul_of_nonneg_left hp hr.1.le
    have hnum' : 400*r*(1-r)^2 ≤ x*r*(1+4*r+r^2) := by
      have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.1.le hx) (show 0 ≤ 1+4*r+r^2 by positivity)
      nlinarith only [hh,hnum]
    have hv := mul_le_mul_of_nonneg_left (variance_ge_geometric hr.1.le hr.2) hx₀
    calc
      _ ≤ ((x*r*(1+4*r+r^2))/(1-r)^2) := (le_div_iff₀ (sq_pos_of_pos hd)).2 hnum'
      _ = (1-r)^2*(x*(r*(1+4*r+r^2)/(1-r)^4)) := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (sq_nonneg _)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailInterval.lean =====
section
/-! Interpret the rational tail certificates at every radius in their closed intervals. -/

namespace PlanePartition

private theorem outerNumerator_mono {a r : ℝ} (ha : 0 ≤ a) (h : a ≤ r) :
    outerNumerator a ≤ outerNumerator r := by unfold outerNumerator; gcongr

theorem tailParameters_of_cell {x r : ℝ} {a b : ℕ} (hx : 1 ≤ x)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hr' : r ≤ 9/10) (hn : 251 ≤ x*moment 0 r)
    (ha : (gridPoint a : ℝ) ≤ r) (hb : r ≤ (gridPoint b : ℝ))
    (hb' : b ≤ 900) (hcell : TailCell a b) : TailParameters x r := by
  let A : ℝ := (gridPoint a : ℝ)
  let B : ℝ := (gridPoint b : ℝ)
  let Y : ℝ := (boxMass a b : ℝ)
  let L : ℝ := (gridMoment 1 a : ℝ)
  let U₀ : ℝ := (gridMoment 0 b : ℝ)+1
  let U₁ : ℝ := (gridMoment 1 b : ℝ)+1
  have hA : 0 ≤ A := by dsimp [A]; rw [gridPoint_cast]; positivity
  have hB : 0 ≤ B := hr.1.le.trans hb
  have hB' : B < 1 := by
    dsimp [B]; rw [gridPoint_cast]
    have hh : (b : ℝ) ≤ 900 := by exact_mod_cast hb'
    linarith
  have hA' : A < 1 := ha.trans_lt hr.2
  have hr₀ := hr.1
  have hd : 0 ≤ 1-r := sub_nonneg.mpr hr.2.le
  have hL : 0 ≤ L := by dsimp [L]; rw [gridMoment_cast]; apply Finset.sum_nonneg; intro k _; unfold shiftedMomentTerm; positivity
  have hU (j : ℕ) (hj : j ≤ 2) : (∑' i, shiftedMomentTerm j r i) ≤ (gridMoment j b : ℝ)+1 := by
    rw [gridMoment_cast]
    exact (shiftedMoment_enclosure hj hr.1 hr').2.trans
      (add_le_add (partialMoment_mono _ _ hr.1.le (gridPoint_cast b ▸ hb)) le_rfl)
  have hU₀ : 0 < U₀ := by
    have h : 0 ≤ partialMoment 0 250 ((b : ℝ)/1000) :=
      Finset.sum_nonneg fun _ _ => by unfold shiftedMomentTerm; positivity
    dsimp [U₀]; rw [gridMoment_cast]; linarith
  have hL' : L ≤ ∑' i, shiftedMomentTerm 1 r i := by
    dsimp [L]; rw [gridMoment_cast]
    exact (partialMoment_mono 1 250 (by positivity) (gridPoint_cast a ▸ ha)).trans
      (shiftedMoment_enclosure (by decide : 1 ≤ 2) hr.1 hr').1
  have hy : 0 ≤ x*r := mul_nonneg (by linarith) hr.1.le
  have hmass : Y ≤ x*r := by
    dsimp [Y,boxMass]
    push_cast
    apply max_le
    · exact ha.trans (le_mul_of_one_le_left hr.1.le hx)
    · apply (div_le_iff₀ hU₀).mpr
      calc
        251 ≤ x*moment 0 r := hn
        _ = (x*r)*(∑' i, shiftedMomentTerm 0 r i) := by rw [moment_eq_shifted 0 hr.1 hr.2, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hU 0 (by decide)) hy
  have hY : 0 ≤ Y := by dsimp [Y, boxMass]; push_cast; exact hA.trans (le_max_left ..)
  have hvariance : variance x r = (x*r)*(∑' i, shiftedMomentTerm 1 r i) := by
    rw [variance, moment_eq_shifted 1 hr.1 hr.2, mul_assoc]
  have hBval : Y/(1-A)^2 ≤ envelopeB x r := by
    unfold envelopeB
    apply div_le_div₀ hy hmass (sq_pos_of_pos (by linarith [hr.2])) _
    gcongr
  have hC : (boxDamping a b : ℝ) ≤ outerMultiplier r := by
    dsimp [boxDamping]; push_cast
    change outerNumerator A/(1+(11/12)*B)^2 ≤ outerNumerator r/(1+(11/12)*r)^2
    exact div_le_div₀ (by unfold outerNumerator; positivity) (outerNumerator_mono hA ha)
      (by positivity) (by gcongr)
  have hC₀ : 0 ≤ (boxDamping a b : ℝ) := by
    dsimp [boxDamping]; push_cast
    change 0 ≤ outerNumerator A/(1+(11/12)*B)^2
    unfold outerNumerator; positivity
  have hQ := hcell.1
  have houter : (39/2 : ℝ) ≤ (Y/(1-A)^2)*(boxDamping a b : ℝ) := by
    have hc : (((39/2 : ℚ) : ℝ)) ≤ ((boxMass a b/(1-gridPoint a)^2*boxDamping a b : ℚ) : ℝ) :=
      Rat.cast_le.mpr hQ
    push_cast at hc
    exact hc
  refine ⟨houter.trans (mul_le_mul hBval hC hC₀ (by unfold envelopeB; positivity)), ?_⟩
  rcases hcell.2 with hsmall | hpair
  · apply Or.inr
    apply small_radius_middle hx hr hn
    have hbs : (b : ℝ) ≤ 250 := by exact_mod_cast hsmall
    rw [gridPoint_cast] at hb
    linarith
  · left
    have hM : (7/10)*U₁*(1-A)^4 ≤ 1+4*A+A^2 := by
      have hc : (((7/10)*(gridMoment 1 b+1)*(1-gridPoint a)^4 : ℚ) : ℝ) ≤
          ((1+4*gridPoint a+gridPoint a^2 : ℚ) : ℝ) := Rat.cast_le.mpr hpair.1
      push_cast at hc
      exact hc
    have hS : 145*B ≤ Y*(1-B)^2*L := by
      dsimp [B,Y,L]; exact_mod_cast hpair.2
    constructor
    · rw [hvariance, baseVariance, le_div_iff₀ (pow_pos (by linarith [hr.2]) 4)]
      have hv₀ : 0 ≤ ∑' i, shiftedMomentTerm 1 r i := tsum_nonneg fun i => by unfold shiftedMomentTerm; positivity
      have hU₁ : 0 ≤ U₁ := hv₀.trans (hU 1 (by decide))
      have hME : (7/10)*(∑' i, shiftedMomentTerm 1 r i)*(1-r)^4 ≤ 1+4*r+r^2 := by
        calc
          _ ≤ (7/10)*U₁*(1-A)^4 := by
            have h1 : (7/10 : ℝ)*(∑' i, shiftedMomentTerm 1 r i) ≤ (7/10)*U₁ :=
              mul_le_mul_of_nonneg_left (hU 1 (by norm_num)) (by norm_num)
            have h2 : (1-r)^4 ≤ (1-A)^4 := pow_le_pow_left₀ hd (sub_le_sub_left ha 1) 4
            have h3 : (0 : ℝ) ≤ (7/10)*U₁ := mul_nonneg (by norm_num) hU₁
            exact mul_le_mul h1 h2 (pow_nonneg hd _) h3
          _ ≤ 1+4*A+A^2 := hM
          _ ≤ _ := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_left hME hy]
    · rw [hvariance]
      calc
        _ ≤ 145*B := by gcongr
        _ ≤ Y*(1-B)^2*L := hS
        _ ≤ (x*r)*(1-r)^2*(∑' i, shiftedMomentTerm 1 r i) := by gcongr
        _ = _ := by ring

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailCoverage.lean =====
section
/-! Coverage of the full continuous saddle domain by the rational tail bounds. -/

namespace PlanePartition

private def RadiusCover (a : ℕ) : List ℕ → Prop
  | [] => 900 ≤ a
  | b :: rest => b ≤ 900 ∧ TailCell a b ∧ RadiusCover b rest

private theorem tailParameters_covered {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hr' : r < 9/10) (hn : 251 ≤ x*moment 0 r) {a : ℕ} {bs : List ℕ} (h : RadiusCover a bs)
    (ha : (gridPoint a : ℝ) ≤ r) : TailParameters x r := by
  induction bs generalizing a with
  | nil =>
    have hh : (900 : ℝ) ≤ a := by exact_mod_cast (show 900 ≤ a from h)
    rw [gridPoint_cast] at ha
    linarith
  | cons b rest ih =>
    by_cases hb : r ≤ (gridPoint b : ℝ)
    · exact tailParameters_of_cell hx hr hr'.le hn ha hb h.1 h.2.1
    · exact ih h.2.2 (le_of_lt (not_le.mp hb))

theorem tailParameters_at_saddle {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x*moment 0 r) : TailParameters x r := by
  by_cases h : (9/10 : ℝ) ≤ r
  · exact large_radius_tail hx hr h
  · have hc : RadiusCover 0 [228, 250, 261, 273, 285, 298, 312, 327, 342, 358, 374, 391, 408, 425, 442, 459, 476, 493, 510, 526, 542, 558, 573, 588, 603, 617, 631, 644, 657, 670, 682, 694, 705, 716, 727, 737, 747, 756, 765, 774, 782, 790, 797, 803, 807, 813, 820, 827, 833, 839, 845, 851, 857, 862, 867, 872, 877, 882, 886, 890, 894, 898, 900] :=
      ⟨by decide, tailCell000To228,
       by decide, tailCell228To250,
       by decide, tailCell250To261,
       by decide, tailCell261To273,
       by decide, tailCell273To285,
       by decide, tailCell285To298,
       by decide, tailCell298To312,
       by decide, tailCell312To327,
       by decide, tailCell327To342,
       by decide, tailCell342To358,
       by decide, tailCell358To374,
       by decide, tailCell374To391,
       by decide, tailCell391To408,
       by decide, tailCell408To425,
       by decide, tailCell425To442,
       by decide, tailCell442To459,
       by decide, tailCell459To476,
       by decide, tailCell476To493,
       by decide, tailCell493To510,
       by decide, tailCell510To526,
       by decide, tailCell526To542,
       by decide, tailCell542To558,
       by decide, tailCell558To573,
       by decide, tailCell573To588,
       by decide, tailCell588To603,
       by decide, tailCell603To617,
       by decide, tailCell617To631,
       by decide, tailCell631To644,
       by decide, tailCell644To657,
       by decide, tailCell657To670,
       by decide, tailCell670To682,
       by decide, tailCell682To694,
       by decide, tailCell694To705,
       by decide, tailCell705To716,
       by decide, tailCell716To727,
       by decide, tailCell727To737,
       by decide, tailCell737To747,
       by decide, tailCell747To756,
       by decide, tailCell756To765,
       by decide, tailCell765To774,
       by decide, tailCell774To782,
       by decide, tailCell782To790,
       by decide, tailCell790To797,
       by decide, tailCell797To803,
       by decide, tailCell803To807,
       by decide, tailCell807To813,
       by decide, tailCell813To820,
       by decide, tailCell820To827,
       by decide, tailCell827To833,
       by decide, tailCell833To839,
       by decide, tailCell839To845,
       by decide, tailCell845To851,
       by decide, tailCell851To857,
       by decide, tailCell857To862,
       by decide, tailCell862To867,
       by decide, tailCell867To872,
       by decide, tailCell872To877,
       by decide, tailCell877To882,
       by decide, tailCell882To886,
       by decide, tailCell886To890,
       by decide, tailCell890To894,
       by decide, tailCell894To898,
       by decide, tailCell898To900, Nat.le_refl 900⟩
    apply tailParameters_covered hx hr (not_le.mp h) hn hc
    simpa only [gridPoint_cast, Nat.cast_zero, zero_div] using hr.1.le

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMiddleGrid.lean =====
section
/-! Rounded rational bounds for the integral on the 72 intervals from three to twelve. -/

namespace PlanePartition

def binPointQ (i : ℕ) : ℚ := (24+(i : ℚ))/8

def binWeightQ (m q : ℚ) (i : ℕ) : ℚ :=
  let u := binPointQ i
  let v := binPointQ (i+1)
  m*(1/2-v^2/(24*251))*u^2/(1+v^2/q)^2

def binCostQ (m q : ℚ) (i : ℕ) : ℚ :=
  let u := binPointQ i
  let v := binPointQ (i+1)
  (v^3-u^3)/(6*(1+binWeightQ m q i/256)^256)

def intermediateAllocation : Array ℕ := #[
  378053, 335012, 294933, 258123, 224722, 194734, 168061, 144532, 123926, 105995, 90479, 77117,
  65658, 55866, 47523, 40432, 34417, 29323, 25012, 21368, 18287, 15683, 13481, 11618,
  10041, 8703, 7568, 6603, 5781, 5080, 4481, 3968, 3528, 3149, 2823, 2541,
  2297, 2085, 1901, 1741, 1602, 1480, 1373, 1280, 1198, 1126, 1063, 1007,
  959, 917, 880, 848, 821, 797, 777, 761, 747, 737, 729, 724,
  721, 721, 723, 727, 734, 743, 754, 767, 783, 801, 822, 846
]

def outerRadiiAllocation : Array ℕ := #[
  445399, 392456, 342533, 296260, 254032, 216035, 182283, 152659, 126942, 104847, 86044, 70186,
  56922, 45915, 36848, 29431, 23401, 18529, 14614, 11485, 8996, 7025, 5471, 4250,
  3294, 2548, 1968, 1517, 1169, 899, 691, 531, 408, 314, 241, 185,
  143, 110, 85, 65, 51, 39, 30, 24, 19, 15, 11, 9,
  7, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
]

def allocation (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def BinCertificate (m q : ℚ) (a : Array ℕ) : Prop :=
  (∀ i : Fin 72, binCostQ m q i ≤ (allocation a i : ℚ)/10^7) ∧
  (∑ i ∈ Finset.range 72, allocation a i) ≤ 3000000

instance (m q : ℚ) (a : Array ℕ) : Decidable (BinCertificate m q a) := by
  unfold BinCertificate
  infer_instance

set_option maxRecDepth 8000 in
theorem intermediate_bin_certificate : BinCertificate (7/10) 145 intermediateAllocation := by decide +kernel

set_option maxRecDepth 8000 in
theorem outerRadii_bin_certificate : BinCertificate (20/33) 400 outerRadiiAllocation := by decide +kernel

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailPointwise.lean =====
section
/-! Pointwise upper bounds for the possible negative part of the Fourier integrand. -/

namespace PlanePartition

open Real
open OrdinaryDarcais (normalizedIntegrand)

theorem normalizedDefect_upper {V : ℝ} (hV : 0 < V) (u : ℝ) :
    V*(1-cos (u/sqrt V)) ≤ u^2/2 := by
  have h := one_sub_sq_div_two_le_cos (x := u/sqrt V)
  have he : V*((u/sqrt V)^2/2) = u^2/2 := by
    rw [div_pow, sq_sqrt hV.le]
    field_simp
  linarith only [mul_le_mul_of_nonneg_left (show 1-cos (u/sqrt V) ≤ (u/sqrt V)^2/2 by linarith only [h]) hV.le, he]

theorem negative_integrand_le {V : ℝ} (hV : 0 ≤ V) (A θ : ℝ → ℝ) (u : ℝ) :
    -normalizedIntegrand V A θ u ≤ V*(1-cos (u/sqrt V))*exp (-A (u/sqrt V)) := by
  have hnn := mul_nonneg (mul_nonneg hV (sub_nonneg.mpr (cos_le_one (u/sqrt V)))) (exp_pos (-A (u/sqrt V))).le
  unfold normalizedIntegrand
  nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos (θ (u/sqrt V))) hnn]

theorem small_angle_damping {x r t : ℝ} (hx : 0 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1-r) : variance x r*t^2/16 ≤ damping x r t := by
  have hr₀ := hr.1
  have hd : 0 < 1-r := by linarith [hr.2]
  have hV : 0 ≤ variance x r := mul_nonneg hx (tsum_nonneg (fun k => momentTerm_nonneg 1 k hr.1.le))
  have hS₀ : 0 ≤ envelopeS r t := by unfold envelopeS; have := sub_nonneg.mpr (cos_le_one t); positivity
  have hD : 1-cos t ≤ t^2/2 := by linarith [one_sub_sq_div_two_le_cos (x := t)]
  have hS : envelopeS r t ≤ 1 := by
    have hsq : t^2 ≤ (1-r)^2 := pow_le_pow_left₀ ht ht' _
    unfold envelopeS
    rw [div_le_one (sq_pos_of_pos hd)]
    calc
      _ ≤ r*t^2 := by nlinarith only [mul_le_mul_of_nonneg_left hD hr.1.le]
      _ ≤ 1*(1-r)^2 := mul_le_mul hr.2.le hsq (sq_nonneg t) (by norm_num)
      _ = _ := one_mul _
  have hden : (1+envelopeS r t)^2 ≤ 4 := by
    calc
      _ ≤ (1+1 : ℝ)^2 := by gcongr
      _ = _ := by norm_num
  have hnum := mul_le_mul (baseVariance_ge hx hr.1.le hr.2)
    (defect_small ht (by linarith)) (mul_nonneg (by norm_num) (sq_nonneg _))
    (show 0 ≤ baseVariance x r by unfold baseVariance; positivity)
  apply le_trans _ (damping_ge_defect hx hr.1 hr.2 t)
  apply (le_div_iff₀ (by positivity)).mpr
  have hl := mul_le_mul_of_nonneg_left hden (show 0 ≤ variance x r*t^2/16 by positivity)
  change (20/33)*variance x r*((11/24)*t^2) ≤ _ at hnum
  nlinarith only [hl, hnum, mul_nonneg hV (sq_nonneg t)]

noncomputable def binWeight (m q l v : ℝ) := m*(1/2-v^2/(24*251))*l^2/(1+v^2/q)^2

theorem damping_ge_bin {x r m q l u v : ℝ} (hx : 0 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hV : 251 ≤ variance x r) (hm : 0 ≤ m) (hq : 0 < q)
    (hM : m*variance x r ≤ baseVariance x r) (hS : q*r ≤ (1-r)^2*variance x r)
    (hl : 0 ≤ l) (hlu : l ≤ u) (huv : u ≤ v) (hv : v ≤ 12) :
    binWeight m q l v ≤ damping x r (u/sqrt (variance x r)) := by
  let V := variance x r
  let t := u/sqrt V
  let c := 1/2-v^2/(24*251)
  have hp : 0 < V := by dsimp [V]; linarith
  have hδ : 0 < 1-r := by linarith [hr.2]
  have hr₀ := hr.1
  have hu₀ := hl.trans hlu
  have hv₀ := hu₀.trans huv
  have ht : 0 ≤ t := div_nonneg hu₀ (sqrt_nonneg _)
  have ht2 : t^2 = u^2/V := by rw [show t = u/sqrt V from rfl, div_pow, sq_sqrt hp.le]
  have hv2 : v^2 ≤ (12 : ℝ)^2 := pow_le_pow_left₀ hv₀ hv _
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have htbound : t^2 ≤ v^2/251 := by
    rw [ht2]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hu₀ huv _) (by norm_num) hV
  have hdef : c*t^2 ≤ 1-cos t := by
    have hh := mul_le_mul_of_nonneg_right htbound (sq_nonneg t)
    dsimp [c]
    nlinarith only [hh, cosineDefect_lower ht]
  have hdef' : 1-cos t ≤ t^2/2 := by linarith [one_sub_sq_div_two_le_cos (x := t)]
  have hS₀ : 0 ≤ envelopeS r t := by unfold envelopeS; have := sub_nonneg.mpr (cos_le_one t); positivity
  have hS' : envelopeS r t ≤ v^2/q := by
    unfold envelopeS
    rw [div_le_div_iff₀ (sq_pos_of_pos hδ) hq]
    have h₁ := mul_le_mul_of_nonneg_left hdef' (mul_nonneg hr.1.le hq.le)
    have h₂ := mul_le_mul_of_nonneg_right hS (sq_nonneg t)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀ huv 2) (sq_nonneg (1-r))
    have hEq : V*t^2 = u^2 := by rw [ht2]; field_simp
    nlinarith only [h₁,h₂,h₃,congrArg (fun z : ℝ => (1-r)^2*z) hEq]
  have hA₀ : 0 ≤ baseVariance x r := by unfold baseVariance; positivity
  have hn : m*c*l^2 ≤ baseVariance x r*(1-cos t) := by
    calc
      _ ≤ m*c*u^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlu _) (mul_nonneg hm hc)
      _ = (m*V)*(c*t^2) := by rw [ht2]; field_simp
      _ ≤ _ := mul_le_mul hM hdef (mul_nonneg hc (sq_nonneg t)) hA₀
  have hd : (1+envelopeS r t)^2 ≤ (1+v^2/q)^2 := by gcongr
  exact (div_le_div₀ (mul_nonneg hA₀ (sub_nonneg.mpr (cos_le_one t))) hn
    (by positivity) hd).trans (damping_ge_defect hx hr.1 hr.2 t)

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTailExponential.lean =====
section
/-! Explicit exponential majorants for the middle bins and the two outer integration ranges. -/

namespace PlanePartition

open Real

theorem expNegative_bound {w : ℝ} (hw : 0 ≤ w) {N : ℕ} (hN : 0 < N) :
    exp (-w) ≤ 1/(1+w/N)^N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : 1+w/N ≤ exp (w/N) := by linarith only [add_one_le_exp (w/N)]
  have hp : (1+w/N)^N ≤ exp w := by
    calc
      _ ≤ exp (w/N)^N := pow_le_pow_left₀ (by positivity) h₁ _
      _ = exp w := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [exp_neg, one_div]
  exact inv_anti₀ (by positivity) hp

private theorem cube_exp_decreases {a w : ℝ} (ha : 3 ≤ a) (haw : a ≤ w) :
    w^3*exp (-w) ≤ a^3*exp (-a) := by
  have ha₀ : 0 < a := by linarith
  have hw₀ : 0 ≤ w := by linarith
  let q := (w-a)/a
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr haw) ha₀.le
  have hEq : a*q = w-a := by dsimp [q]; field_simp
  have hratio : w ≤ a*exp q := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp q) ha₀.le
    linarith
  have he : exp (3*q) ≤ exp (w-a) := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ha hq, hEq]
  have hpow : w^3 ≤ a^3*exp (w-a) := by
    calc
      _ ≤ (a*exp q)^3 := pow_le_pow_left₀ hw₀ hratio _
      _ = a^3*exp (3*q) := by rw [mul_pow, ← exp_nat_mul]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left he (pow_nonneg ha₀.le _)
  calc
    _ ≤ (a^3*exp (w-a))*exp (-w) := mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

theorem outer_exponential_bound {V B c : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hupper : V ≤ 16*B^2) (hc : 2/5 ≤ c) (hw : 39/2 ≤ B*c) :
    π*V*sqrt V*exp (-(B*c)) ≤ 9/100 := by
  let w := B*c
  have hw₀ : 0 ≤ w := by dsimp [w]; linarith
  have hs : sqrt V ≤ 4*B := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt hV]; nlinarith only [hupper]
  have hBw : B ≤ (5/2)*w := by dsimp [w]; nlinarith only [mul_le_mul_of_nonneg_left hc hB]
  have hscale : V*sqrt V ≤ 1000*w^3 := by
    calc
      _ ≤ (16*B^2)*(4*B) := mul_le_mul hupper hs (sqrt_nonneg _) (by positivity)
      _ = 64*B^3 := by ring
      _ ≤ 64*((5/2)*w)^3 := by gcongr
      _ = _ := by ring
  have hpi : π ≤ 16/5 := by linarith [Real.pi_lt_d2]
  have hmono := cube_exp_decreases (by norm_num : (3 : ℝ) ≤ 39/2) hw
  have hex := expNegative_bound (by norm_num : (0 : ℝ) ≤ 39/2) (by decide : 0 < 4096)
  norm_cast at hex
  calc
    _ = π*(V*sqrt V)*exp (-w) := by ring
    _ ≤ ((16/5)*(1000*w^3))*exp (-w) := by gcongr
    _ = 3200*(w^3*exp (-w)) := by ring
    _ ≤ 3200*((39/2)^3*exp (-(39/2))) := mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ ≤ 3200*((39/2)^3*(1/(1+(39/2)/4096)^4096)) := by gcongr
    _ ≤ _ := by
      have hp : ((3200*((39/2)^3*(1/(1+(39/2)/4096)^4096)) : ℚ) : ℝ) ≤ ((9/100 : ℚ) : ℝ) :=
        Rat.cast_le.mpr (by decide +kernel)
      push_cast at hp
      exact hp

theorem gaussian_far_bound {u : ℝ} (hu : 12 ≤ u) :
    u^2/2*exp (-(u^2/16)) ≤ (1/100)*exp (-(u-12)) := by
  let z := (u-12)/12
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hu' : u ≤ 12*exp z := by
    have h := add_one_le_exp z
    dsimp [z] at h
    linarith
  have hpow : u^2 ≤ 144*exp (2*z) := by
    calc
      _ ≤ (12*exp z)^2 := pow_le_pow_left₀ (by linarith) hu' _
      _ = _ := by rw [mul_pow, ← exp_nat_mul]; norm_num
  have hadd : 2*z-u^2/16 ≤ -9-(u-12) := by
    dsimp [z]
    nlinarith only [sq_nonneg (u-12), hu]
  have hsmall : 72*exp (-9) ≤ 1/100 := by
    have h := expNegative_bound (by norm_num : (0 : ℝ) ≤ 9) (by decide : 0 < 1024)
    simp only [Nat.cast_ofNat] at h
    calc
      _ ≤ 72*(1/(1+(9 : ℝ)/1024)^1024) := by gcongr
      _ ≤ _ := by
        have hp : ((72*(1/(1+9/1024)^1024) : ℚ) : ℝ) ≤ ((1/100 : ℚ) : ℝ) :=
          Rat.cast_le.mpr (by decide +kernel)
        push_cast at hp
        exact hp
  calc
    _ ≤ (144*exp (2*z))/2 * exp (-(u^2/16)) := by gcongr
    _ = 72*exp (2*z-u^2/16) := by rw [sub_eq_add_neg, exp_add]; ring
    _ ≤ 72*exp (-9-(u-12)) := by gcongr
    _ = (72*exp (-9))*exp (-(u-12)) := by rw [sub_eq_add_neg (-9), exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (exp_pos _).le

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionMiddleIntegral.lean =====
section
/-! Integrate the middle-range bounds on the exact seventy-two rational bins. -/

namespace PlanePartition

open Real MeasureTheory Finset
open scoped Interval
open OrdinaryDarcais (normalizedIntegrand)

private noncomputable def binPoint (i : ℕ) : ℝ := (binPointQ i : ℝ)

private theorem binPoint_eq (i : ℕ) : binPoint i = (24+(i : ℝ))/8 := by
  simp [binPoint, binPointQ]

private theorem weight_cast (m q : ℚ) (i : ℕ) :
    (binWeightQ m q i : ℝ) = binWeight (m : ℝ) (q : ℝ) (binPoint i) (binPoint (i+1)) := by
  simp [binWeightQ, binWeight, binPoint]

private theorem cost_cast (m q : ℚ) (i : ℕ) :
    (binCostQ m q i : ℝ) = ((binPoint (i+1))^3-(binPoint i)^3)/
      (6*(1+binWeight (m : ℝ) (q : ℝ) (binPoint i) (binPoint (i+1))/256)^256) := by
  simp only [binCostQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one, weight_cast, binPoint]

theorem normalized_continuous {x r : ℝ} (hx : 0 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (normalizedIntegrand (variance x r) (damping x r) (phase x r)) := by
  have ha := damping_continuous hx hr.1.le hr.2
  have hp := phase_continuous hx hr.1.le hr.2
  unfold normalizedIntegrand
  fun_prop

private theorem integral_bin {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hV : 251 ≤ variance x r) (m q : ℚ) (a : Array ℕ) (hm : 0 ≤ (m : ℝ)) (hq : 0 < (q : ℝ))
    (hM : (m : ℝ)*variance x r ≤ baseVariance x r) (hS : (q : ℝ)*r ≤ (1-r)^2*variance x r)
    (hc : BinCertificate m q a) (i : ℕ) (hi : i < 72) :
    (∫ u in binPoint i..binPoint (i+1), -normalizedIntegrand (variance x r) (damping x r) (phase x r) u)
      ≤ (allocation a i : ℝ)/10^7 := by
  let l := binPoint i
  let v := binPoint (i+1)
  let w := binWeight (m : ℝ) (q : ℝ) l v
  have hx₀ : 0 ≤ x := by linarith
  have hp : 0 < variance x r := by linarith
  have hl : 0 ≤ l := by dsimp [l]; rw [binPoint_eq]; positivity
  have hv₀ : 0 ≤ v := by dsimp [v]; rw [binPoint_eq]; positivity
  have hv : v ≤ 12 := by
    have hh : (i : ℝ) ≤ 71 := by exact_mod_cast (show i ≤ 71 by omega)
    dsimp [v]; rw [binPoint_eq]; push_cast; linarith
  have hlv : l ≤ v := by simp only [l,v,binPoint_eq,Nat.cast_add_one]; linarith
  have hw : 0 ≤ w := by
    have hh := pow_le_pow_left₀ hv₀ hv 2
    have hv' : 0 ≤ 1/2-v^2/(24*251) := by linarith
    dsimp [w,binWeight]; positivity
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc l v) : -normalizedIntegrand (variance x r) (damping x r) (phase x r) u
      ≤ (u^2/2)*exp (-w) := by
    apply (negative_integrand_le hp.le ..).trans
    apply mul_le_mul (normalizedDefect_upper hp _) _ (exp_pos _).le (by positivity)
    exact exp_le_exp.mpr (neg_le_neg (damping_ge_bin hx₀ hr hV hm hq hM hS hl hu.1 hu.2 hv))
  have he := expNegative_bound hw (by decide : 0 < 256)
  simp only [Nat.cast_ofNat] at he
  have hmass : 0 ≤ (v^3-l^3)/6 := by
    have hh := pow_le_pow_left₀ hl hlv 3
    linarith
  have hcert := hc.1 ⟨i,hi⟩
  have hreal : (binCostQ m q i : ℝ) ≤ (allocation a i : ℝ)/10^7 := by
    have ht : (binCostQ m q i : ℝ) ≤ (((allocation a i : ℚ)/10^7 : ℚ) : ℝ) := Rat.cast_le.mpr hcert
    push_cast at ht
    exact ht
  calc
    _ ≤ ∫ u in l..v, (u^2/2)*exp (-w) := intervalIntegral.integral_mono_on hlv
      ((normalized_continuous hx₀ hr).neg.intervalIntegrable ..)
      ((show Continuous (fun u : ℝ => (u^2/2)*exp (-w)) by fun_prop).intervalIntegrable ..) hpoint
    _ = ((v^3-l^3)/6)*exp (-w) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow]
      norm_num
      ring
    _ ≤ ((v^3-l^3)/6)*(1/(1+w/256)^256) := mul_le_mul_of_nonneg_left he hmass
    _ = (binCostQ m q i : ℝ) := by
      rw [cost_cast]
      change (v^3-l^3)/6*(1/(1+w/256)^256) = (v^3-l^3)/(6*(1+w/256)^256)
      rw [div_mul_div_comm, mul_one]
    _ ≤ _ := hreal

theorem middle_integral_bound {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hV : 251 ≤ variance x r) (h : TailParameters x r) :
    -(3/10 : ℝ) ≤ ∫ u in (3 : ℝ)..12, normalizedIntegrand (variance x r) (damping x r) (phase x r) u := by
  have hx₀ : 0 ≤ x := by linarith
  let f := normalizedIntegrand (variance x r) (damping x r) (phase x r)
  have hi : ∀ i, IntervalIntegrable (fun u => -f u) volume (binPoint i) (binPoint (i+1)) :=
    fun _ => (normalized_continuous hx₀ hr).neg.intervalIntegrable ..
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 72) (fun i _ => hi i)
  have hstart : binPoint 0 = 3 := by norm_num [binPoint_eq]
  have hend : binPoint 72 = 12 := by norm_num [binPoint_eq]
  rw [hstart,hend,intervalIntegral.integral_neg] at hsum
  have sum_bound (m q : ℚ) (a : Array ℕ) (hm : 0 ≤ (m : ℝ)) (hq : 0 < (q : ℝ))
      (hM : (m : ℝ)*variance x r ≤ baseVariance x r) (hS : (q : ℝ)*r ≤ (1-r)^2*variance x r)
      (hc : BinCertificate m q a) : -(∫ u in (3 : ℝ)..12, f u) ≤ 3/10 := by
    rw [← hsum]
    calc
      _ ≤ ∑ i ∈ range 72, (allocation a i : ℝ)/10^7 := sum_le_sum (fun i hi =>
        integral_bin hx hr hV m q a hm hq hM hS hc i (mem_range.mp hi))
      _ ≤ _ := by
        rw [← sum_div, ← Nat.cast_sum, div_le_iff₀ (by norm_num)]
        have hh : ((∑ i ∈ range 72, allocation a i : ℕ) : ℝ) ≤ 3000000 := by exact_mod_cast hc.2
        linarith
  change -(3/10 : ℝ) ≤ ∫ u in (3 : ℝ)..12, f u
  rcases h.middle with h₁|h₂
  · have hh := sum_bound (7/10) 145 _ (by norm_num) (by norm_num)
      (by simpa using h₁.1) (by simpa using h₁.2) intermediate_bin_certificate
    linarith
  · have hh := sum_bound (20/33) 400 _ (by norm_num) (by norm_num)
      (by simpa using h₂.1) (by simpa using h₂.2) outerRadii_bin_certificate
    linarith

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionOuterIntegral.lean =====
section
/-! The Gaussian and large-angle estimates on the rest of the normalized Fourier integral. -/

namespace PlanePartition

open Real MeasureTheory
open scoped Interval
open OrdinaryDarcais (normalizedIntegrand)

private theorem exp_interval {R : ℝ} : (∫ u in (12 : ℝ)..R, exp (-(u-12))) ≤ 1 := by
  have hd (u : ℝ) : HasDerivAt (fun s : ℝ => -exp (-(s-12))) (exp (-(u-12))) u := by
    refine (((hasDerivAt_id u).sub_const 12).neg.exp.neg).congr_deriv ?_
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u : ℝ => exp (-(u-12))) by fun_prop).intervalIntegrable ..)]
  simp
  positivity

private theorem defect_integral {V : ℝ} (hp : 0 < V) :
    (∫ u in (0 : ℝ)..(π*sqrt V), (1-cos (u/sqrt V))) = π*sqrt V := by
  have hs := sqrt_pos.mpr hp
  have he := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := π*sqrt V) (fun t : ℝ => 1-cos t) hs.ne'
  simp only [zero_div, mul_div_cancel_right₀ _ hs.ne', smul_eq_mul] at he
  rw [he, intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..) (continuous_cos.intervalIntegrable ..)]
  simp [integral_cos, mul_comm]

theorem far_integral_bound {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x*moment 0 r) (h : TailParameters x r) :
    -(1/10 : ℝ) ≤ ∫ u in (12 : ℝ)..(π*sqrt (variance x r)),
      normalizedIntegrand (variance x r) (damping x r) (phase x r) u := by
  let V := variance x r
  let R := π*sqrt V
  let w := envelopeB x r * outerMultiplier r
  let f := normalizedIntegrand V (damping x r) (phase x r)
  let g (u : ℝ) := (1/100)*exp (-(u-12))
  let k (u : ℝ) := V*(1-cos (u/sqrt V))*exp (-w)
  have hx₀ : 0 ≤ x := by linarith
  have hr₀ := hr.1
  have hV : 251 ≤ V := saddle_variance_lower hx hr hn
  have hp : 0 < V := by linarith
  have hs := sqrt_pos.mpr hp
  have hR : 12 ≤ R := by
    have h₄ : 4 ≤ sqrt V := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
    dsimp [R]
    nlinarith only [mul_le_mul (by linarith [pi_gt_three] : (3 : ℝ) ≤ π) h₄ (by norm_num) pi_pos.le]
  have hf : Continuous f := normalized_continuous hx₀ hr
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have hB₀ : 0 ≤ envelopeB x r := by unfold envelopeB; positivity
  have hscale : π*V*sqrt V*exp (-w) ≤ 9/100 :=
    outer_exponential_bound hp.le hB₀ (saddle_variance_upper hx hr hn) (outerMultiplier_ge hr.1.le) h.outer
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc 12 R) : -f u ≤ g u + k u := by
    let t := u/sqrt V
    have hu₀ : 0 ≤ u := by linarith [hu.1]
    have ht : 0 ≤ t := div_nonneg hu₀ hs.le
    have htπ : t ≤ π := (div_le_iff₀ hs).mpr hu.2
    have hdef : 0 ≤ 1-cos t := sub_nonneg.mpr (cos_le_one _)
    have hg₀ : 0 ≤ g u := by unfold g; positivity
    have hk₀ : 0 ≤ k u := mul_nonneg (mul_nonneg hp.le hdef) (exp_pos _).le
    apply (negative_integrand_le hp.le ..).trans
    by_cases hangle : t ≤ 1-r
    · have hA : u^2/16 ≤ damping x r t := by
        have h' := small_angle_damping hx₀ hr ht hangle
        have he : V*t^2 = u^2 := by dsimp [t]; rw [div_pow, sq_sqrt hp.le]; field_simp
        change V*t^2/16 ≤ _ at h'
        rwa [he] at h'
      have hm := mul_le_mul (normalizedDefect_upper hp u) (exp_le_exp.mpr (neg_le_neg hA))
        (exp_pos _).le (by positivity)
      exact (hm.trans (gaussian_far_bound hu.1)).trans (le_add_of_nonneg_right hk₀)
    · have hA := damping_ge_outer hx₀ hr.1 hr.2 (not_le.mp hangle).le htπ
      have hm := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hA)) (mul_nonneg hp.le hdef)
      exact hm.trans (le_add_of_nonneg_left hg₀)
  have hGI : (∫ u in (12 : ℝ)..R, g u) ≤ 1/100 := by
    unfold g
    rw [intervalIntegral.integral_const_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (exp_interval (R := R)) (by norm_num : (0 : ℝ) ≤ 1/100)
  have hKI : (∫ u in (12 : ℝ)..R, k u) ≤ 9/100 := by
    have hz : 0 ≤ ∫ u in (0 : ℝ)..12, k u := intervalIntegral.integral_nonneg (by norm_num)
      (fun u _ => mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (cos_le_one _))) (exp_pos _).le)
    have hfull : (∫ u in (0 : ℝ)..R, k u) ≤ 9/100 := by
      unfold k
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, defect_integral hp]
      convert hscale using 1; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable ..) (hk.intervalIntegrable ..) (b := (12 : ℝ))] at hfull
    linarith
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hR (hf.neg.intervalIntegrable ..)
    ((hg.add hk).intervalIntegrable ..) hpoint
  change (∫ u in (12 : ℝ)..R, -f u) ≤ ∫ u in (12 : ℝ)..R, g u + k u at hbound
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hg.intervalIntegrable ..) (hk.intervalIntegrable ..)] at hbound
  change -(1/10 : ℝ) ≤ ∫ u in (12 : ℝ)..R, f u
  linarith

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTuranTail.lean =====
section
/-! Strict Turán inequality for every real parameter at least one and every index from 251 onward. -/

namespace PlanePartition

open Real MeasureTheory
open scoped Interval
open OrdinaryDarcais (normalizedIntegrand)

theorem outer_integral_at_saddle {x r : ℝ} (hx : 1 ≤ x) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 251 ≤ x*moment 0 r) :
    -(2/5 : ℝ) ≤ ∫ u in (3 : ℝ)..(π*sqrt (x*moment 1 r)),
      normalizedIntegrand (x*moment 1 r) (damping x r) (phase x r) u := by
  let f := normalizedIntegrand (variance x r) (damping x r) (phase x r)
  have hf : Continuous f := normalized_continuous (by linarith) hr
  have h := tailParameters_at_saddle hx hr hn
  have h₁ := middle_integral_bound hx hr (saddle_variance_lower hx hr hn) h
  have h₂ := far_integral_bound hx hr hn h
  change -(3/10 : ℝ) ≤ ∫ u in (3 : ℝ)..12, f u at h₁
  change -(1/10 : ℝ) ≤ ∫ u in (12 : ℝ)..(π*sqrt (variance x r)), f u at h₂
  change -(2/5 : ℝ) ≤ ∫ u in (3 : ℝ)..(π*sqrt (variance x r)), f u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..) (b := (12 : ℝ))]
  linarith

/-- For every index in the analytic range the original plane-partition coefficient
is strictly log-concave, uniformly in the full real-parameter range. -/
theorem strictTuran_tail {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 251 ≤ n) :
    planePartition x (n-1)*planePartition x (n+1) < planePartition x n^2 := by
  apply strictTuran_of_outer_integral hx hn
  intro r hr hs
  apply outer_integral_at_saddle hx hr
  rw [hs]
  exact_mod_cast hn

end PlanePartition
end

-- ===== from lean/Conjectures/HeimNeuhauserPlanePartitionTheorems.lean =====
section
/-! Full statements of Heim–Neuhauser–Tröger Conjecture 2 and Heim–Neuhauser Conjecture 1. -/

namespace PlanePartition

/-- Strict polynomial Turán inequality for all real parameters at least one and all indices at least twelve. -/
theorem heim_neuhauser_troeger_turan {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 12 ≤ n) :
    planePartition x (n-1)*planePartition x (n+1) < planePartition x n^2 := by
  by_cases h : n ≤ 250
  · exact strictTuran_finite hx hn h
  · exact strictTuran_tail hx (by omega)

/-- Both original strict root inequalities, in their stated open and closed parameter ranges. -/
theorem heim_neuhauser_polynomization :
    (∀ (x : ℝ), 5 < x → ∀ n ≥ 1, RootDecrease x n) ∧
    (∀ (x : ℝ), 1 ≤ x → ∀ n ≥ 6, RootDecrease x n) :=
  original_root_of_turan_tail (fun _ hx _ hn => (strictTuran_tail hx hn).le)

end PlanePartition
end

open Prove2MePlanePartitionRoots

open scoped BigOperators

/-! Bridge (new for this port): the platform's recursive `coefficient` is the repository's
`planePartition`, and the root comparison is equivalent to `RootDecrease`. -/
namespace PlaneBridge

theorem coefficient_eq (x : ℝ) (n : ℕ) :
    coefficient x n = if n = 0 then 1 else x / (n : ℝ) * ∑ k : Fin n,
      coefficient x (n-1-k.val) * (∑ d ∈ (k.val+1).divisors, ((d : ℝ)^2)) := by
  conv_lhs => rw [coefficient, Nat.strongRecOn, WellFounded.fix_eq]
  by_cases h : n = 0
  · subst h; rfl
  · rw [dif_neg h, if_neg h]
    rfl

theorem coefficient_eq_planePartition (x : ℝ) (n : ℕ) :
    coefficient x n = PlanePartition.planePartition x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [coefficient_eq, if_pos rfl, PlanePartition.planePartition_zero]
    · rw [coefficient_eq, if_neg (Nat.succ_ne_zero n)]
      have hr := PlanePartition.planePartition_recurrence x n
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hs : (∑ k : Fin (n+1), coefficient x (n+1-1-k.val) *
          (∑ d ∈ (k.val+1).divisors, ((d : ℝ)^2))) =
          ∑ k ∈ Finset.range (n + 1), (PlanePartition.divisorSquareSum (k + 1) : ℝ) *
            PlanePartition.planePartition x (n - k) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => coefficient x (n+1-1-k) *
          (∑ d ∈ (k+1).divisors, ((d : ℝ)^2))) (n+1)]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < n + 1 := Finset.mem_range.mp hk
        rw [show n + 1 - 1 - k = n - k by omega, ih (n - k) (by omega), mul_comm]
        unfold PlanePartition.divisorSquareSum
        push_cast
        rfl
      rw [hs]
      field_simp
      rw [← hr]

theorem root_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n)
    (h : b ^ n < a ^ (n + 1)) :
    b ^ (1 / ((n + 1 : ℕ) : ℝ)) < a ^ (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  apply lt_of_pow_lt_pow_left₀ (n * (n + 1)) (Real.rpow_nonneg ha.le _)
  have e1 : (b ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n * (n + 1)) = b ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_natCast b n]
    congr 1
    push_cast
    field_simp
  have e2 : (a ^ (1 / (n : ℝ))) ^ (n * (n + 1)) = a ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a (n + 1)]
    congr 1
    push_cast
    field_simp
  rw [e1, e2]
  exact h

end PlaneBridge

theorem solution (x : ℝ) (n : ℕ)
    (_h : (5 < x ∧ 1 ≤ n) ∨ (1 ≤ x ∧ 6 ≤ n)) :
    root x (n+1) < root x n := by
  have H := PlanePartition.heim_neuhauser_polynomization
  have hx : 0 < x := by rcases _h with h | h <;> linarith [h.1]
  have hn : 1 ≤ n := by rcases _h with h | h <;> omega
  have hd : PlanePartition.RootDecrease x n := by
    rcases _h with h | h
    · exact H.1 x h.1 n h.2
    · exact H.2 x h.1 n h.2
  unfold root
  rw [PlaneBridge.coefficient_eq_planePartition, PlaneBridge.coefficient_eq_planePartition]
  exact PlaneBridge.root_lt (PlanePartition.planePartition_pos hx n)
    (PlanePartition.planePartition_pos hx (n+1)) hn hd
