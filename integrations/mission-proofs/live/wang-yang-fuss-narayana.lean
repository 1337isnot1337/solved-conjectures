import Mathlib
import Definitions.Def_Prove2MeFussNarayana

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/WangYangFussNarayana{Defs,Matrix,Det,Criteria,}.lean. The proof is
credited by the repository to OpenAI Codex and Cinna Davis (curators); the five Lean source files
were contributed by Adam Benazouz (https://github.com/1337isnot1337/solved-conjectures/pull/840).
The conjecture is Yi Wang and Arthur L. B. Yang's.

The section from integrations/prove2me/Compat/MatrixTotallyNonneg.lean is a backport of
Mathlib's Mathlib/LinearAlgebra/Matrix/Determinant/TotallyNonneg.lean (Copyright (c) 2026
Yaël Dillies, released under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0),
adapted in that repository for Lean 4.33.1; it is included unmodified apart from its import lines.

The solved-conjectures files are used under the MIT License:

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

Changes for Prove2Me: the five modules and the backport merged into one file in dependency order
(imports removed, each module wrapped in its own `section`); for the platform's Lean v4.33.1 /
Mathlib 0df444a, the lemma names `dite_eq_left`/`dite_eq_right`/`ite_eq_left`/`ite_eq_right`
replaced by `dif_pos`/`dif_neg`/`if_pos`/`if_neg` (the repository's own replay patch); and the final
theorem `solution`, which applies `wang_yang_fuss_narayana_conjecture` (the platform's definitions
unfold to the same terms as the original ones).
-/

-- ===== from lean/Conjectures/WangYangFussNarayanaDefs.lean =====
section
/-!
# Fuss–Narayana Matrices and Exact Product Identities

Defines the six Fuss–Narayana arrays from Conjecture 4.1 of Yi Wang and Arthur L. B. Yang,
*Total positivity of Narayana matrices*, Discrete Mathematics 341 (2018), and proves the
exact product identities (2), (3), and (4) from `results/wang-yang-fuss-narayana/proof.md`:
- `matB`, `matA`: the ordinary Type B and Type A triangles;
- `matBRev`, `matARev`: their row reversals;
- `matBSquare`, `matASquare`: the Type B and Type A squares `B(n + k, k)` and `A(n + k, k)`.
-/

namespace Conjectures.WangYangFussNarayana

open Finset
open scoped BigOperators

/-- Type B Fuss–Narayana entry `B(n, k) = C(n, k) * C(m * n, n - k)` (zero when `k > n`). -/
def fussNarayanaB (m n k : ℕ) : ℝ :=
  if k ≤ n then (Nat.choose n k : ℝ) * (Nat.choose (m * n) (n - k) : ℝ) else 0

/-- Type A Fuss–Narayana entry `A(n, k) = (1 / (n + 1)) * C(n + 1, k) * C(m * (n + 1), n - k)`
(zero when `k > n`). -/
noncomputable def fussNarayanaA (m n k : ℕ) : ℝ :=
  if k ≤ n then
    ((Nat.choose (n + 1) k : ℝ) * (Nat.choose (m * (n + 1)) (n - k) : ℝ)) / ((n + 1 : ℕ) : ℝ)
  else 0

/-- Ordinary Type B Fuss–Narayana triangle `[B(n, k)]_{n, k ≥ 0}`. -/
def matB (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaB m n k

/-- Ordinary Type A Fuss–Narayana triangle `[A(n, k)]_{n, k ≥ 0}`. -/
noncomputable def matA (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaA m n k

/-- Row-reversed Type B Fuss–Narayana triangle `[B(n, n - k)]_{n, k ≥ 0}` (zero for `k > n`). -/
def matBRev (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k =>
  if k ≤ n then fussNarayanaB m n (n - k) else 0

/-- Row-reversed Type A Fuss–Narayana triangle `[A(n, n - k)]_{n, k ≥ 0}` (zero for `k > n`). -/
noncomputable def matARev (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k =>
  if k ≤ n then fussNarayanaA m n (n - k) else 0

/-- Type B Fuss–Narayana square `[B(n + k, k)]_{n, k ≥ 0}`. -/
def matBSquare (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaB m (n + k) k

/-- Type A Fuss–Narayana square `[A(n + k, k)]_{n, k ≥ 0}`. -/
noncomputable def matASquare (m : ℕ) : Matrix ℕ ℕ ℝ := fun n k => fussNarayanaA m (n + k) k

/-- Unified family `entry m s n k`: `s = 0` is Type B, `s = 1` is Type A. -/
noncomputable def fussEntry (m s n k : ℕ) : ℝ :=
  if k ≤ n then
    ((Nat.choose (n + s) k : ℝ) * (Nat.choose (m * (n + s)) (n - k) : ℝ)) /
      (if s = 0 then (1 : ℝ) else ((n + 1 : ℕ) : ℝ))
  else 0

theorem fussEntry_zero (m n k : ℕ) : fussEntry m 0 n k = fussNarayanaB m n k := by
  simp [fussEntry, fussNarayanaB]

theorem fussEntry_one (m n k : ℕ) : fussEntry m 1 n k = fussNarayanaA m n k := by
  simp [fussEntry, fussNarayanaA]

theorem fussNarayanaB_eq (m n k : ℕ) :
    fussNarayanaB m n k = (Nat.choose n k : ℝ) * (Nat.choose (m * n) (n - k) : ℝ) := by
  unfold fussNarayanaB
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    simp

/-- First-column entries are strictly positive for `m ≥ 1`. -/
theorem fussEntry_col_zero_pos {m : ℕ} (hm : 1 ≤ m) (s n : ℕ) :
    0 < fussEntry m s n 0 := by
  have hle : n ≤ m * (n + s) := by nlinarith
  have hc : 0 < Nat.choose (m * (n + s)) n := Nat.choose_pos hle
  unfold fussEntry
  simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
  split_ifs
  · simp [Nat.cast_pos.mpr hc]
  · exact div_pos (Nat.cast_pos.mpr hc) (by positivity)

/-! ### Unified square array and ratio identity (2) -/

/-- Unified square entry `S_s(n, k) = C(n + k, n) * C(m * (n + k + s), n)`. -/
def squareUnified (m s n k : ℕ) : ℝ :=
  (Nat.choose (n + k) n : ℝ) * (Nat.choose (m * (n + k + s)) n : ℝ)

theorem squareUnified_pos {m : ℕ} (hm : 1 ≤ m) (s n k : ℕ) :
    0 < squareUnified m s n k := by
  have h1 : 0 < Nat.choose (n + k) n := Nat.choose_pos (Nat.le_add_right n k)
  have h2 : 0 < Nat.choose (m * (n + k + s)) n := Nat.choose_pos (by nlinarith)
  exact mul_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)

theorem matBSquare_eq_squareUnified (m n k : ℕ) :
    matBSquare m n k = squareUnified m 0 n k := by
  simp only [matBSquare, fussNarayanaB, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
    squareUnified, Nat.add_zero]
  rw [Nat.choose_symm_add]

theorem matASquare_eq_squareUnified (m n k : ℕ) :
    matASquare m n k = squareUnified m 1 n k / ((n + 1 : ℕ) : ℝ) := by
  simp only [matASquare, fussNarayanaA, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
    squareUnified]
  have hnat : (n + 1) * Nat.choose (n + k + 1) k = (n + k + 1) * Nat.choose (n + k) n := by
    have h1 : Nat.choose (n + k + 1) k = Nat.choose (n + k + 1) (n + 1) := by
      have hsym := Nat.choose_symm (by omega : k ≤ n + k + 1)
      have hsub : n + k + 1 - k = n + 1 := by omega
      rw [hsub] at hsym
      exact hsym.symm
    rw [h1, Nat.add_one_mul_choose_eq]
    ring
  have hreal : ((n + 1 : ℕ) : ℝ) * (Nat.choose (n + k + 1) k : ℝ) =
      ((n + k + 1 : ℕ) : ℝ) * (Nat.choose (n + k) n : ℝ) := by
    exact_mod_cast hnat
  have hne1 : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hne1 hne2]
  calc
    (Nat.choose (n + k + 1) k : ℝ) * (Nat.choose (m * (n + k + 1)) n : ℝ) * ((n + 1 : ℕ) : ℝ)
        = (((n + 1 : ℕ) : ℝ) * (Nat.choose (n + k + 1) k : ℝ)) *
            (Nat.choose (m * (n + k + 1)) n : ℝ) := by ring
    _ = (((n + k + 1 : ℕ) : ℝ) * (Nat.choose (n + k) n : ℝ)) *
            (Nat.choose (m * (n + k + 1)) n : ℝ) := by rw [hreal]
    _ = (Nat.choose (n + k) n : ℝ) * (Nat.choose (m * (n + k + 1)) n : ℝ) *
            ((n + k + 1 : ℕ) : ℝ) := by ring

/-- Helper: stepping the top parameter of a binomial coefficient by `1`. -/
theorem choose_succ_left_mul_sub (N n : ℕ) (h : n ≤ N) :
    (N + 1 - n) * Nat.choose (N + 1) n = (N + 1) * Nat.choose N n := by
  have h1 := Nat.add_one_mul_choose_eq N (N - n)
  have hsym1 : Nat.choose N (N - n) = Nat.choose N n := Nat.choose_symm h
  have hsym2 : Nat.choose (N + 1) (N - n + 1) = Nat.choose (N + 1) n := by
    have hle : N - n + 1 ≤ N + 1 := by omega
    have hsub : N + 1 - (N - n + 1) = n := by omega
    have hsym := Nat.choose_symm hle
    rw [hsub] at hsym
    exact hsym.symm
  rw [hsym1, hsym2] at h1
  have h2 : N - n + 1 = N + 1 - n := by omega
  rw [h2] at h1
  linarith

/-- Helper: ratio of `C(N + m, n) / C(N, n)` as a product of `m` fractions. -/
theorem choose_add_div_choose (N n m : ℕ) (h : n ≤ N) :
    (Nat.choose (N + m) n : ℝ) / (Nat.choose N n : ℝ) =
      ∏ r ∈ Finset.range m,
        ((N + r + 1 : ℕ) : ℝ) / ((N + r + 1 - n : ℕ) : ℝ) := by
  induction m with
  | zero =>
    have hpos : (Nat.choose N n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos h)).ne'
    simp [div_self hpos]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hstep : (Nat.choose (N + m + 1) n : ℝ) * ((N + m + 1 - n : ℕ) : ℝ) =
        (Nat.choose (N + m) n : ℝ) * ((N + m + 1 : ℕ) : ℝ) := by
      have hnat := choose_succ_left_mul_sub (N + m) n (by omega)
      have hreal : ((N + m + 1 - n : ℕ) : ℝ) * (Nat.choose (N + m + 1) n : ℝ) =
          ((N + m + 1 : ℕ) : ℝ) * (Nat.choose (N + m) n : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hc0 : (Nat.choose N n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos h)).ne'
    have hden : ((N + m + 1 - n : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N + m + 1 - n := by omega
      positivity
    rw [← Nat.add_assoc, div_mul_div_comm, div_eq_div_iff hc0 (mul_ne_zero hc0 hden)]
    calc
      (Nat.choose (N + m + 1) n : ℝ) * ((Nat.choose N n : ℝ) * ((N + m + 1 - n : ℕ) : ℝ))
          = (Nat.choose N n : ℝ) *
              ((Nat.choose (N + m + 1) n : ℝ) * ((N + m + 1 - n : ℕ) : ℝ)) := by ring
      _ = (Nat.choose N n : ℝ) *
              ((Nat.choose (N + m) n : ℝ) * ((N + m + 1 : ℕ) : ℝ)) := by rw [hstep]
      _ = (Nat.choose (N + m) n : ℝ) * ((N + m + 1 : ℕ) : ℝ) * (Nat.choose N n : ℝ) := by ring

/-- Exact square ratio identity (Formula (2) in `proof.md`). -/
theorem squareUnified_succ_col {m : ℕ} (hm : 1 ≤ m) (s n k : ℕ) :
    squareUnified m s n (k + 1) / squareUnified m s n k =
      (∏ r ∈ Finset.range m,
        ((n : ℝ) + ((k + s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / (m : ℝ)) /
          (((m - 1 : ℕ) : ℝ) / (m : ℝ) * (n : ℝ) +
            ((k + s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / (m : ℝ))) *
        (((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hfirst :
      (Nat.choose (n + (k + 1)) n : ℝ) / (Nat.choose (n + k) n : ℝ) =
        ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
    have hnat : (k + 1) * Nat.choose (n + k + 1) n = (n + k + 1) * Nat.choose (n + k) n := by
      simpa [show n + k + 1 - n = k + 1 by omega] using
        choose_succ_left_mul_sub (n + k) n (Nat.le_add_right n k)
    have hreal : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + k + 1) n : ℝ) =
        ((n + k + 1 : ℕ) : ℝ) * (Nat.choose (n + k) n : ℝ) := by
      exact_mod_cast hnat
    have hc : (Nat.choose (n + k) n : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n k))).ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show n + (k + 1) = n + k + 1 by omega, div_eq_div_iff hc hk1]
    have hadd : (n : ℝ) + ((k + 1 : ℕ) : ℝ) = ((n + k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hadd]
    linarith
  have hsecond :
      (Nat.choose (m * (n + (k + 1) + s)) n : ℝ) / (Nat.choose (m * (n + k + s)) n : ℝ) =
        ∏ r ∈ Finset.range m,
          ((n : ℝ) + ((k + s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / (m : ℝ)) /
            (((m - 1 : ℕ) : ℝ) / (m : ℝ) * (n : ℝ) +
              ((k + s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rw [show m * (n + (k + 1) + s) = m * (n + k + s) + m by ring]
    rw [choose_add_div_choose (m * (n + k + s)) n m (by nlinarith)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hsub_le : n ≤ m * (n + k + s) + r + 1 := by nlinarith
    have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hcast_sub : ((m * (n + k + s) + r + 1 - n : ℕ) : ℝ) =
        ((m * (n + k + s) + r + 1 : ℕ) : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hsub_le]
    rw [hcast_m, hcast_sub]
    have hd1 : ((m * (n + k + s) + r + 1 : ℕ) : ℝ) - (n : ℝ) ≠ 0 := by
      have : n < m * (n + k + s) + r + 1 := by nlinarith
      have hlt : (n : ℝ) < ((m * (n + k + s) + r + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hd2 : ((m : ℝ) - 1) / (m : ℝ) * (n : ℝ) + ((k + s : ℕ) : ℝ) +
        ((r + 1 : ℕ) : ℝ) / (m : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) * (n : ℝ) := by
        have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        positivity
      have h2 : (0 : ℝ) ≤ ((k + s : ℕ) : ℝ) := by positivity
      have h3 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
      linarith
    rw [div_eq_div_iff hd1 hd2]
    field_simp [hm_ne]
    push_cast
    ring
  unfold squareUnified
  rw [mul_div_mul_comm, hfirst, hsecond, mul_comm]

/-! ### Ordinary triangle product identity (3) -/

/-- Exact ordinary triangle product formula (Formula (3) in `proof.md`):
`k! * entry(m, s, n, k) = entry(m, s, n, 0) * ∏_{j < k} ((n - j + s)(n - j)) / ((m - 1)n + ms + j + 1)`.
Valid for ALL `n, k : ℕ` (including `k > n`, where both sides are zero). -/
theorem ordinary_product_identity {m : ℕ} (hm : 1 ≤ m) (s n k : ℕ) :
    (k.factorial : ℝ) * fussEntry m s n k =
      fussEntry m s n 0 *
        ∏ j ∈ Finset.range k,
          ((((n : ℝ) - (j : ℝ) + (s : ℝ)) * ((n : ℝ) - (j : ℝ))) /
            (((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (j : ℝ) + 1)) := by
  by_cases hkn : k ≤ n
  · induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
      have hden_pos :
          0 < ((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (k : ℝ) + 1 := by
        positivity
      have hden_ne :
          ((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (k : ℝ) + 1 ≠ 0 := hden_pos.ne'
      rw [mul_div_assoc', eq_div_iff hden_ne]
      -- Cancel common divisor of `fussEntry` and check the binomial step in `ℕ`.
      have hstep_nat1 :
          (k + 1) * Nat.choose (n + s) (k + 1) = (n + s - k) * Nat.choose (n + s) k := by
        have := Nat.choose_succ_right_eq (n + s) k
        linarith
      have hstep_nat2 :
          ((m - 1) * n + m * s + k + 1) * Nat.choose (m * (n + s)) (n - (k + 1)) =
            (n - k) * Nat.choose (m * (n + s)) (n - k) := by
        have h1 := Nat.choose_succ_right_eq (m * (n + s)) (n - (k + 1))
        have hsub1 : n - (k + 1) + 1 = n - k := by omega
        have hsub2 : m * (n + s) - (n - (k + 1)) = (m - 1) * n + m * s + k + 1 := by
          have : m * (n + s) = (m - 1) * n + n + m * s := by
            cases m with
            | zero => omega
            | succ m' => simp only [Nat.add_sub_cancel]; ring
          omega
        rw [hsub1, hsub2] at h1
        linarith
      have hreal1 :
          ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + s) (k + 1) : ℝ) =
            ((n : ℝ) - (k : ℝ) + (s : ℝ)) * (Nat.choose (n + s) k : ℝ) := by
        have hcast : ((n + s - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + (s : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ n + s)]
          push_cast; ring
        rw [← hcast]
        exact_mod_cast hstep_nat1
      have hreal2 :
          (((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (k : ℝ) + 1) *
              (Nat.choose (m * (n + s)) (n - (k + 1)) : ℝ) =
            ((n : ℝ) - (k : ℝ)) * (Nat.choose (m * (n + s)) (n - k) : ℝ) := by
        have hcast1 : (((m - 1) * n + m * s + k + 1 : ℕ) : ℝ) =
            ((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (k : ℝ) + 1 := by
          push_cast; ring
        have hcast2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ n)]
        rw [← hcast1, ← hcast2]
        exact_mod_cast hstep_nat2
      unfold fussEntry
      simp only [hkn, show k ≤ n by omega, ite_true, Nat.factorial_succ, Nat.cast_mul]
      set divS : ℝ := if s = 0 then (1 : ℝ) else ((n + 1 : ℕ) : ℝ)
      calc
        ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) *
            ((Nat.choose (n + s) (k + 1) : ℝ) * (Nat.choose (m * (n + s)) (n - (k + 1)) : ℝ) / divS) *
            (((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (k : ℝ) + 1)
            = (k.factorial : ℝ) / divS *
                ((((k + 1 : ℕ) : ℝ) * (Nat.choose (n + s) (k + 1) : ℝ)) *
                  ((((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (k : ℝ) + 1) *
                    (Nat.choose (m * (n + s)) (n - (k + 1)) : ℝ))) := by ring
        _ = (k.factorial : ℝ) / divS *
                ((((n : ℝ) - (k : ℝ) + (s : ℝ)) * (Nat.choose (n + s) k : ℝ)) *
                  (((n : ℝ) - (k : ℝ)) * (Nat.choose (m * (n + s)) (n - k) : ℝ))) := by
              rw [hreal1, hreal2]
        _ = (k.factorial : ℝ) *
              ((Nat.choose (n + s) k : ℝ) * (Nat.choose (m * (n + s)) (n - k) : ℝ) / divS) *
              (((n : ℝ) - (k : ℝ) + (s : ℝ)) * ((n : ℝ) - (k : ℝ))) := by ring
  · -- When `k > n`, both sides are 0 because the `j = n` factor vanishes.
    have hlt : n < k := Nat.lt_of_not_ge hkn
    have hlhs : fussEntry m s n k = 0 := by simp [fussEntry, hkn]
    rw [hlhs, mul_zero]
    symm
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_)
    simp

/-! ### Reversed triangle product identity (4) -/

/-- Falling factorial product `∏_{j < k} (n - j) = k! * C(n, k)` over `ℝ`, valid for all `n, k`. -/
theorem prod_sub_eq_factorial_mul_choose (n k : ℕ) :
    (∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ))) = (k.factorial : ℝ) * (Nat.choose n k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    by_cases hkn : k ≤ n
    · have hnat := Nat.choose_succ_right_eq n k
      have hreal : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (Nat.choose n k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        rw [← Nat.cast_sub hkn]
        exact_mod_cast hnat
      calc
        (k.factorial : ℝ) * (Nat.choose n k : ℝ) * ((n : ℝ) - (k : ℝ))
            = (k.factorial : ℝ) * ((Nat.choose n k : ℝ) * ((n : ℝ) - (k : ℝ))) := by ring
        _ = (k.factorial : ℝ) * ((Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by rw [hreal]
        _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * (Nat.choose n (k + 1) : ℝ) := by ring
    · have h1 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]

theorem matBRev_eq (m n k : ℕ) :
    matBRev m n k = (Nat.choose n k : ℝ) * (Nat.choose (m * n) k : ℝ) := by
  unfold matBRev fussNarayanaB
  by_cases hkn : k ≤ n
  · simp only [hkn, Nat.sub_le, ite_true, Nat.sub_sub_self hkn]
    rw [Nat.choose_symm hkn]
  · simp only [hkn, ite_false]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

theorem matARev_eq (m n k : ℕ) :
    matARev m n k =
      ((Nat.choose n k : ℝ) * (Nat.choose (m * (n + 1)) k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  unfold matARev fussNarayanaA
  by_cases hkn : k ≤ n
  · simp only [hkn, Nat.sub_le, ite_true, Nat.sub_sub_self hkn]
    have hnat : (k + 1) * Nat.choose (n + 1) (n - k) = (n + 1) * Nat.choose n k := by
      have hsym : Nat.choose (n + 1) (n - k) = Nat.choose (n + 1) (k + 1) := by
        have := Nat.choose_symm (by omega : n - k ≤ n + 1)
        have hsub : n + 1 - (n - k) = k + 1 := by omega
        rw [hsub] at this
        exact this.symm
      rw [hsym, Nat.add_one_mul_choose_eq]
      ring
    have hreal : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (n - k) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
      exact_mod_cast hnat
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hn1 hk1]
    calc
      (Nat.choose (n + 1) (n - k) : ℝ) * (Nat.choose (m * (n + 1)) k : ℝ) * ((k + 1 : ℕ) : ℝ)
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (n - k) : ℝ)) *
              (Nat.choose (m * (n + 1)) k : ℝ) := by ring
      _ = (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) *
              (Nat.choose (m * (n + 1)) k : ℝ) := by rw [hreal]
      _ = (Nat.choose n k : ℝ) * (Nat.choose (m * (n + 1)) k : ℝ) * ((n + 1 : ℕ) : ℝ) := by ring
  · simp only [hkn, ite_false]
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

/-- Exact reversed triangle product identity (Formula (4) in `proof.md`). -/
theorem reversed_product_identity {m : ℕ} (hm : 1 ≤ m) (s n k : ℕ) :
    (∏ j ∈ Finset.range k, (((n : ℝ) - (j : ℝ)) * ((n : ℝ) - ((j : ℝ) / (m : ℝ) - (s : ℝ))))) =
      ((k.factorial : ℝ) ^ 2 / (m : ℝ) ^ k) *
        ((Nat.choose n k : ℝ) * (Nat.choose (m * (n + s)) k : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_mul_distrib, prod_sub_eq_factorial_mul_choose n k]
  have h2 :
      (∏ j ∈ Finset.range k, ((n : ℝ) - ((j : ℝ) / (m : ℝ) - (s : ℝ)))) =
        (∏ j ∈ Finset.range k, (((m * (n + s) : ℕ) : ℝ) - (j : ℝ))) / (m : ℝ) ^ k := by
    rw [show (m : ℝ) ^ k = ∏ _j ∈ Finset.range k, (m : ℝ) by simp]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp [hm_ne]
    push_cast
    ring
  rw [h2, prod_sub_eq_factorial_mul_choose (m * (n + s)) k]
  ring

end Conjectures.WangYangFussNarayana
end

-- ===== from integrations/prove2me/Compat/MatrixTotallyNonneg.lean =====
section
/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license.
Adapted for Lean 4.33.1 from Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679,
Mathlib/LinearAlgebra/Matrix/Determinant/TotallyNonneg.lean.
-/

/-! The portion of the newer Mathlib API used by the Wang–Yang proof replay. -/

namespace Matrix

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]
  {M : Matrix ι ι R} {f g : κ → ι}

def IsTotallyNonneg (M : Matrix ι ι R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ι⦄, StrictMono rows → StrictMono cols →
    0 ≤ (M.submatrix rows cols).det

protected theorem IsTotallyNonneg.submatrix (hM : M.IsTotallyNonneg) (hf : StrictMono f)
    (hg : StrictMono g) : (M.submatrix f g).IsTotallyNonneg :=
  fun _ _ _ hrows hcols => by simpa using hM (hf.comp hrows) (hg.comp hcols)

protected theorem IsTotallyNonneg.transpose (hM : M.IsTotallyNonneg) :
    Mᵀ.IsTotallyNonneg := fun _ _ _ hrows hcols => by
  simp [← transpose_submatrix, hM hcols hrows]

private theorem diagonal_isTotallyNonneg [IsOrderedRing R] [DecidableEq ι] {d : ι → R}
    (hd : 0 ≤ d) : (diagonal d).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  by_cases hrange : Set.range rows = Set.range cols
  · have he : OrderEmbedding.ofStrictMono rows hrows = OrderEmbedding.ofStrictMono cols hcols :=
      OrderEmbedding.range_inj.mp hrange
    have hfun : rows = cols := congrArg (fun e : Fin n ↪o ι => (e : Fin n → ι)) he
    rw [hfun, submatrix_diagonal _ _ hcols.injective, det_diagonal]
    exact Finset.prod_nonneg fun _ _ => hd _
  · have hnsub : ¬ Set.range rows ⊆ Set.range cols := by
      intro hsub
      apply hrange
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [Set.ncard_range_of_injective hcols.injective, Set.ncard_range_of_injective hrows.injective]
    obtain ⟨_, ⟨i, _⟩, _⟩ := Set.not_subset.mp hnsub
    have : ∀ j, rows i ≠ cols j := by grind
    simp [det_eq_zero_of_row_eq_zero i, this]

@[simp] protected theorem IsTotallyNonneg.one [IsOrderedRing R] [DecidableEq ι] :
    (1 : Matrix ι ι R).IsTotallyNonneg :=
  diagonal_isTotallyNonneg zero_le_one

end Matrix
end

-- ===== from lean/Conjectures/WangYangFussNarayanaMatrix.lean =====
section
/-!
# Total Positivity and Total Nonnegativity Matrix Tools

General determinant and total-positivity primitives used in the proof of
Wang–Yang's Fuss–Narayana conjecture:
- `IsStrictlyTotallyPos` (strict positivity of every finite minor);
- row/column positive scaling, finite-section lifts, and topological limits of TN matrices;
- column multilinearity of determinants;
- the Cauchy–Binet formula and closure of `Matrix.IsTotallyNonneg` under finite matrix products;
- block-diagonal extension `blockDiagOne`, elementary subdiagonal additions `I + c E_{1, 0}`,
  lower-triangular all-ones matrices, and nonnegative lower-bidiagonal matrices.
-/

namespace Conjectures.WangYangFussNarayana

open Matrix Filter Topology Finset
open scoped BigOperators

/-- A matrix is strictly totally positive (STP) if every finite minor has strictly positive
determinant. -/
def IsStrictlyTotallyPos {ι R : Type*} [PartialOrder ι] [CommRing R] [PartialOrder R]
    (M : Matrix ι ι R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ι⦄, StrictMono rows → StrictMono cols →
    0 < (M.submatrix rows cols).det

theorem IsStrictlyTotallyPos.submatrix {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] {M : Matrix ι ι R} {f g : κ → ι}
    (hM : IsStrictlyTotallyPos M) (hf : StrictMono f) (hg : StrictMono g) :
    IsStrictlyTotallyPos (M.submatrix f g) :=
  fun _ _ _ hrows hcols => by simpa using hM (hf.comp hrows) (hg.comp hcols)

theorem IsStrictlyTotallyPos.isTotallyNonneg {ι R : Type*} [PartialOrder ι]
    [CommRing R] [PartialOrder R] {M : Matrix ι ι R} (hM : IsStrictlyTotallyPos M) :
    M.IsTotallyNonneg :=
  fun _ _ _ hrows hcols => (hM hrows hcols).le

theorem det_submatrix_row_col_scale {ι R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix ι ι R) (r c : ι → R) (rows cols : Fin n → ι) :
    ((Matrix.of fun i j => r i * M i j * c j).submatrix rows cols).det =
      (∏ i : Fin n, r (rows i)) * (M.submatrix rows cols).det * (∏ j : Fin n, c (cols j)) := by
  have hmat :
      (Matrix.of fun i j => r i * M i j * c j).submatrix rows cols =
        Matrix.diagonal (fun i => r (rows i)) * (M.submatrix rows cols) *
          Matrix.diagonal (fun j => c (cols j)) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

theorem IsStrictlyTotallyPos.of_row_col_scale {ι : Type*} [PartialOrder ι]
    {M N : Matrix ι ι ℝ} {r c : ι → ℝ}
    (hN : IsStrictlyTotallyPos N)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hMN : ∀ i j, M i j = r i * N i j * c j) :
    IsStrictlyTotallyPos M := by
  intro n rows cols hrows hcols
  have hM : M = Matrix.of (fun i j => r i * N i j * c j) := by
    ext i j
    exact hMN i j
  rw [hM, det_submatrix_row_col_scale]
  have hrp : 0 < ∏ i : Fin n, r (rows i) := Finset.prod_pos fun i _ => hr (rows i)
  have hcp : 0 < ∏ j : Fin n, c (cols j) := Finset.prod_pos fun j _ => hc (cols j)
  exact mul_pos (mul_pos hrp (hN hrows hcols)) hcp

theorem isTotallyNonneg_of_row_col_scale {ι : Type*} [PartialOrder ι]
    {M N : Matrix ι ι ℝ} {r c : ι → ℝ}
    (hN : N.IsTotallyNonneg)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hMN : ∀ i j, M i j = r i * N i j * c j) :
    M.IsTotallyNonneg := by
  intro n rows cols hrows hcols
  have hM : M = Matrix.of (fun i j => r i * N i j * c j) := by
    ext i j
    exact hMN i j
  rw [hM, det_submatrix_row_col_scale]
  have hrp : 0 ≤ ∏ i : Fin n, r (rows i) := Finset.prod_nonneg fun i _ => hr (rows i)
  have hcp : 0 ≤ ∏ j : Fin n, c (cols j) := Finset.prod_nonneg fun j _ => hc (cols j)
  exact mul_nonneg (mul_nonneg hrp (hN hrows hcols)) hcp

/-- A `ℕ × ℕ` matrix is TN if every leading `N × N` finite section is TN. -/
theorem isTotallyNonneg_of_fin_sections {M : Matrix ℕ ℕ ℝ}
    (hM : ∀ N : ℕ, (M.submatrix (Fin.val : Fin N → ℕ) Fin.val).IsTotallyNonneg) :
    M.IsTotallyNonneg := by
  intro k rows cols hrows hcols
  let g : Fin k → ℕ := fun i => max (rows i) (cols i)
  let N : ℕ := Finset.univ.sup g + 1
  have hr_lt : ∀ i : Fin k, rows i < N := fun i => by
    have hle : g i ≤ Finset.univ.sup g := Finset.le_sup (f := g) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) hle)
  have hc_lt : ∀ j : Fin k, cols j < N := fun j => by
    have hle : g j ≤ Finset.univ.sup g := Finset.le_sup (f := g) (Finset.mem_univ j)
    exact Nat.lt_succ_of_le (le_trans (le_max_right _ _) hle)
  let rows' : Fin k → Fin N := fun i => ⟨rows i, hr_lt i⟩
  let cols' : Fin k → Fin N := fun j => ⟨cols j, hc_lt j⟩
  have hrows' : StrictMono rows' := fun a b hab => hrows hab
  have hcols' : StrictMono cols' := fun a b hab => hcols hab
  have hsub :
      (M.submatrix (Fin.val : Fin N → ℕ) Fin.val).submatrix rows' cols' =
        M.submatrix rows cols := by
    ext i j
    rfl
  rw [← hsub]
  exact hM N hrows' hcols'

/-- Pointwise limit of totally nonnegative matrices is totally nonnegative. -/
theorem isTotallyNonneg_of_tendsto {α : Type*} {N : ℕ} {l : Filter α} [l.NeBot]
    {M : α → Matrix (Fin N) (Fin N) ℝ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hlim : Tendsto M l (𝓝 L))
    (hTN : ∀ᶠ a in l, (M a).IsTotallyNonneg) :
    L.IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hsub : Tendsto (fun a => (M a).submatrix rows cols) l (𝓝 (L.submatrix rows cols)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim (rows i)) (cols j)
  have hdet : Tendsto (fun a => ((M a).submatrix rows cols).det) l
      (𝓝 ((L.submatrix rows cols).det)) :=
    (continuous_id.matrix_det.tendsto _).comp hsub
  exact ge_of_tendsto hdet (hTN.mono fun a ha => ha hrows hcols)

/-- Column multilinearity of the determinant over finite index families. -/
theorem det_sum_cols {p : ℕ} {α : Type*} (I : Fin p → Finset α) (G : Fin p → α → ℝ) :
    (Matrix.of fun i j : Fin p => ∑ c ∈ I j, G i c).det =
      ∑ f ∈ Fintype.piFinset I, (Matrix.of fun i j : Fin p => G i (f j)).det := by
  simp_rw [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Strictly monotone permutation of `Fin k` is the identity. -/
theorem strictMono_perm_eq_one {k : ℕ} (σ : Equiv.Perm (Fin k)) (hσ : StrictMono σ) :
    σ = 1 := by
  ext i
  have hle : ∀ x : Fin k, x ≤ σ x := hσ.id_le
  have hsum : ∑ x : Fin k, (σ x).val = ∑ x : Fin k, x.val :=
    Equiv.sum_comp σ (fun x : Fin k => x.val)
  by_contra hne
  have hlt : i.val < (σ i).val := by
    have hi : i.val ≤ (σ i).val := hle i
    have hne' : (σ i).val ≠ i.val := by simpa using hne
    omega
  have hsum_lt : ∑ x : Fin k, x.val < ∑ x : Fin k, (σ x).val :=
    Finset.sum_lt_sum (fun x _ => hle x) ⟨i, Finset.mem_univ i, hlt⟩
  omega

/-- The Cauchy–Binet determinant identity for rectangular matrices over any commutative ring. -/
theorem det_mul_cauchyBinet {k N : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin k) (Fin N) R) (B : Matrix (Fin N) (Fin k) R) :
    (A * B).det =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        if hs : s.card = k then
          (A.submatrix id (s.orderEmbOfFin hs)).det * (B.submatrix (s.orderEmbOfFin hs) id).det
        else 0 := by
  classical
  -- Step 1: Expand `(A * B).det` over all functions `f : Fin k → Fin N`.
  have hstep1 :
      (A * B).det = ∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
    rw [← Matrix.det_transpose (A * B), Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (A * B)ᵀ (σ i) i =
          ∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) * ∏ i : Fin k, B (f i) (σ i) := by
      intro σ
      simp_rw [Matrix.transpose_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose (B.submatrix f id), Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    ring
  rw [hstep1]
  -- Step 2: Restrict to injective functions `f : Fin k → Fin N`.
  let injSet : Finset (Fin k → Fin N) := Finset.univ.filter Function.Injective
  have hinj :
      (∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det) =
        ∑ f ∈ injSet, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    have hnotinj : ¬ Function.Injective f := by
      simpa [injSet] using hf
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    have hrow : (B.submatrix f id) i = (B.submatrix f id) j := by
      ext c
      simp [hij]
    rw [Matrix.det_zero_of_row_eq hne hrow, mul_zero]
  rw [hinj]
  -- Step 3: Partition `injSet` by the image `s = Finset.image f Finset.univ`.
  have hpart :
      (∑ f ∈ injSet, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det) =
        ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          ∑ f ∈ injSet.filter (fun f => Finset.univ.image f = s),
            (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := injSet)
      (t := (Finset.univ : Finset (Fin N)).powersetCard k)
      (g := fun f => Finset.univ.image f)]
    intro f hf
    have hfi : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin]
  rw [hpart]
  -- Step 4: Evaluate each fiber via the bijection `τ ↦ s.orderEmbOfFin hs ∘ τ`.
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  rw [dif_pos hcard]
  let e : Fin k ↪o Fin N := s.orderEmbOfFin hcard
  have hrange : Finset.univ.image e = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s hcard i
    · intro hx
      have hx' : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin s hcard]
        exact hx
      exact hx'
  have hfiber :
      (∑ f ∈ injSet.filter (fun f => Finset.univ.image f = s),
          (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det) =
        ∑ τ : Equiv.Perm (Fin k),
          (∏ i : Fin k, A i (e (τ i))) * (B.submatrix (fun i => e (τ i)) id).det := by
    symm
    refine Finset.sum_bij (fun τ _ => fun i => e (τ i)) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨e.injective.comp τ.injective, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← hrange]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    · intro τ₁ _ τ₂ _ h
      apply Equiv.ext
      intro i
      have hi : e (τ₁ i) = e (τ₂ i) := congrFun h i
      exact e.injective hi
    · intro f hf
      simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨hfi, himg⟩ := hf
      have hex : ∀ i : Fin k, ∃ j : Fin k, e j = f i := by
        intro i
        have hmem : f i ∈ Finset.univ.image e := by
          rw [hrange, ← himg]
          exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        simpa using hmem
      choose g hg using hex
      have hgi : Function.Injective g := by
        intro i₁ i₂ h
        apply hfi
        rw [← hg i₁, ← hg i₂, h]
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      funext i
      exact hg i
    · intro τ _
      rfl
  rw [hfiber]
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (B.submatrix (fun i => e (τ i)) id).det =
        (Equiv.Perm.sign τ : R) * (B.submatrix e id).det := by
    intro τ
    have hsub : B.submatrix (fun i => e (τ i)) id = (B.submatrix e id).submatrix τ id := by
      ext i j
      rfl
    rw [hsub, Matrix.det_permute]
  simp_rw [hperm]
  have hA_det :
      (A.submatrix id e).det =
        ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : R) * ∏ i : Fin k, A i (e (τ i)) := by
    rw [← Matrix.det_transpose (A.submatrix id e), Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hA_det, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- The product of two finite totally nonnegative matrices is totally nonnegative. -/
theorem isTotallyNonneg_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) :
    (A * B).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hsub : (A * B).submatrix rows cols = A.submatrix rows id * B.submatrix id cols := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsub, det_mul_cauchyBinet]
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs with hs
  · have he : StrictMono (s.orderEmbOfFin hs) := (s.orderEmbOfFin hs).strictMono
    have h1 : 0 ≤ ((A.submatrix rows id).submatrix id (s.orderEmbOfFin hs)).det := by
      simpa using hA hrows he
    have h2 : 0 ≤ ((B.submatrix id cols).submatrix (s.orderEmbOfFin hs) id).det := by
      simpa using hB he hcols
    exact mul_nonneg h1 h2
  · exact le_refl 0

/-- Block-diagonal extension `diag(1, M)` of an `N × N` matrix to `(N + 1) × (N + 1)`. -/
def blockDiagOne {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    Fin.cases
      (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => M i' j') j)
      i

@[simp] theorem blockDiagOne_zero_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    blockDiagOne M 0 0 = 1 := rfl

@[simp] theorem blockDiagOne_zero_succ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    blockDiagOne M 0 j.succ = 0 := rfl

@[simp] theorem blockDiagOne_succ_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    blockDiagOne M i.succ 0 = 0 := rfl

@[simp] theorem blockDiagOne_succ_succ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    blockDiagOne M i.succ j.succ = M i j := rfl

theorem isTotallyNonneg_blockDiagOne {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsTotallyNonneg) : (blockDiagOne M).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  cases k with
  | zero => simp
  | succ k =>
    by_cases hr0 : rows 0 = 0
    · by_cases hc0 : cols 0 = 0
      · -- Both start at 0: expand along row 0.
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have htop : (blockDiagOne M).submatrix rows cols 0 0 = 1 := by
          simp [hr0, hc0]
        have hzero : ∀ j : Fin k, (blockDiagOne M).submatrix rows cols 0 j.succ = 0 := by
          intro j
          have hpos : (0 : Fin (N + 1)) < cols j.succ := by
            rw [← hc0]
            exact hcols (Fin.succ_pos j)
          obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt hpos)
          simp [hr0, hj']
        simp only [Fin.val_zero, pow_zero, htop, one_mul, Fin.succAbove_zero,
          hzero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hr_pos : ∀ i : Fin k, rows i.succ ≠ 0 := fun i => by
          rw [← hr0]
          exact ne_of_gt (hrows (Fin.succ_pos i))
        have hc_pos : ∀ j : Fin k, cols j.succ ≠ 0 := fun j => by
          rw [← hc0]
          exact ne_of_gt (hcols (Fin.succ_pos j))
        let rows' : Fin k → Fin N := fun i => (rows i.succ).pred (hr_pos i)
        let cols' : Fin k → Fin N := fun j => (cols j.succ).pred (hc_pos j)
        have hrows' : StrictMono rows' := fun a b hab =>
          Fin.pred_lt_pred_iff.mpr (hrows (Fin.succ_lt_succ_iff.mpr hab))
        have hcols' : StrictMono cols' := fun a b hab =>
          Fin.pred_lt_pred_iff.mpr (hcols (Fin.succ_lt_succ_iff.mpr hab))
        have hsub :
            ((blockDiagOne M).submatrix rows cols).submatrix Fin.succ Fin.succ =
              M.submatrix rows' cols' := by
          ext i j
          simp only [Matrix.submatrix_apply]
          have hi : rows i.succ = (rows' i).succ := (Fin.succ_pred _ _).symm
          have hj : cols j.succ = (cols' j).succ := (Fin.succ_pred _ _).symm
          rw [hi, hj, blockDiagOne_succ_succ]
        rw [hsub]
        exact hM hrows' hcols'
      · -- Row 0 is all zero since `cols j > 0` for all `j`.
        have hrow0 : ∀ j : Fin (k + 1), (blockDiagOne M).submatrix rows cols 0 j = 0 := by
          intro j
          have hc_ne : cols j ≠ 0 := by
            rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hlt
            · exact hc0
            · exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (hcols hlt))
          obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero hc_ne
          simp [hr0, hj']
        rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0]
    · by_cases hc0 : cols 0 = 0
      · -- Column 0 is all zero since `rows i > 0` for all `i`.
        have hcol0 : ∀ i : Fin (k + 1), (blockDiagOne M).submatrix rows cols i 0 = 0 := by
          intro i
          have hr_ne : rows i ≠ 0 := by
            rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
            · exact hr0
            · exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (hrows hlt))
          obtain ⟨i', hi'⟩ := Fin.eq_succ_of_ne_zero hr_ne
          simp [hc0, hi']
        rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol0]
      · -- Neither starts at 0: entire minor lies inside `M`.
        have hr_ne : ∀ i : Fin (k + 1), rows i ≠ 0 := fun i => by
          rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
          · exact hr0
          · exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (hrows hlt))
        have hc_ne : ∀ j : Fin (k + 1), cols j ≠ 0 := fun j => by
          rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hlt
          · exact hc0
          · exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (hcols hlt))
        let rows' : Fin (k + 1) → Fin N := fun i => (rows i).pred (hr_ne i)
        let cols' : Fin (k + 1) → Fin N := fun j => (cols j).pred (hc_ne j)
        have hrows' : StrictMono rows' := fun a b hab =>
          Fin.pred_lt_pred_iff.mpr (hrows hab)
        have hcols' : StrictMono cols' := fun a b hab =>
          Fin.pred_lt_pred_iff.mpr (hcols hab)
        have hsub : (blockDiagOne M).submatrix rows cols = M.submatrix rows' cols' := by
          ext i j
          simp only [Matrix.submatrix_apply]
          have hi : rows i = (rows' i).succ := (Fin.succ_pred _ _).symm
          have hj : cols j = (cols' j).succ := (Fin.succ_pred _ _).symm
          rw [hi, hj, blockDiagOne_succ_succ]
        rw [hsub]
        exact hM hrows' hcols'

/-- Elementary matrix `I + c E_{1, 0}` of size `(N + 2) × (N + 2)`. -/
def elemSubdiag0 (N : ℕ) (c : ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  fun i j => if i = j then 1 else if i.val = 1 ∧ j.val = 0 then c else 0

theorem elemSubdiag0_isTotallyNonneg (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (elemSubdiag0 N c).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  let A : Matrix (Fin k) (Fin k) ℝ := (elemSubdiag0 N c).submatrix rows cols
  change 0 ≤ A.det
  rw [Matrix.det_apply']
  -- Every permutation with a nonzero term in `A.det` must be strictly monotone, hence `1`.
  have hsingle :
      (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, A (σ i) i) =
        ∏ i : Fin k, A i i := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp
    · intro σ _ hσne
      by_cases hprod : ∏ i : Fin k, A (σ i) i = 0
      · rw [hprod, mul_zero]
      · exfalso
        have hentry : ∀ i : Fin k, A (σ i) i ≠ 0 := fun i =>
          Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
        have hcase : ∀ i : Fin k,
            rows (σ i) = cols i ∨ ((rows (σ i)).val = 1 ∧ (cols i).val = 0) := by
          intro i
          have h := hentry i
          simp only [A, Matrix.submatrix_apply, elemSubdiag0] at h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd rfl h
        have hmono : StrictMono σ := by
          intro a b hab
          have hcol_lt : (cols a).val < (cols b).val := hcols hab
          have hrow_lt : (rows (σ a)).val < (rows (σ b)).val := by
            rcases hcase a with ha | ⟨ha1, ha0⟩ <;> rcases hcase b with hb | ⟨hb1, hb0⟩
            · rw [ha, hb]; exact hcol_lt
            · omega
            · rw [ha1, hb]
              have hne1 : (cols b).val ≠ 1 := by
                intro h1
                have hrb : rows (σ b) = rows (σ a) := by
                  ext; omega
                have : σ b = σ a := hrows.injective hrb
                have : b = a := σ.injective this
                omega
              omega
            · omega
          exact hrows.lt_iff_lt.mp hrow_lt
        exact hσne (strictMono_perm_eq_one σ hmono)
    · intro h
      exact absurd (Finset.mem_univ 1) h
  rw [hsingle]
  refine Finset.prod_nonneg fun i _ => ?_
  simp only [A, Matrix.submatrix_apply, elemSubdiag0]
  split_ifs <;> linarith

/-- Lower-triangular all-ones matrix of size `N × N`. -/
def lowerOnes (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j ≤ i then 1 else 0

theorem lowerOnes_isTotallyNonneg (N : ℕ) : (lowerOnes N).IsTotallyNonneg := by
  induction N with
  | zero =>
    intro k rows cols _ _
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (rows 0)
  | succ N ih =>
    cases N with
    | zero =>
      have h1 : lowerOnes 1 = 1 := by
        ext i j
        fin_cases i; fin_cases j
        simp [lowerOnes]
      rw [h1]
      exact Matrix.IsTotallyNonneg.one
    | succ N =>
      have hfac : lowerOnes (N + 2) = blockDiagOne (lowerOnes (N + 1)) * elemSubdiag0 N 1 := by
        ext i j
        rw [Matrix.mul_apply]
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · rw [Finset.sum_eq_single (0 : Fin (N + 2))]
            · simp [lowerOnes, elemSubdiag0]
            · intro k _ hk
              obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk
              simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single (0 : Fin (N + 2))]
            · have hne : (0 : Fin (N + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
              simp [lowerOnes, elemSubdiag0, hne]
            · intro k _ hk
              obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk
              simp
            · intro h; exact absurd (Finset.mem_univ _) h
        · refine Fin.cases ?_ (fun j' => ?_) j
          · rw [Finset.sum_eq_single (1 : Fin (N + 2))]
            · have hle : (0 : Fin (N + 1)) ≤ i' := Fin.zero_le i'
              have h1 : (1 : Fin (N + 2)) = (0 : Fin (N + 1)).succ := rfl
              rw [h1, blockDiagOne_succ_succ]
              simp [lowerOnes, elemSubdiag0, hle]
            · intro k _ hk
              have hzero : elemSubdiag0 N 1 k 0 = 0 ∨ blockDiagOne (lowerOnes (N + 1)) i'.succ k = 0 := by
                by_cases hk0 : k = 0
                · subst hk0; exact Or.inr (blockDiagOne_succ_zero _ _)
                · left
                  simp only [elemSubdiag0, hk0, ite_false, Fin.val_zero, and_true]
                  have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
                  simp [hk1]
              rcases hzero with h | h <;> simp [h]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single j'.succ]
            · have hE : elemSubdiag0 N 1 j'.succ j'.succ = 1 := by simp [elemSubdiag0]
              rw [blockDiagOne_succ_succ, hE, mul_one]
              simp [lowerOnes, Fin.succ_le_succ_iff]
            · intro k _ hk
              have hE : elemSubdiag0 N 1 k j'.succ = 0 := by
                simp [elemSubdiag0, hk]
              rw [hE, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfac]
      exact isTotallyNonneg_mul (isTotallyNonneg_blockDiagOne ih)
        (elemSubdiag0_isTotallyNonneg N zero_le_one)

/-- Lower-bidiagonal matrix of size `(N + 1) × (N + 1)` with ones on the diagonal and
`d r` at `(r.succ, r.castSucc)`. -/
def lowerBidiag (N : ℕ) (d : Fin N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if i = j then 1
    else if h : i.val = j.val + 1 then d ⟨j.val, by omega⟩
    else 0

theorem lowerBidiag_isTotallyNonneg (N : ℕ) {d : Fin N → ℝ} (hd : ∀ r, 0 ≤ d r) :
    (lowerBidiag N d).IsTotallyNonneg := by
  induction N with
  | zero =>
    have h1 : lowerBidiag 0 d = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [lowerBidiag]
    rw [h1]
    exact Matrix.IsTotallyNonneg.one
  | succ N ih =>
    have hfac :
        lowerBidiag (N + 1) d =
          elemSubdiag0 N (d 0) * blockDiagOne (lowerBidiag N (fun r => d r.succ)) := by
      ext i j
      rw [Matrix.mul_apply]
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [Finset.sum_eq_single (0 : Fin (N + 2))]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [lowerBidiag, elemSubdiag0]
          · have hne : (0 : Fin (N + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
            simp [lowerBidiag, elemSubdiag0, hne]
        · intro k _ hk
          have hE : elemSubdiag0 N (d 0) 0 k = 0 := by
            simp [elemSubdiag0, Ne.symm hk]
          rw [hE, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Fin.cases ?_ (fun i'' => ?_) i'
        · -- Row 1 = `(0 : Fin (N + 1)).succ`
          rw [Fin.sum_univ_succ]
          have hE10 : elemSubdiag0 N (d 0) (0 : Fin (N + 1)).succ 0 = d 0 := by
            simp [elemSubdiag0]
          have hrest :
              (∑ k : Fin (N + 1),
                elemSubdiag0 N (d 0) (0 : Fin (N + 1)).succ k.succ *
                  blockDiagOne (lowerBidiag N (fun r => d r.succ)) k.succ j) =
                blockDiagOne (lowerBidiag N (fun r => d r.succ)) (0 : Fin (N + 1)).succ j := by
            rw [Finset.sum_eq_single (0 : Fin (N + 1))]
            · have hE11 : elemSubdiag0 N (d 0) (0 : Fin (N + 1)).succ (0 : Fin (N + 1)).succ = 1 := by
                simp [elemSubdiag0]
              rw [hE11, one_mul]
            · intro k _ hk
              have hne : (1 : Fin (N + 2)) ≠ k.succ := by
                rw [← Fin.succ_zero_eq_one]
                exact fun h => hk (Fin.succ_injective _ h).symm
              have hE : elemSubdiag0 N (d 0) (0 : Fin (N + 1)).succ k.succ = 0 := by
                simp [elemSubdiag0, hne]
              rw [hE, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hE10, hrest]
          refine Fin.cases ?_ (fun j' => ?_) j
          · rw [blockDiagOne_zero_zero, blockDiagOne_succ_zero]
            simp [lowerBidiag]
          · refine Fin.cases ?_ (fun j'' => ?_) j'
            · rw [blockDiagOne_zero_succ, blockDiagOne_succ_succ]
              simp [lowerBidiag]
            · rw [blockDiagOne_zero_succ, blockDiagOne_succ_succ]
              have hne1 : (1 : Fin (N + 2)) ≠ j''.succ.succ := by
                intro h
                have hv := congrArg Fin.val h
                simp only [Fin.val_one, Fin.val_succ] at hv
                omega
              have hne2 : (0 : Fin (N + 1)) ≠ j''.succ := (Fin.succ_ne_zero j'').symm
              simp [lowerBidiag, hne1, hne2]
        · -- Row `i'' + 2`
          rw [Finset.sum_eq_single i''.succ.succ]
          · have hE : elemSubdiag0 N (d 0) i''.succ.succ i''.succ.succ = 1 := by
              simp [elemSubdiag0]
            rw [hE, one_mul]
            refine Fin.cases ?_ (fun j' => ?_) j
            · rw [blockDiagOne_succ_zero]
              simp [lowerBidiag]
            · rw [blockDiagOne_succ_succ]
              simp only [lowerBidiag, Fin.succ_inj, Fin.val_succ, add_left_inj]
              by_cases hij : i''.succ = j'
              · simp [hij]
              · simp only [hij, ite_false]
                split_ifs with h1
                · rfl
                · rfl
          · intro k _ hk
            have hE : elemSubdiag0 N (d 0) i''.succ.succ k = 0 := by
              have hne : i''.succ.succ ≠ k := hk.symm
              simp [elemSubdiag0, hne]
            rw [hE, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfac]
    exact isTotallyNonneg_mul (elemSubdiag0_isTotallyNonneg N (hd 0))
      (isTotallyNonneg_blockDiagOne (ih (fun r => hd r.succ)))

end Conjectures.WangYangFussNarayana
end

-- ===== from lean/Conjectures/WangYangFussNarayanaDet.lean =====
section
/-!
# Krattenthaler's Product Determinant (Lemma 3)

Proves the polynomial and rational-product determinant identities (Formula (1) in `proof.md`)
via two triangular factorizations and `Matrix.det_vandermonde`:
- Polynomial form (over any commutative ring, no nonvanishing or distinctness assumptions):
  for `Q_j(x) = (∏_{h < j} (x - t_h)) * (∏_{j ≤ h < d} (a_h * x + b_h))`,
  `det [Q_j(x_i)]_{i, j : Fin (d + 1)} = (∏_{i < j} (x_j - x_i)) * (∏_{0 ≤ i ≤ j < d} (a_j * t_i + b_j))`.
- Rational form starting at any column `start` and positivity corollary.
-/

namespace Conjectures.WangYangFussNarayana

open Matrix Finset Polynomial
open scoped BigOperators

/-- Newton basis polynomial `∏_{h < k} (x - t_h)`. -/
def newtonBasis {R : Type*} [CommRing R] (t : ℕ → R) (k : ℕ) (x : R) : R :=
  ∏ h ∈ Finset.range k, (x - t h)

theorem newtonBasis_zero {R : Type*} [CommRing R] (t : ℕ → R) (x : R) :
    newtonBasis t 0 x = 1 := by
  simp [newtonBasis]

theorem newtonBasis_succ {R : Type*} [CommRing R] (t : ℕ → R) (k : ℕ) (x : R) :
    newtonBasis t (k + 1) x = newtonBasis t k x * (x - t k) := by
  simp [newtonBasis, Finset.prod_range_succ]

/-- Coefficients expanding `newtonBasis t j x * ∏_{s < r} (a (j + s) * x + b (j + s))`
in the Newton basis `{newtonBasis t k x}`. -/
def affineExpand {R : Type*} [CommRing R] (t a b : ℕ → R) (j : ℕ) : ℕ → ℕ → R
  | 0, k => if k = j then 1 else 0
  | r + 1, k =>
      (a (j + r) * t k + b (j + r)) * affineExpand t a b j r k +
        if k = 0 then 0 else a (j + r) * affineExpand t a b j r (k - 1)

theorem affineExpand_eq_zero_of_lt {R : Type*} [CommRing R] (t a b : ℕ → R) (j r k : ℕ)
    (hk : k < j) : affineExpand t a b j r k = 0 := by
  induction r generalizing k with
  | zero =>
    simp [affineExpand, ne_of_lt hk]
  | succ r ih =>
    simp only [affineExpand, ih k hk, mul_zero, zero_add]
    split_ifs with hk0
    · rfl
    · rw [ih (k - 1) (by omega), mul_zero]

theorem affineExpand_eq_zero_of_gt {R : Type*} [CommRing R] (t a b : ℕ → R) (j r k : ℕ)
    (hk : j + r < k) : affineExpand t a b j r k = 0 := by
  induction r generalizing k with
  | zero =>
    simp only [Nat.add_zero] at hk
    simp [affineExpand, ne_of_gt hk]
  | succ r ih =>
    simp only [affineExpand, ih k (by omega), mul_zero, zero_add]
    split_ifs with hk0
    · rfl
    · rw [ih (k - 1) (by omega), mul_zero]

theorem affineExpand_diag {R : Type*} [CommRing R] (t a b : ℕ → R) (j r : ℕ) :
    affineExpand t a b j r j = ∏ s ∈ Finset.range r, (a (j + s) * t j + b (j + s)) := by
  induction r with
  | zero => simp [affineExpand]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp only [affineExpand]
    have hprev : (if j = 0 then (0 : R) else a (j + r) * affineExpand t a b j r (j - 1)) = 0 := by
      split_ifs with hj0
      · rfl
      · rw [affineExpand_eq_zero_of_lt t a b j r (j - 1) (by omega), mul_zero]
    rw [hprev, add_zero, mul_comm]

theorem sum_affineExpand_mul_newtonBasis {R : Type*} [CommRing R]
    (t a b : ℕ → R) (j r : ℕ) (x : R) :
    (∑ k ∈ Finset.range (j + r + 1), affineExpand t a b j r k * newtonBasis t k x) =
      newtonBasis t j x * ∏ s ∈ Finset.range r, (a (j + s) * x + b (j + s)) := by
  induction r with
  | zero =>
    rw [Finset.prod_range_zero, mul_one, Nat.add_zero]
    rw [Finset.sum_eq_single j]
    · simp [affineExpand]
    · intro k _ hkj
      simp [affineExpand, hkj]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) h
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Finset.sum_mul]
    have hsplit : ∀ k,
        affineExpand t a b j r k * newtonBasis t k x * (a (j + r) * x + b (j + r)) =
          (a (j + r) * t k + b (j + r)) * affineExpand t a b j r k * newtonBasis t k x +
            a (j + r) * affineExpand t a b j r k * newtonBasis t (k + 1) x := by
      intro k
      rw [newtonBasis_succ]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hfirst :
        (∑ k ∈ Finset.range (j + r + 1),
          (a (j + r) * t k + b (j + r)) * affineExpand t a b j r k * newtonBasis t k x) =
        ∑ k ∈ Finset.range (j + (r + 1) + 1),
          (a (j + r) * t k + b (j + r)) * affineExpand t a b j r k * newtonBasis t k x := by
      symm
      rw [show j + (r + 1) + 1 = (j + r + 1) + 1 by omega, Finset.sum_range_succ,
        affineExpand_eq_zero_of_gt t a b j r (j + r + 1) (by omega)]
      simp
    have hsecond :
        (∑ k ∈ Finset.range (j + r + 1),
          a (j + r) * affineExpand t a b j r k * newtonBasis t (k + 1) x) =
        ∑ k ∈ Finset.range (j + (r + 1) + 1),
          (if k = 0 then (0 : R) else a (j + r) * affineExpand t a b j r (k - 1)) *
            newtonBasis t k x := by
      symm
      rw [show j + (r + 1) + 1 = (j + r + 1) + 1 by omega, Finset.sum_range_succ']
      simp
    rw [hfirst, hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [affineExpand, add_mul]

/-- The determinant of the Newton-basis evaluation matrix equals the Vandermonde determinant. -/
theorem det_newtonBasis {R : Type*} [CommRing R] (n : ℕ) (t : ℕ → R) (x : Fin n → R) :
    (Matrix.of fun i j : Fin n => newtonBasis t j.val (x i)).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  nontriviality R
  let p : Fin n → R[X] := fun j => ∏ h ∈ Finset.range j.val, (Polynomial.X - Polynomial.C (t h))
  have hmonic : ∀ j : Fin n, (p j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg : ∀ j : Fin n, (p j).natDegree = j.val := by
    intro j
    dsimp [p]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have heval : (Matrix.of fun i j : Fin n => newtonBasis t j.val (x i)) =
      Matrix.of (fun i j : Fin n => (p j).eval (x i)) := by
    ext i j
    simp [p, newtonBasis, Polynomial.eval_prod]
  rw [heval, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x p hdeg hmonic,
    Matrix.det_vandermonde]

/-- Polynomial product determinant (Krattenthaler, Lemma 3):
for `Q_j(x) = (∏_{h < j} (x - t_h)) * (∏_{j ≤ h < d} (a_h * x + b_h))`,
`det [Q_j(x_i)]_{0 ≤ i, j ≤ d} = (∏_{i < j} (x_j - x_i)) * (∏_{0 ≤ i ≤ j < d} (a_j * t_i + b_j))`. -/
theorem det_polyProduct {R : Type*} [CommRing R] (d : ℕ) (t a b : ℕ → R)
    (x : Fin (d + 1) → R) :
    (Matrix.of fun i j : Fin (d + 1) =>
        newtonBasis t j.val (x i) *
          ∏ h ∈ Finset.Ico j.val d, (a h * x i + b h)).det =
      (∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (x j - x i)) *
        ∏ j : Fin d, ∏ h ∈ Finset.Ico j.val d, (a h * t j.val + b h) := by
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun i k => newtonBasis t k.val (x i)
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun k j => affineExpand t a b j.val (d - j.val) k.val
  have hNU :
      (Matrix.of fun i j : Fin (d + 1) =>
          newtonBasis t j.val (x i) *
            ∏ h ∈ Finset.Ico j.val d, (a h * x i + b h)) = N * U := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have hsum :
        (∑ k : Fin (d + 1), N i k * U k j) =
          ∑ k ∈ Finset.range (j.val + (d - j.val) + 1),
            affineExpand t a b j.val (d - j.val) k * newtonBasis t k (x i) := by
      rw [show j.val + (d - j.val) + 1 = d + 1 by omega, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [N, U, mul_comm]
    rw [hsum, sum_affineExpand_mul_newtonBasis]
    congr 1
    rw [Finset.prod_Ico_eq_prod_range]
  have hlower : U.IsLowerTriangular := by
    intro k j hkj
    exact affineExpand_eq_zero_of_lt t a b j.val (d - j.val) k.val hkj
  rw [hNU, Matrix.det_mul, det_newtonBasis, Matrix.det_of_isLowerTriangular U hlower]
  congr 1
  rw [Fin.prod_univ_castSucc]
  have hlast : U (Fin.last d) (Fin.last d) = 1 := by
    simp [U, affineExpand]
  rw [hlast, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [U, Matrix.of_apply, Fin.val_castSucc, affineExpand_diag]
  rw [Finset.prod_Ico_eq_prod_range]

/-- Rational product sequence `F_j(x) = ∏_{h < j} (x - t_h) / (a_h * x + b_h)`. -/
noncomputable def ratProd (t a b : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∏ h ∈ Finset.range j, (x - t h) / (a h * x + b h)

@[simp] theorem ratProd_zero (t a b : ℕ → ℝ) (x : ℝ) : ratProd t a b 0 x = 1 := by
  simp [ratProd]

theorem ratProd_succ (t a b : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    ratProd t a b (j + 1) x = ratProd t a b j x * ((x - t j) / (a j * x + b j)) := by
  unfold ratProd
  exact Finset.prod_range_succ _ j

theorem ratProd_add (t a b : ℕ → ℝ) (start j : ℕ) (x : ℝ) :
    ratProd t a b (start + j) x =
      ratProd t a b start x * ratProd (fun h => t (start + h))
        (fun h => a (start + h)) (fun h => b (start + h)) j x := by
  induction j with
  | zero => simp [ratProd]
  | succ j ih =>
    rw [← Nat.add_assoc, ratProd_succ, ih, ratProd_succ, mul_assoc]

/-- Strict positivity of every consecutive-column minor of `ratProd` (Formula (1) in `proof.md`). -/
theorem det_ratProd_pos (t a b : ℕ → ℝ) (start p : ℕ) (x : Fin p → ℝ)
    (hx : StrictMono x)
    (hden : ∀ (i : Fin p) (h : ℕ), h < start + (p - 1) → 0 < a h * x i + b h)
    (hstart : ∀ i : Fin p, 0 < ratProd t a b start (x i))
    (hcross : ∀ r s : ℕ, start ≤ r → r ≤ s → s < start + (p - 1) → 0 < a s * t r + b s) :
    0 < (Matrix.of fun i j : Fin p => ratProd t a b (start + j.val) (x i)).det := by
  cases p with
  | zero => simp
  | succ d =>
    let t' : ℕ → ℝ := fun h => t (start + h)
    let a' : ℕ → ℝ := fun h => a (start + h)
    let b' : ℕ → ℝ := fun h => b (start + h)
    let w : Fin (d + 1) → ℝ := fun i =>
      ratProd t a b start (x i) / ∏ h ∈ Finset.range d, (a' h * x i + b' h)
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i j =>
        newtonBasis t' j.val (x i) * ∏ h ∈ Finset.Ico j.val d, (a' h * x i + b' h)
    have hden' : ∀ (i : Fin (d + 1)) (h : ℕ), h < d → 0 < a' h * x i + b' h := by
      intro i h hh
      exact hden i (start + h) (by omega)
    have hw_pos : ∀ i : Fin (d + 1), 0 < w i := by
      intro i
      exact div_pos (hstart i) (Finset.prod_pos fun h hh => hden' i h (Finset.mem_range.mp hh))
    have hmat :
        (Matrix.of fun i j : Fin (d + 1) => ratProd t a b (start + j.val) (x i)) =
          Matrix.diagonal w * Q := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, ratProd_add]
      dsimp only [w, Q, Matrix.of_apply, ratProd, newtonBasis]
      have hsplit_den :
          (∏ h ∈ Finset.range d, (a' h * x i + b' h)) =
            (∏ h ∈ Finset.range j.val, (a' h * x i + b' h)) *
              (∏ h ∈ Finset.Ico j.val d, (a' h * x i + b' h)) := by
        rw [← Nat.Ico_zero_eq_range d, ← Nat.Ico_zero_eq_range j.val]
        exact (Finset.prod_Ico_consecutive (f := fun h => a' h * x i + b' h)
          (Nat.zero_le j.val) (Nat.le_of_lt_succ j.isLt)).symm
      have hd1 : (∏ h ∈ Finset.range j.val, (a' h * x i + b' h)) ≠ 0 :=
        (Finset.prod_pos fun h hh => hden' i h (by
          have := Finset.mem_range.mp hh
          omega)).ne'
      have hd2 : (∏ h ∈ Finset.Ico j.val d, (a' h * x i + b' h)) ≠ 0 :=
        (Finset.prod_pos fun h hh => hden' i h (Finset.mem_Ico.mp hh).2).ne'
      have hprod_div :
          (∏ h ∈ Finset.range j.val, (x i - t' h) / (a' h * x i + b' h)) =
            (∏ h ∈ Finset.range j.val, (x i - t' h)) /
              (∏ h ∈ Finset.range j.val, (a' h * x i + b' h)) :=
        Finset.prod_div_distrib _ _
      change (∏ h ∈ Finset.range start, (x i - t h) / (a h * x i + b h)) *
          (∏ h ∈ Finset.range j.val, (x i - t' h) / (a' h * x i + b' h)) =
        ((∏ h ∈ Finset.range start, (x i - t h) / (a h * x i + b h)) /
          (∏ h ∈ Finset.range d, (a' h * x i + b' h))) *
          ((∏ h ∈ Finset.range j.val, (x i - t' h)) *
            (∏ h ∈ Finset.Ico j.val d, (a' h * x i + b' h)))
      rw [hprod_div, hsplit_den, div_mul_eq_mul_div, ← mul_assoc, mul_div_mul_right _ _ hd2,
        mul_div_assoc']
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, det_polyProduct]
    have h1 : 0 < ∏ i : Fin (d + 1), w i := Finset.prod_pos fun i _ => hw_pos i
    have h2 : 0 < ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) := by
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))
    have h3 : 0 < ∏ j : Fin d, ∏ h ∈ Finset.Ico j.val d, (a' h * t' j.val + b' h) := by
      refine Finset.prod_pos fun j _ => Finset.prod_pos fun h hh => ?_
      have hh' := Finset.mem_Ico.mp hh
      exact hcross (start + j.val) (start + h) (by omega) (by omega) (by omega)
    exact mul_pos h1 (mul_pos h2 h3)

end Conjectures.WangYangFussNarayana
end

-- ===== from lean/Conjectures/WangYangFussNarayanaCriteria.lean =====
section
/-!
# Positivity Criteria and Galvin–Pacurar Change-of-Basis Theorem

Proves the three general structural results used in `results/wang-yang-fuss-narayana/proof.md`:
1. **Column criterion for STP**: if every minor on arbitrary increasing rows and consecutive
   columns is strictly positive, then every finite minor is strictly positive.
2. **Triangular minor test for TN**: if a finite lower-triangular matrix has strictly positive
   minors on initial columns `0, ..., k - 1` and any `k` consecutive rows, then it is TN.
3. **Galvin–Pacurar Theorem 1.2**: for nondecreasing target knots `b` and source knots `a`
   satisfying the cap condition `CapValid`, the Newton-basis change-of-basis matrix `C(a, b)`
   is totally nonnegative.
-/

namespace Conjectures.WangYangFussNarayana

open Matrix Finset
open scoped BigOperators

/-! ### Bordered-ones determinant identities -/

/-- Determinant of a matrix whose top row is all ones equals the determinant of its
adjacent column differences below row 0. -/
theorem det_border_row_zero_ones {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hA : ∀ j : Fin (k + 1), A 0 j = 1) :
    A.det = (Matrix.of fun i j : Fin k => A i.succ j.succ - A i.succ j.castSucc).det := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i => Fin.cons (A i 0) (fun j => A i j.succ - A i j.castSucc)
  have hdet : A.det = B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1 : ℝ))
    · intro i; simp [B]
    · intro i j; simp only [B, Fin.cons_succ]; ring
  have h00 : B 0 0 = 1 := by simp [B, hA]
  have h0s : ∀ j : Fin k, B 0 j.succ = 0 := fun j => by simp [B, hA]
  rw [hdet, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, h00, one_mul, Fin.succAbove_zero,
    h0s, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- Determinant of a matrix whose first column is all ones equals the determinant of its
adjacent row differences to the right of column 0. -/
theorem det_border_col_zero_ones {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hA : ∀ i : Fin (k + 1), A i 0 = 1) :
    A.det = (Matrix.of fun i j : Fin k => A i.succ j.succ - A i.castSucc j.succ).det := by
  rw [← Matrix.det_transpose A, det_border_row_zero_ones Aᵀ (fun j => hA j),
    ← Matrix.det_transpose]
  congr 1

/-- Telescoping sum of adjacent differences over `Finset.Ico a b`. -/
theorem sum_Ico_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ c ∈ Finset.Ico a b, (f (c + 1) - f c) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

/-! ### Column criterion for strict total positivity -/

/-- Positivity of all consecutive-column minors up to order `p`. -/
def ConsecutiveColSTPUpto (p : ℕ) (M : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ p → ∀ (rows : Fin k → ℕ) (b : ℕ), StrictMono rows →
    0 < (Matrix.of fun i j : Fin k => M (rows i) (b + j.val)).det

theorem det_submatrix_pos_of_consecutiveColSTPUpto :
    ∀ (p : ℕ) (M : Matrix ℕ ℕ ℝ), ConsecutiveColSTPUpto p M →
      ∀ (rows cols : Fin p → ℕ), StrictMono rows → StrictMono cols →
        0 < (M.submatrix rows cols).det
  | 0, _, _, _, _, _, _ => by simp
  | p + 1, M, hM, rows, cols, hrows, hcols => by
    let r0 : ℕ := rows 0
    have htop_pos : ∀ c : ℕ, 0 < M r0 c := by
      intro c
      have h1 := hM 1 (by omega) (fun _ => r0) c (fun a b hab => by
        fin_cases a; fin_cases b; simp at hab)
      simpa [Matrix.det_fin_one] using h1
    let M₁ : Matrix ℕ ℕ ℝ := fun r c => M r c / M r0 c
    have hM₁_top : ∀ c : ℕ, M₁ r0 c = 1 := fun c => div_self (htop_pos c).ne'
    let D' : Matrix ℕ ℕ ℝ := fun i c => M₁ (r0 + 1 + i) (c + 1) - M₁ (r0 + 1 + i) c
    have hD' : ConsecutiveColSTPUpto p D' := by
      intro k hk u b hu
      let u_ext : Fin (k + 1) → ℕ := Fin.cons r0 (fun i => r0 + 1 + u i)
      have hu_ext : StrictMono u_ext := by
        apply Fin.strictMono_cons.mpr
        refine ⟨fun i => by omega, fun a b hab => ?_⟩
        have := hu hab
        dsimp only
        omega
      let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        Matrix.of fun i j => M₁ (u_ext i) (b + j.val)
      have hA_scale :
          A = (Matrix.of fun i j : Fin (k + 1) => M (u_ext i) (b + j.val)) *
            Matrix.diagonal (fun j : Fin (k + 1) => (M r0 (b + j.val))⁻¹) := by
        ext i j
        simp [A, M₁, Matrix.mul_diagonal, div_eq_mul_inv]
      have hA_pos : 0 < A.det := by
        rw [hA_scale, Matrix.det_mul, Matrix.det_diagonal]
        refine mul_pos (hM (k + 1) (by omega) u_ext b hu_ext) ?_
        exact Finset.prod_pos fun j _ => inv_pos.mpr (htop_pos (b + j.val))
      have hA_top : ∀ j : Fin (k + 1), A 0 j = 1 := fun j => by
        simp [A, u_ext, hM₁_top]
      rw [det_border_row_zero_ones A hA_top] at hA_pos
      have hA_eq :
          (Matrix.of fun i j : Fin k => D' (u i) (b + j.val)) =
            (Matrix.of fun i j : Fin k => A i.succ j.succ - A i.succ j.castSucc) := by
        ext i j
        simp only [Matrix.of_apply, D', A, u_ext, Fin.cons_succ, Fin.val_succ, Fin.val_castSucc]
        rw [Nat.add_assoc b j.val 1]
      rw [hA_eq]
      exact hA_pos
    -- Normalize columns of `M.submatrix rows cols` by `M r0 (cols j) > 0`.
    have hscale :
        M.submatrix rows cols =
          (M₁.submatrix rows cols) * Matrix.diagonal (fun j => M r0 (cols j)) := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, M₁]
      exact (div_mul_cancel₀ _ (htop_pos (cols j)).ne').symm
    rw [hscale, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_pos ?_ (Finset.prod_pos fun j _ => htop_pos (cols j))
    rw [det_border_row_zero_ones (M₁.submatrix rows cols) (fun j => by
      simpa [r0] using hM₁_top (cols j))]
    -- Rewrite each column difference as a telescoping sum of `D'` columns.
    let rows' : Fin p → ℕ := fun i => rows i.succ - (r0 + 1)
    have hrows'_eq : ∀ i : Fin p, r0 + 1 + rows' i = rows i.succ := fun i => by
      have hlt : r0 < rows i.succ := hrows (Fin.succ_pos i)
      dsimp only [rows']
      omega
    have hrows' : StrictMono rows' := by
      intro a b hab
      have h1 := hrows'_eq a
      have h2 := hrows'_eq b
      have hlt : rows a.succ < rows b.succ := hrows (Fin.succ_lt_succ_iff.mpr hab)
      omega
    let I : Fin p → Finset ℕ := fun j => Finset.Ico (cols j.castSucc) (cols j.succ)
    have hmat_sum :
        (Matrix.of fun i j : Fin p =>
          (M₁.submatrix rows cols) i.succ j.succ -
            (M₁.submatrix rows cols) i.succ j.castSucc) =
          Matrix.of (fun i j : Fin p => ∑ c ∈ I j, D' (rows' i) c) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, D', hrows'_eq, I]
      have hle : cols j.castSucc ≤ cols j.succ := (hcols Fin.castSucc_lt_succ).le
      exact (sum_Ico_diff (fun c => M₁ (rows i.succ) c) hle).symm
    rw [hmat_sum, det_sum_cols]
    have hnonempty : (Fintype.piFinset I).Nonempty := by
      refine ⟨fun j => cols j.castSucc, Fintype.mem_piFinset.mpr fun j => ?_⟩
      exact Finset.mem_Ico.mpr ⟨le_refl _, hcols Fin.castSucc_lt_succ⟩
    refine Finset.sum_pos (fun f hf => ?_) hnonempty
    have hf_mem := Fintype.mem_piFinset.mp hf
    have hf_mono : StrictMono f := by
      intro a b hab
      have ha : f a < cols a.succ := (Finset.mem_Ico.mp (hf_mem a)).2
      have hb : cols b.castSucc ≤ f b := (Finset.mem_Ico.mp (hf_mem b)).1
      have hle : a.succ ≤ b.castSucc := by
        rw [Fin.le_iff_val_le_val]
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact hab
      have hcol_le : cols a.succ ≤ cols b.castSucc := hcols.monotone hle
      omega
    exact det_submatrix_pos_of_consecutiveColSTPUpto p D' hD' rows' f hrows' hf_mono

/-- **Column criterion**: if every consecutive-column minor of `M : Matrix ℕ ℕ ℝ` is strictly
positive, then `M` is strictly totally positive. -/
theorem isStrictlyTotallyPos_of_consecutive_cols {M : Matrix ℕ ℕ ℝ}
    (hM : ∀ (p : ℕ) (rows : Fin p → ℕ) (b : ℕ), StrictMono rows →
      0 < (Matrix.of fun i j : Fin p => M (rows i) (b + j.val)).det) :
    IsStrictlyTotallyPos M := by
  intro p rows cols hrows hcols
  exact det_submatrix_pos_of_consecutiveColSTPUpto p M (fun k _ => hM k) rows cols hrows hcols

/-! ### Triangular minor test for total nonnegativity -/

/-- **Triangular minor test**: a finite lower-triangular matrix whose initial-column,
consecutive-row minors are strictly positive is totally nonnegative. -/
theorem isTotallyNonneg_of_lowerTriangular_flag_pos :
    ∀ (N : ℕ) (L : Matrix (Fin N) (Fin N) ℝ),
      L.IsLowerTriangular →
      (∀ (k start : ℕ) (h : start + k ≤ N),
        0 < (Matrix.of fun i j : Fin k =>
          L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩).det) →
      L.IsTotallyNonneg
  | 0, _, _, _ => by
    intro k rows cols _ _
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (rows 0)
  | N + 1, L, htri, hflag => by
    have hcol0_pos : ∀ i : Fin (N + 1), 0 < L i 0 := by
      intro i
      have h1 := hflag 1 i.val (by omega)
      simpa [Matrix.det_fin_one] using h1
    let L₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j => L i j / L i 0
    have hL₁_col0 : ∀ i : Fin (N + 1), L₁ i 0 = 1 := fun i => div_self (hcol0_pos i).ne'
    have hL₁_tri : L₁.IsLowerTriangular := by
      intro i j hij
      simp [L₁, htri hij]
    let M : Matrix (Fin N) (Fin N) ℝ :=
      fun i j => L₁ i.succ j.succ - L₁ i.castSucc j.succ
    have hM_tri : M.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      have h1 : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij'
      have h2 : i.castSucc < j.succ := lt_trans Fin.castSucc_lt_succ h1
      have hz1 : L₁ i.succ j.succ = 0 := hL₁_tri h1
      have hz2 : L₁ i.castSucc j.succ = 0 := hL₁_tri h2
      dsimp only [M]
      rw [hz1, hz2, sub_self]
    have hM_flag : ∀ (k start : ℕ) (h : start + k ≤ N),
        0 < (Matrix.of fun i j : Fin k =>
          M ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
      intro k start h
      let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        Matrix.of fun i j => L₁ ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩
      have hA_scale :
          A = Matrix.diagonal (fun i : Fin (k + 1) => (L ⟨start + i.val, by omega⟩ 0)⁻¹) *
            Matrix.of (fun i j : Fin (k + 1) =>
              L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩) := by
        ext i j
        simp [A, L₁, Matrix.diagonal_mul, div_eq_mul_inv, mul_comm]
      have hA_pos : 0 < A.det := by
        rw [hA_scale, Matrix.det_mul, Matrix.det_diagonal]
        refine mul_pos ?_ (hflag (k + 1) start (by omega))
        exact Finset.prod_pos fun i _ => inv_pos.mpr (hcol0_pos ⟨start + i.val, by omega⟩)
      have hA_col0 : ∀ i : Fin (k + 1), A i 0 = 1 := fun i => by
        simp [A, hL₁_col0]
      rw [det_border_col_zero_ones A hA_col0] at hA_pos
      have hM_eq :
          (Matrix.of fun i j : Fin k => M ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩) =
            (Matrix.of fun i j : Fin k => A i.succ j.succ - A i.castSucc j.succ) := by
        ext i j
        simp only [Matrix.of_apply, M, A, Fin.val_succ, Fin.val_castSucc]
        rfl
      rw [hM_eq]
      exact hA_pos
    have hM_TN : M.IsTotallyNonneg :=
      isTotallyNonneg_of_lowerTriangular_flag_pos N M hM_tri hM_flag
    have hL₁_eq : L₁ = lowerOnes (N + 1) * blockDiagOne M := by
      ext i j
      rw [Matrix.mul_apply]
      let g : ℕ → ℝ := fun r =>
        if hr : r < N + 1 then blockDiagOne M ⟨r, hr⟩ j else 0
      have hsum :
          (∑ r : Fin (N + 1), lowerOnes (N + 1) i r * blockDiagOne M r j) =
            ∑ r ∈ Finset.range (i.val + 1), g r := by
        have hconv :
            (∑ r : Fin (N + 1), lowerOnes (N + 1) i r * blockDiagOne M r j) =
              ∑ r ∈ Finset.range (N + 1),
                if hr : r < N + 1 then lowerOnes (N + 1) i ⟨r, hr⟩ * blockDiagOne M ⟨r, hr⟩ j else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun r =>
            if hr : r < N + 1 then lowerOnes (N + 1) i ⟨r, hr⟩ * blockDiagOne M ⟨r, hr⟩ j else 0)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dif_pos r.isLt]
        rw [hconv]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : i.val + 1 ≤ N + 1))]
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hr1 : r < i.val + 1 := Finset.mem_range.mp hr
          have hrN : r < N + 1 := by omega
          have hle : (⟨r, hrN⟩ : Fin (N + 1)) ≤ i := by
            change r ≤ i.val; omega
          simp only [g, dif_pos hrN, lowerOnes, if_pos hle, one_mul]
        · intro r hr hnot
          have hrN : r < N + 1 := Finset.mem_range.mp hr
          have hgt : ¬ r < i.val + 1 := fun h => hnot (Finset.mem_range.mpr h)
          have hnle : ¬ (⟨r, hrN⟩ : Fin (N + 1)) ≤ i := by
            change ¬ r ≤ i.val; omega
          simp only [dif_pos hrN, lowerOnes, if_neg hnle, zero_mul]
      rw [hsum]
      have htel : ∀ (m : ℕ) (hm : m < N + 1),
          (∑ r ∈ Finset.range (m + 1), g r) = L₁ ⟨m, hm⟩ j := by
        intro m
        induction m with
        | zero =>
          intro hm
          rw [Finset.sum_range_one]
          dsimp only [g]
          rw [dif_pos hm]
          refine Fin.cases ?_ (fun j' => ?_) j
          · exact (hL₁_col0 0).symm
          · have hlt : (0 : Fin (N + 1)) < j'.succ := Fin.succ_pos j'
            exact (hL₁_tri hlt).symm
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ih (by omega)]
          dsimp only [g]
          rw [dif_pos hm]
          refine Fin.cases ?_ (fun j' => ?_) j
          · have hsucc : (⟨m + 1, hm⟩ : Fin (N + 1)) = (⟨m, by omega⟩ : Fin N).succ := rfl
            rw [hsucc, blockDiagOne_succ_zero, add_zero, hL₁_col0, hL₁_col0]
          · have hsucc : (⟨m + 1, hm⟩ : Fin (N + 1)) = (⟨m, by omega⟩ : Fin N).succ := rfl
            rw [hsucc, blockDiagOne_succ_succ]
            simp only [M]
            have hcast : (⟨m, by omega⟩ : Fin N).castSucc = ⟨m, by omega⟩ := rfl
            rw [hcast]
            ring
      exact (htel i.val i.isLt).symm
    have hL₁_TN : L₁.IsTotallyNonneg := by
      rw [hL₁_eq]
      exact isTotallyNonneg_mul (lowerOnes_isTotallyNonneg (N + 1))
        (isTotallyNonneg_blockDiagOne hM_TN)
    exact isTotallyNonneg_of_row_col_scale hL₁_TN (r := fun i => L i 0) (c := fun _ => 1)
      (fun i => (hcol0_pos i).le) (fun _ => zero_le_one)
      (fun i j => by simp [L₁, mul_div_cancel₀ _ (hcol0_pos i).ne'])

/-! ### Galvin–Pacurar Theorem 1.2 (Newton basis change-of-basis) -/

/-- Coefficients `C(a, b)_{i, k}` expressing `∏_{r < i} (x - a r)` in the Newton basis
`{∏_{r < k} (x - b r)}`. -/
noncomputable def newtonChange (a b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => (b 0 - a i) * newtonChange a b i 0
  | i + 1, k + 1 => newtonChange a b i k + (b (k + 1) - a i) * newtonChange a b i (k + 1)

theorem newtonChange_eq_zero_of_lt (a b : ℕ → ℝ) {i k : ℕ} (h : i < k) :
    newtonChange a b i k = 0 := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [newtonChange, ih (by omega : i < k), ih (by omega : i < k + 1),
        mul_zero, add_zero]

theorem sum_newtonChange_mul_newtonBasis (a b : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (i + 1), newtonChange a b i k * newtonBasis b k x) =
      newtonBasis a i x := by
  induction i with
  | zero =>
    simp [newtonChange, newtonBasis]
  | succ i ih =>
    rw [newtonBasis_succ, ← ih, Finset.sum_mul]
    have hsplit : ∀ k,
        newtonChange a b i k * newtonBasis b k x * (x - a i) =
          (b k - a i) * newtonChange a b i k * newtonBasis b k x +
            newtonChange a b i k * newtonBasis b (k + 1) x := by
      intro k
      rw [newtonBasis_succ]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 :
        (∑ k ∈ Finset.range (i + 1), (b k - a i) * newtonChange a b i k * newtonBasis b k x) =
          ∑ k ∈ Finset.range (i + 2), (b k - a i) * newtonChange a b i k * newtonBasis b k x := by
      symm
      rw [Finset.sum_range_succ, newtonChange_eq_zero_of_lt a b (Nat.lt_succ_self i)]
      simp
    have h2 :
        (∑ k ∈ Finset.range (i + 1), newtonChange a b i k * newtonBasis b (k + 1) x) =
          ∑ k ∈ Finset.range (i + 2),
            (if k = 0 then (0 : ℝ) else newtonChange a b i (k - 1)) * newtonBasis b k x := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero => simp [newtonChange]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, newtonChange]
      ring

theorem newtonChange_succ_zero (a b : ℕ → ℝ) (i : ℕ) :
    newtonChange a b (i + 1) 0 = (b 0 - a i) * newtonChange a b i 0 := rfl

theorem newtonChange_succ_succ (a b : ℕ → ℝ) (i k : ℕ) :
    newtonChange a b (i + 1) (k + 1) =
      newtonChange a b i k + (b (k + 1) - a i) * newtonChange a b i (k + 1) := rfl

theorem newtonChange_shift_of_eq (a b : ℕ → ℝ) (h0 : a 0 = b 0) :
    ∀ i : ℕ,
      newtonChange a b (i + 1) 0 = 0 ∧
        ∀ k : ℕ, newtonChange a b (i + 1) (k + 1) =
          newtonChange (fun r => a (r + 1)) (fun r => b (r + 1)) i k := by
  intro i
  induction i with
  | zero =>
    refine ⟨by rw [newtonChange_succ_zero, h0, sub_self, zero_mul], fun k => ?_⟩
    cases k with
    | zero => simp [newtonChange]
    | succ k => simp [newtonChange]
  | succ i ih =>
    constructor
    · rw [newtonChange_succ_zero, ih.1, mul_zero]
    · intro k
      cases k with
      | zero =>
        rw [newtonChange_succ_succ, ih.1, ih.2 0, zero_add, newtonChange_succ_zero]
      | succ k =>
        rw [newtonChange_succ_succ, ih.2 k, ih.2 (k + 1), newtonChange_succ_succ]

theorem newtonChange_factor_first (a b : ℕ → ℝ) :
    ∀ i : ℕ,
      newtonChange a b (i + 1) 0 =
        (b 0 - a 0) * newtonChange (fun r => a (r + 1)) b i 0 ∧
      ∀ k : ℕ, newtonChange a b (i + 1) (k + 1) =
        newtonChange (fun r => a (r + 1)) b i k +
          (b (k + 1) - a 0) * newtonChange (fun r => a (r + 1)) b i (k + 1) := by
  intro i
  induction i with
  | zero =>
    refine ⟨by simp [newtonChange], fun k => ?_⟩
    cases k with
    | zero => simp [newtonChange]
    | succ k => simp [newtonChange]
  | succ i ih =>
    constructor
    · rw [newtonChange_succ_zero, ih.1, newtonChange_succ_zero]
      ring
    · intro k
      cases k with
      | zero =>
        rw [newtonChange_succ_succ, ih.1, ih.2 0, newtonChange_succ_zero, newtonChange_succ_succ]
        ring
      | succ k =>
        rw [newtonChange_succ_succ, ih.2 k, ih.2 (k + 1), newtonChange_succ_succ,
          newtonChange_succ_succ]
        ring

/-- Finite `N × N` Newton change-of-basis matrix. -/
noncomputable def newtonChangeMat (N : ℕ) (a b : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i k => newtonChange a b i.val k.val

/-- Galvin–Pacurar cap condition for `N` steps. -/
def CapValid : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | 0, _, _ => True
  | N + 1, a, b =>
      (a 0 = b 0 ∧ CapValid N (fun r => a (r + 1)) (fun r => b (r + 1))) ∨
      (a 0 ≤ b 0 ∧ CapValid N (fun r => a (r + 1)) b)

/-- **Galvin–Pacurar Theorem 1.2**: if `b` is nondecreasing and `(a, b)` satisfies the
cap condition for `N` steps, then `newtonChangeMat N a b` is totally nonnegative. -/
theorem newtonChangeMat_isTotallyNonneg :
    ∀ (N : ℕ) (a b : ℕ → ℝ), Monotone b → CapValid N a b →
      (newtonChangeMat N a b).IsTotallyNonneg
  | 0, _, _, _, _ => by
    intro k rows cols _ _
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (rows 0)
  | N + 1, a, b, hb, hcap => by
    rcases hcap with ⟨h0, hnext⟩ | ⟨hle, hnext⟩
    · have hmat :
          newtonChangeMat (N + 1) a b =
            blockDiagOne (newtonChangeMat N (fun r => a (r + 1)) (fun r => b (r + 1))) := by
        ext i k
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun k' => ?_) k
          · simp [newtonChangeMat, newtonChange]
          · simp [newtonChangeMat, newtonChange]
        · refine Fin.cases ?_ (fun k' => ?_) k
          · simp [newtonChangeMat, (newtonChange_shift_of_eq a b h0 i'.val).1]
          · simp [newtonChangeMat, (newtonChange_shift_of_eq a b h0 i'.val).2 k'.val]
      rw [hmat]
      have hb' : Monotone (fun r => b (r + 1)) := fun x y hxy => hb (Nat.add_le_add_right hxy 1)
      exact isTotallyNonneg_blockDiagOne (newtonChangeMat_isTotallyNonneg N _ _ hb' hnext)
    · let C' := newtonChangeMat N (fun r => a (r + 1)) b
      let d : Fin N → ℝ := fun r => b r.val - a 0
      have hd : ∀ r : Fin N, 0 ≤ d r := fun r => by
        have hbr : b 0 ≤ b r.val := hb (Nat.zero_le r.val)
        dsimp only [d]
        linarith
      have hmat :
          newtonChangeMat (N + 1) a b = blockDiagOne C' * lowerBidiag N d := by
        ext i j
        rw [Matrix.mul_apply]
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [Finset.sum_eq_single (0 : Fin (N + 1))]
          · refine Fin.cases ?_ (fun j' => ?_) j
            · simp [newtonChangeMat, newtonChange, lowerBidiag]
            · have hne : (0 : Fin (N + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
              simp [newtonChangeMat, newtonChange, lowerBidiag, hne]
          · intro r _ hr
            obtain ⟨r', rfl⟩ := Fin.eq_succ_of_ne_zero hr
            simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fin.sum_univ_succ, blockDiagOne_succ_zero, zero_mul, zero_add]
          simp_rw [blockDiagOne_succ_succ]
          refine Fin.cases ?_ (fun j' => ?_) j
          · let r0 : Fin N := ⟨0, Nat.zero_lt_of_lt i'.isLt⟩
            rw [Finset.sum_eq_single r0]
            · have hLB : lowerBidiag N d r0.succ 0 = b 0 - a 0 := by
                unfold lowerBidiag
                rw [if_neg (Fin.succ_ne_zero r0), dif_pos (by simp [r0])]
                rfl
              rw [hLB]
              simp only [C', newtonChangeMat, Fin.val_succ, Fin.val_zero]
              rw [(newtonChange_factor_first a b i'.val).1]
              ring
            · intro r _ hr
              have hne : r.succ ≠ (0 : Fin (N + 1)) := Fin.succ_ne_zero r
              have hval : r.val ≠ 0 := fun h => hr (Fin.ext h)
              simp [lowerBidiag, hne, hval]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hj : j'.val + 1 < N
            · let jnext : Fin N := ⟨j'.val + 1, hj⟩
              have hne : j' ≠ jnext := fun h => by
                have := congrArg Fin.val h
                dsimp [jnext] at this
                omega
              rw [Finset.sum_eq_add j' jnext hne]
              · have h1 : lowerBidiag N d j'.succ j'.succ = 1 := by simp [lowerBidiag]
                have h2 : lowerBidiag N d jnext.succ j'.succ = b (j'.val + 1) - a 0 := by
                  have hne' : jnext.succ ≠ j'.succ := fun h => hne (Fin.succ_injective _ h).symm
                  unfold lowerBidiag
                  rw [if_neg hne', dif_pos (by simp [jnext])]
                  rfl
                rw [h1, h2, mul_one]
                simp only [C', newtonChangeMat, jnext, Fin.val_succ]
                rw [(newtonChange_factor_first a b i'.val).2 j'.val]
                ring
              · intro r _ hpair
                have hr1 : r.succ ≠ j'.succ := fun h => hpair.1 (Fin.succ_injective _ h)
                have hr2 : r.val ≠ j'.val + 1 := fun h => hpair.2 (Fin.ext h)
                simp [lowerBidiag, hr1, hr2]
              · intro h; exact absurd (Finset.mem_univ _) h
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single j']
              · have h1 : lowerBidiag N d j'.succ j'.succ = 1 := by simp [lowerBidiag]
                rw [h1, mul_one]
                simp only [C', newtonChangeMat, Fin.val_succ]
                rw [(newtonChange_factor_first a b i'.val).2 j'.val]
                have hzero : newtonChange (fun r => a (r + 1)) b i'.val (j'.val + 1) = 0 :=
                  newtonChange_eq_zero_of_lt _ _ (by omega)
                rw [hzero, mul_zero, add_zero]
              · intro r _ hr
                have hr1 : r.succ ≠ j'.succ := fun h => hr (Fin.succ_injective _ h)
                have hr2 : r.val ≠ j'.val + 1 := by omega
                simp [lowerBidiag, hr1, hr2]
              · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmat]
      exact isTotallyNonneg_mul
        (isTotallyNonneg_blockDiagOne (newtonChangeMat_isTotallyNonneg N _ _ hb hnext))
        (lowerBidiag_isTotallyNonneg N hd)

end Conjectures.WangYangFussNarayana
end

-- ===== from lean/Conjectures/WangYangFussNarayana.lean =====
section
/-!
# Wang–Yang's Fuss–Narayana Conjecture (Conjecture 4.1)

Complete Lean 4 formalization of Conjecture 4.1 of Yi Wang and Arthur L. B. Yang,
*Total positivity of Narayana matrices*, Discrete Mathematics **341** (2018),
following `results/wang-yang-fuss-narayana/proof.md`.

For every integer `m ≥ 2` (in fact every `m ≥ 1`), all six arrays have their conjectured
positivity properties on arbitrary finite row and column selections:
1. `matB_isTotallyNonneg`: `[B(n, k)]` is totally nonnegative (TN).
2. `matA_isTotallyNonneg`: `[A(n, k)]` is totally nonnegative (TN).
3. `matBRev_isTotallyNonneg`: `[B(n, n - k)]` is totally nonnegative (TN).
4. `matARev_isTotallyNonneg`: `[A(n, n - k)]` is totally nonnegative (TN).
5. `matBSquare_isStrictlyTotallyPos`: `[B(n + k, k)]` is strictly totally positive (STP).
6. `matASquare_isStrictlyTotallyPos`: `[A(n + k, k)]` is strictly totally positive (STP).
-/

namespace Conjectures.WangYangFussNarayana

open Matrix Filter Topology Finset
open scoped BigOperators

/-! ### Part 1: The two squares are strictly totally positive -/

section Squares

/-- Parameter sequences `(t, a, b)` for the expanded square matrix with `m + 1` factors per column. -/
private noncomputable def sqT (m s q : ℕ) : ℝ :=
  let k := q / (m + 1)
  let r := q % (m + 1)
  if r < m then -(((k + s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / (m : ℝ))
  else -((k + 1 : ℕ) : ℝ)

private noncomputable def sqA (m q : ℕ) : ℝ :=
  let r := q % (m + 1)
  if r < m then ((m - 1 : ℕ) : ℝ) / (m : ℝ) else 0

private noncomputable def sqB (m s q : ℕ) : ℝ :=
  let k := q / (m + 1)
  let r := q % (m + 1)
  if r < m then ((k + s : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / (m : ℝ)
  else ((k + 1 : ℕ) : ℝ)

private theorem sqB_pos {m : ℕ} (hm : 1 ≤ m) (s q : ℕ) : 0 < sqB m s q := by
  unfold sqB
  dsimp only
  split_ifs <;> positivity

private theorem sqT_neg {m : ℕ} (hm : 1 ≤ m) (s q : ℕ) : sqT m s q < 0 := by
  unfold sqT
  dsimp only
  split_ifs <;> linarith [show (0 : ℝ) < ((q / (m + 1) + s : ℕ) : ℝ) +
    ((q % (m + 1) + 1 : ℕ) : ℝ) / (m : ℝ) by positivity,
    show (0 : ℝ) < ((q / (m + 1) + 1 : ℕ) : ℝ) by positivity]

private theorem sqA_nonneg (m q : ℕ) : 0 ≤ sqA m q := by
  unfold sqA
  dsimp only
  split_ifs <;> positivity

private theorem sq_den_pos_nonneg {m : ℕ} (hm : 1 ≤ m) (s q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < sqA m q * x + sqB m s q := by
  have ha := sqA_nonneg m q
  have hb := sqB_pos hm s q
  nlinarith

private theorem sq_cross_pos {m : ℕ} (hm : 1 ≤ m) (s q₁ q₂ : ℕ) (hq : q₁ ≤ q₂) :
    0 < sqA m q₂ * sqT m s q₁ + sqB m s q₂ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set k₁ := q₁ / (m + 1)
  set r₁ := q₁ % (m + 1)
  set k₂ := q₂ / (m + 1)
  set r₂ := q₂ % (m + 1)
  have hdiv1 : q₁ = (m + 1) * k₁ + r₁ := (Nat.div_add_mod q₁ (m + 1)).symm
  have hdiv2 : q₂ = (m + 1) * k₂ + r₂ := (Nat.div_add_mod q₂ (m + 1)).symm
  have hr1_lt : r₁ < m + 1 := Nat.mod_lt q₁ (by omega)
  have hr2_lt : r₂ < m + 1 := Nat.mod_lt q₂ (by omega)
  have hk_le : k₁ ≤ k₂ := Nat.div_le_div_right hq
  unfold sqA sqT sqB
  dsimp only
  change 0 < (if r₂ < m then ((m - 1 : ℕ) : ℝ) / (m : ℝ) else 0) *
      (if r₁ < m then -(((k₁ + s : ℕ) : ℝ) + ((r₁ + 1 : ℕ) : ℝ) / (m : ℝ))
        else -((k₁ + 1 : ℕ) : ℝ)) +
      (if r₂ < m then ((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ)
        else ((k₂ + 1 : ℕ) : ℝ))
  by_cases hr2 : r₂ < m
  · simp only [hr2, ite_true]
    have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hu2_pos : 0 < ((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
    -- Bound `-t(q₁) ≤ u(k₂, r₂ + 1)`.
    have hv_le :
        (if r₁ < m then ((k₁ + s : ℕ) : ℝ) + ((r₁ + 1 : ℕ) : ℝ) / (m : ℝ)
          else ((k₁ + 1 : ℕ) : ℝ)) ≤
        ((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ) := by
      split_ifs with hr1
      · rcases eq_or_lt_of_le hk_le with hkeq | hklt
        · have hrle : r₁ ≤ r₂ := by
            have : (m + 1) * k₁ + r₁ ≤ (m + 1) * k₂ + r₂ := by omega
            rw [hkeq] at this
            omega
          rw [hkeq]
          gcongr
        · have hrm : ((r₁ + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
            rw [div_le_one hm_pos]
            exact_mod_cast (by omega : r₁ + 1 ≤ m)
          have hkk : ((k₁ + s : ℕ) : ℝ) + 1 ≤ ((k₂ + s : ℕ) : ℝ) := by
            have : k₁ + s + 1 ≤ k₂ + s := by omega
            exact_mod_cast this
          have hr2_nn : (0 : ℝ) ≤ ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
          linarith
      · have hklt : k₁ < k₂ := by
          have hr1_eq : r₁ = m := by omega
          by_contra h
          have hkeq : k₁ = k₂ := by omega
          have : (m + 1) * k₁ + r₁ ≤ (m + 1) * k₂ + r₂ := by omega
          rw [hkeq, hr1_eq] at this
          omega
        have hkk : ((k₁ + 1 : ℕ) : ℝ) ≤ ((k₂ + s : ℕ) : ℝ) := by
          have : k₁ + 1 ≤ k₂ + s := by omega
          exact_mod_cast this
        have hr2_nn : (0 : ℝ) ≤ ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        linarith
    have hneg :
        (if r₁ < m then -(((k₁ + s : ℕ) : ℝ) + ((r₁ + 1 : ℕ) : ℝ) / (m : ℝ))
          else -((k₁ + 1 : ℕ) : ℝ)) =
        -(if r₁ < m then ((k₁ + s : ℕ) : ℝ) + ((r₁ + 1 : ℕ) : ℝ) / (m : ℝ)
          else ((k₁ + 1 : ℕ) : ℝ)) := by
      split_ifs <;> rfl
    rw [hneg, hcast_m]
    have ha_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact div_nonneg (by linarith) hm_pos.le
    have hbound :
        (((m : ℝ) - 1) / (m : ℝ)) *
          (if r₁ < m then ((k₁ + s : ℕ) : ℝ) + ((r₁ + 1 : ℕ) : ℝ) / (m : ℝ)
            else ((k₁ + 1 : ℕ) : ℝ)) ≤
        (((m : ℝ) - 1) / (m : ℝ)) * (((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hv_le ha_nn
    have hgap :
        (((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ)) -
          (((m : ℝ) - 1) / (m : ℝ)) * (((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ)) =
        (((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ)) / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    have hgap_pos : 0 < (((k₂ + s : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) / (m : ℝ)) / (m : ℝ) :=
      div_pos hu2_pos hm_pos
    linarith
  · simp only [hr2, ite_false, zero_mul, zero_add]
    positivity

private theorem ratProd_sq_group {m : ℕ} (hm : 1 ≤ m) (s n k : ℕ) :
    ratProd (sqT m s) (sqA m) (sqB m s) (k * (m + 1)) (n : ℝ) =
      squareUnified m s n k / squareUnified m s n 0 := by
  induction k with
  | zero =>
    have h0 : squareUnified m s n 0 ≠ 0 := (squareUnified_pos hm s n 0).ne'
    simp [div_self h0]
  | succ k ih =>
    rw [show (k + 1) * (m + 1) = k * (m + 1) + (m + 1) by ring, ratProd_add, ih]
    have hblock :
        ratProd (fun h => sqT m s (k * (m + 1) + h))
          (fun h => sqA m (k * (m + 1) + h))
          (fun h => sqB m s (k * (m + 1) + h)) (m + 1) (n : ℝ) =
        squareUnified m s n (k + 1) / squareUnified m s n k := by
      rw [squareUnified_succ_col hm s n k, ratProd_succ]
      congr 1
      · unfold ratProd
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrm : r < m := Finset.mem_range.mp hr
        have hdiv : (k * (m + 1) + r) / (m + 1) = k := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : r < m + 1), add_zero]
        have hmod : (k * (m + 1) + r) % (m + 1) = r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : r < m + 1)]
        simp only [sqT, sqA, sqB, hdiv, hmod, hrm, ite_true, sub_neg_eq_add]
        ring
      · have hdiv : (k * (m + 1) + m) / (m + 1) = k := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero]
        have hmod : (k * (m + 1) + m) % (m + 1) = m := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : m < m + 1)]
        simp only [sqT, sqA, sqB, hdiv, hmod, lt_irrefl, ite_false, zero_mul, zero_add,
          sub_neg_eq_add]
    rw [hblock]
    have hk : squareUnified m s n k ≠ 0 := (squareUnified_pos hm s n k).ne'
    have h0 : squareUnified m s n 0 ≠ 0 := (squareUnified_pos hm s n 0).ne'
    field_simp [hk, h0]

/-- Unified square matrix `S_s(n, k)` is strictly totally positive for every `m ≥ 1`. -/
theorem squareUnified_isStrictlyTotallyPos {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    IsStrictlyTotallyPos (fun n k : ℕ => squareUnified m s n k) := by
  let E : Matrix ℕ ℕ ℝ := fun n q => ratProd (sqT m s) (sqA m) (sqB m s) q (n : ℝ)
  have hE : IsStrictlyTotallyPos E := by
    apply isStrictlyTotallyPos_of_consecutive_cols
    intro p rows start hrows
    apply det_ratProd_pos (sqT m s) (sqA m) (sqB m s) start p (fun i => (rows i : ℝ))
    · intro a b hab
      exact Nat.cast_lt.mpr (hrows hab)
    · intro i h _
      exact sq_den_pos_nonneg hm s h (Nat.cast_nonneg _)
    · intro i
      unfold ratProd
      refine Finset.prod_pos fun h _ => div_pos ?_ (sq_den_pos_nonneg hm s h (Nat.cast_nonneg _))
      have hneg := sqT_neg hm s h
      have hnn : (0 : ℝ) ≤ (rows i : ℝ) := Nat.cast_nonneg _
      linarith
    · intro r q _ hrq _
      exact sq_cross_pos hm s r q hrq
  have hsub : IsStrictlyTotallyPos (E.submatrix id (fun k => k * (m + 1))) :=
    hE.submatrix strictMono_id (fun a b hab =>
      Nat.mul_lt_mul_of_pos_right hab (by omega))
  exact hsub.of_row_col_scale
    (r := fun n => squareUnified m s n 0) (c := fun _ => 1)
    (fun n => squareUnified_pos hm s n 0) (fun _ => zero_lt_one)
    (fun n k => by
      change squareUnified m s n k =
        squareUnified m s n 0 * ratProd (sqT m s) (sqA m) (sqB m s) (k * (m + 1)) (n : ℝ) * 1
      rw [mul_one, ratProd_sq_group hm s n k, mul_div_cancel₀ _ (squareUnified_pos hm s n 0).ne'])

/-- **Wang–Yang Conjecture 4.1 (Type B square)**: `[B(n + k, k)]` is strictly totally positive
for every integer `m ≥ 2`. -/
theorem matBSquare_isStrictlyTotallyPos {m : ℕ} (hm : 2 ≤ m) :
    IsStrictlyTotallyPos (matBSquare m) := by
  have heq : matBSquare m = (fun n k => squareUnified m 0 n k) := by
    ext n k
    exact matBSquare_eq_squareUnified m n k
  rw [heq]
  exact squareUnified_isStrictlyTotallyPos (by omega : 1 ≤ m) 0

/-- **Wang–Yang Conjecture 4.1 (Type A square)**: `[A(n + k, k)]` is strictly totally positive
for every integer `m ≥ 2`. -/
theorem matASquare_isStrictlyTotallyPos {m : ℕ} (hm : 2 ≤ m) :
    IsStrictlyTotallyPos (matASquare m) := by
  exact (squareUnified_isStrictlyTotallyPos (by omega : 1 ≤ m) 1).of_row_col_scale
    (r := fun n => (((n + 1 : ℕ) : ℝ))⁻¹) (c := fun _ => 1)
    (fun n => by positivity) (fun _ => zero_lt_one)
    (fun n k => by
      rw [matASquare_eq_squareUnified]
      ring)

end Squares

/-! ### Part 2: The two ordinary triangles are totally nonnegative -/

section OrdinaryTriangles

private noncomputable def ordBase (s h : ℕ) : ℝ :=
  if h % 2 = 0 then ((h / 2 : ℕ) : ℝ) - (s : ℝ) else ((h / 2 : ℕ) : ℝ)

private noncomputable def ordA (m h : ℕ) : ℝ :=
  if h % 2 = 0 then 0 else ((m - 1 : ℕ) : ℝ)

private noncomputable def ordB (m s h : ℕ) : ℝ :=
  if h % 2 = 0 then 1 else (m : ℝ) * (s : ℝ) + ((h / 2 : ℕ) : ℝ) + 1

private theorem ordBase_mono {s : ℕ} (hs : s ≤ 1) : Monotone (ordBase s) := by
  intro i j hij
  unfold ordBase
  split_ifs with hi hj
  · have : i / 2 ≤ j / 2 := Nat.div_le_div_right hij
    have : ((i / 2 : ℕ) : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · have : i / 2 ≤ j / 2 := Nat.div_le_div_right hij
    have : ((i / 2 : ℕ) : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := by exact_mod_cast this
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  · have hlt : i < j := by omega
    have hdiv : i / 2 + 1 ≤ j / 2 := by omega
    have hdivR : ((i / 2 : ℕ) : ℝ) + 1 ≤ ((j / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs
    linarith
  · have : i / 2 ≤ j / 2 := Nat.div_le_div_right hij
    exact_mod_cast this

private theorem ordBase_ge_neg_s (s h : ℕ) : -(s : ℝ) ≤ ordBase s h := by
  unfold ordBase
  split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (h / 2), Nat.cast_nonneg (α := ℝ) s]

private theorem ord_den_ge_one {m : ℕ} (hm : 1 ≤ m) (s h : ℕ) {x : ℝ} (hx : -(s : ℝ) ≤ x) :
    1 ≤ ordA m h * x + ordB m s h := by
  unfold ordA ordB
  split_ifs
  · linarith
  · have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h1 : ((m : ℝ) - 1) * (-(s : ℝ)) ≤ ((m : ℝ) - 1) * x :=
      mul_le_mul_of_nonneg_left hx hm1
    have hnn : (0 : ℝ) ≤ (s : ℝ) + ((h / 2 : ℕ) : ℝ) := by positivity
    rw [hcast_m]
    linarith

private theorem ordBase_at_row {s : ℕ} (hs : s ≤ 1) (n : ℕ) :
    ordBase s (2 * n + s) = (n : ℝ) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · unfold ordBase
    simp
  · unfold ordBase
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [hd]

private theorem ratProd_ord_even (m s n k : ℕ) :
    ratProd (ordBase s) (ordA m) (ordB m s) (2 * k) (n : ℝ) =
      ∏ j ∈ Finset.range k,
        ((((n : ℝ) - (j : ℝ) + (s : ℝ)) * ((n : ℝ) - (j : ℝ))) /
          (((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ) * (s : ℝ) + (j : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ratProd_succ, ratProd_succ, ih,
      Finset.prod_range_succ, mul_assoc]
    congr 1
    have h0m : (2 * k) % 2 = 0 := by omega
    have h0d : (2 * k) / 2 = k := by omega
    have h1m : (2 * k + 1) % 2 ≠ 0 := by omega
    have h1d : (2 * k + 1) / 2 = k := by omega
    simp only [ordBase, ordA, ordB, h0m, h0d, h1m, h1d, ite_true, ite_false, zero_mul, zero_add,
      div_one]
    ring

/-- Unified ordinary triangle `fussEntry m s` is totally nonnegative for `m ≥ 1`, `s ≤ 1`. -/
theorem fussEntry_isTotallyNonneg {m s : ℕ} (hm : 1 ≤ m) (hs : s ≤ 1) :
    Matrix.IsTotallyNonneg (Matrix.of fun n k : ℕ => fussEntry m s n k) := by
  apply isTotallyNonneg_of_fin_sections
  intro N
  let M : ℕ := 2 * N + 2
  let node : ℝ → ℕ → ℝ := fun ε i => ordBase s i + ε * (i : ℝ)
  let L : ℝ → Matrix (Fin M) (Fin M) ℝ := fun ε i j =>
    ratProd (node ε) (ordA m) (ordB m s) j.val (node ε i.val)
  let L0 : Matrix (Fin M) (Fin M) ℝ := fun i j =>
    ratProd (ordBase s) (ordA m) (ordB m s) j.val (ordBase s i.val)
  -- Step 1: For every `ε > 0`, `L ε` is TN by the triangular minor test + Formula (1).
  have hL_TN : ∀ ε : ℝ, 0 < ε → (L ε).IsTotallyNonneg := by
    intro ε hε
    have hnode_strict : StrictMono (node ε) := by
      intro i j hij
      have h1 : ordBase s i ≤ ordBase s j := ordBase_mono hs hij.le
      have h2 : ε * (i : ℝ) < ε * (j : ℝ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hij) hε
      dsimp only [node]
      linarith
    have hnode_ge : ∀ i : ℕ, -(s : ℝ) ≤ node ε i := fun i => by
      have h1 := ordBase_ge_neg_s s i
      have h2 : 0 ≤ ε * (i : ℝ) := by positivity
      dsimp only [node]
      linarith
    apply isTotallyNonneg_of_lowerTriangular_flag_pos M (L ε)
    · intro i j hij
      have hij' : i.val < j.val := hij
      dsimp only [L, ratProd]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hij') ?_
      simp
    · intro k start hsk
      have hdet := det_ratProd_pos (node ε) (ordA m) (ordB m s) 0 k
        (fun i : Fin k => node ε (start + i.val))
        (fun a b hab => hnode_strict (by omega))
        (fun i h _ => lt_of_lt_of_le zero_lt_one (ord_den_ge_one hm s h (hnode_ge _)))
        (fun i => by simp)
        (fun r q _ _ _ => lt_of_lt_of_le zero_lt_one (ord_den_ge_one hm s q (hnode_ge _)))
      simpa [L] using hdet
  -- Step 2: `L ε → L0` as `ε → 0⁺`, so `L0` is TN.
  have hlim : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 L0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    dsimp only [L, L0, ratProd]
    refine tendsto_finsetProd (Finset.range j.val) fun h _ => ?_
    have hnode_lim : ∀ r : ℕ, Tendsto (fun ε : ℝ => node ε r) (𝓝[>] (0 : ℝ)) (𝓝 (ordBase s r)) := by
      intro r
      have hmul : Tendsto (fun ε : ℝ => ε * (r : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 * (r : ℝ))) :=
        (continuousWithinAt_id).mul tendsto_const_nhds
      simpa [node] using tendsto_const_nhds.add hmul
    have hnum : Tendsto (fun ε : ℝ => node ε i.val - node ε h) (𝓝[>] (0 : ℝ))
        (𝓝 (ordBase s i.val - ordBase s h)) :=
      (hnode_lim i.val).sub (hnode_lim h)
    have hden : Tendsto (fun ε : ℝ => ordA m h * node ε i.val + ordB m s h) (𝓝[>] (0 : ℝ))
        (𝓝 (ordA m h * ordBase s i.val + ordB m s h)) :=
      (tendsto_const_nhds.mul (hnode_lim i.val)).add tendsto_const_nhds
    have hne : ordA m h * ordBase s i.val + ordB m s h ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (ord_den_ge_one hm s h (ordBase_ge_neg_s s i.val))).ne'
    exact hnum.div hden hne
  have hL0_TN : L0.IsTotallyNonneg :=
    isTotallyNonneg_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hL_TN ε hε)
  -- Step 3: Extract the `(2n + s, 2k)` submatrix and restore positive scalings.
  let rowMap : Fin N → Fin M := fun n => ⟨2 * n.val + s, by omega⟩
  let colMap : Fin N → Fin M := fun k => ⟨2 * k.val, by omega⟩
  have hrow_mono : StrictMono rowMap := fun a b hab => by
    change 2 * a.val + s < 2 * b.val + s
    omega
  have hcol_mono : StrictMono colMap := fun a b hab => by
    change 2 * a.val < 2 * b.val
    omega
  have hsub_TN : (L0.submatrix rowMap colMap).IsTotallyNonneg :=
    hL0_TN.submatrix hrow_mono hcol_mono
  exact isTotallyNonneg_of_row_col_scale hsub_TN
    (r := fun n : Fin N => fussEntry m s n.val 0)
    (c := fun k : Fin N => ((k.val.factorial : ℝ))⁻¹)
    (fun n => (fussEntry_col_zero_pos hm s n.val).le)
    (fun k => by positivity)
    (fun n k => by
      change fussEntry m s n.val k.val =
        fussEntry m s n.val 0 *
          ratProd (ordBase s) (ordA m) (ordB m s) (2 * k.val) (ordBase s (2 * n.val + s)) *
          ((k.val.factorial : ℝ))⁻¹
      rw [ordBase_at_row hs n.val, ratProd_ord_even]
      have hid := ordinary_product_identity hm s n.val k.val
      have hfac : (k.val.factorial : ℝ) ≠ 0 := by positivity
      calc
        fussEntry m s n.val k.val
            = (k.val.factorial : ℝ) * fussEntry m s n.val k.val * ((k.val.factorial : ℝ))⁻¹ := by
                field_simp [hfac]
        _ = fussEntry m s n.val 0 *
              (∏ j ∈ Finset.range k.val,
                ((((n.val : ℝ) - (j : ℝ) + (s : ℝ)) * ((n.val : ℝ) - (j : ℝ))) /
                  (((m - 1 : ℕ) : ℝ) * (n.val : ℝ) + (m : ℝ) * (s : ℝ) + (j : ℝ) + 1))) *
              ((k.val.factorial : ℝ))⁻¹ := by rw [hid])

/-- **Wang–Yang Conjecture 4.1 (Ordinary Type B triangle)**: `[B(n, k)]` is totally nonnegative
for every integer `m ≥ 2`. -/
theorem matB_isTotallyNonneg {m : ℕ} (hm : 2 ≤ m) :
    (matB m).IsTotallyNonneg := by
  have heq : matB m = Matrix.of (fun n k => fussEntry m 0 n k) := by
    ext n k
    exact (fussEntry_zero m n k).symm
  rw [heq]
  exact fussEntry_isTotallyNonneg (by omega : 1 ≤ m) (by omega : 0 ≤ 1)

/-- **Wang–Yang Conjecture 4.1 (Ordinary Type A triangle)**: `[A(n, k)]` is totally nonnegative
for every integer `m ≥ 2`. -/
theorem matA_isTotallyNonneg {m : ℕ} (hm : 2 ≤ m) :
    (matA m).IsTotallyNonneg := by
  have heq : matA m = Matrix.of (fun n k => fussEntry m 1 n k) := by
    ext n k
    exact (fussEntry_one m n k).symm
  rw [heq]
  exact fussEntry_isTotallyNonneg (by omega : 1 ≤ m) (by omega : 1 ≤ 1)

end OrdinaryTriangles

/-! ### Part 3: The two row-reversed triangles are totally nonnegative -/

section ReversedTriangles

private noncomputable def revAlpha (m s h : ℕ) : ℝ :=
  if h % 2 = 0 then ((h / 2 : ℕ) : ℝ) else ((h / 2 : ℕ) : ℝ) / (m : ℝ) - (s : ℝ)

private theorem capValid_revAlpha {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    ∀ (N : ℕ) (k : ℕ),
      CapValid N (fun r => revAlpha m s (2 * k + r)) (fun r => ((k + r : ℕ) : ℝ)) ∧
      CapValid N (fun r => revAlpha m s (2 * k + 1 + r)) (fun r => ((k + 1 + r : ℕ) : ℝ))
  | 0, _ => ⟨trivial, trivial⟩
  | N + 1, k => by
    have ih := capValid_revAlpha hm s N
    constructor
    · left
      refine ⟨?_, ?_⟩
      · unfold revAlpha
        simp
      · have h1 : (fun r => revAlpha m s (2 * k + (r + 1))) =
            (fun r => revAlpha m s (2 * k + 1 + r)) := funext fun r => by congr 1; omega
        have h2 : (fun r : ℕ => ((k + (r + 1) : ℕ) : ℝ)) =
            (fun r : ℕ => ((k + 1 + r : ℕ) : ℝ)) := funext fun r => by congr 1; omega
        rw [h1, h2]
        exact (ih k).2
    · right
      refine ⟨?_, ?_⟩
      · unfold revAlpha
        have hm1 : (2 * k + 1 + 0) % 2 ≠ 0 := by omega
        have hd1 : (2 * k + 1 + 0) / 2 = k := by omega
        simp only [hm1, ite_false, hd1, Nat.add_zero]
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hdiv : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg k) hmR
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        push_cast
        linarith
      · have h1 : (fun r => revAlpha m s (2 * k + 1 + (r + 1))) =
            (fun r => revAlpha m s (2 * (k + 1) + r)) := funext fun r => by congr 1; omega
        rw [h1]
        exact (ih (k + 1)).1

private theorem fallingMatrix_isTotallyNonneg (M : ℕ) :
    (Matrix.of fun i j : Fin M => newtonBasis (fun r => (r : ℝ)) j.val (i.val : ℝ)).IsTotallyNonneg := by
  apply isTotallyNonneg_of_lowerTriangular_flag_pos M
  · intro i j hij
    have hij' : i.val < j.val := hij
    dsimp only [Matrix.of_apply, newtonBasis]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hij') ?_
    simp
  · intro k start hsk
    have hdet := det_newtonBasis k (fun r => (r : ℝ))
      (fun i : Fin k => ((start + i.val : ℕ) : ℝ))
    have hpos : 0 < ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
        (((start + j.val : ℕ) : ℝ) - ((start + i.val : ℕ) : ℝ)) := by
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hlt : start + i.val < start + j.val := by omega
      have hltR : ((start + i.val : ℕ) : ℝ) < ((start + j.val : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    rw [← hdet] at hpos
    exact hpos

private theorem newtonBasis_revAlpha_even (m s n k : ℕ) :
    newtonBasis (revAlpha m s) (2 * k) (n : ℝ) =
      ∏ j ∈ Finset.range k, (((n : ℝ) - (j : ℝ)) * ((n : ℝ) - ((j : ℝ) / (m : ℝ) - (s : ℝ)))) := by
  induction k with
  | zero => simp [newtonBasis]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, newtonBasis_succ, newtonBasis_succ, ih,
      Finset.prod_range_succ, mul_assoc]
    congr 1
    have h0m : (2 * k) % 2 = 0 := by omega
    have h0d : (2 * k) / 2 = k := by omega
    have h1d : (2 * k + 1) / 2 = k := by omega
    simp [revAlpha, h0m, h0d, h1d]

/-- Unified reversed matrix `C(n, k) * C(m * (n + s), k)` is totally nonnegative for `m ≥ 1`. -/
theorem reversedUnified_isTotallyNonneg {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    Matrix.IsTotallyNonneg
      (Matrix.of fun n k : ℕ => (Nat.choose n k : ℝ) * (Nat.choose (m * (n + s)) k : ℝ)) := by
  apply isTotallyNonneg_of_fin_sections
  intro N
  let M : ℕ := 2 * N + 1
  let H : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => newtonBasis (fun r => (r : ℝ)) j.val (i.val : ℝ)
  let C : Matrix (Fin M) (Fin M) ℝ := newtonChangeMat M (revAlpha m s) (fun r => (r : ℝ))
  have hH_TN : H.IsTotallyNonneg := fallingMatrix_isTotallyNonneg M
  have hC_TN : C.IsTotallyNonneg := by
    apply newtonChangeMat_isTotallyNonneg M (revAlpha m s) (fun r => (r : ℝ))
    · intro x y hxy; exact Nat.cast_le.mpr hxy
    · have hcap := (capValid_revAlpha hm s M 0).1
      convert hcap using 1 <;> (funext r; simp)
  have hprod_TN : (H * Cᵀ).IsTotallyNonneg := isTotallyNonneg_mul hH_TN hC_TN.transpose
  have hprod_eval : ∀ (i j : Fin M), (H * Cᵀ) i j = newtonBasis (revAlpha m s) j.val (i.val : ℝ) := by
    intro i j
    rw [Matrix.mul_apply]
    have hsum :
        (∑ r : Fin M, H i r * Cᵀ r j) =
          ∑ r ∈ Finset.range (j.val + 1),
            newtonChange (revAlpha m s) (fun u => (u : ℝ)) j.val r *
              newtonBasis (fun u => (u : ℝ)) r (i.val : ℝ) := by
      change (∑ r : Fin M,
          newtonBasis (fun u => (u : ℝ)) r.val (i.val : ℝ) *
            newtonChange (revAlpha m s) (fun u => (u : ℝ)) j.val r.val) = _
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        newtonBasis (fun u => (u : ℝ)) r (i.val : ℝ) *
          newtonChange (revAlpha m s) (fun u => (u : ℝ)) j.val r)]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j.val + 1 ≤ M))]
      · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      · intro r _ hnot
        have hgt : j.val < r := by
          have : ¬ r < j.val + 1 := fun h => hnot (Finset.mem_range.mpr h)
          omega
        rw [newtonChange_eq_zero_of_lt _ _ hgt, mul_zero]
    rw [hsum, sum_newtonChange_mul_newtonBasis]
  let rowMap : Fin N → Fin M := fun n => ⟨n.val, by omega⟩
  let colMap : Fin N → Fin M := fun k => ⟨2 * k.val, by omega⟩
  have hrow_mono : StrictMono rowMap := fun a b hab => hab
  have hcol_mono : StrictMono colMap := fun a b hab => by
    change 2 * a.val < 2 * b.val
    omega
  have hsub_TN : ((H * Cᵀ).submatrix rowMap colMap).IsTotallyNonneg :=
    hprod_TN.submatrix hrow_mono hcol_mono
  exact isTotallyNonneg_of_row_col_scale hsub_TN
    (r := fun _ : Fin N => (1 : ℝ))
    (c := fun k : Fin N => (m : ℝ) ^ k.val / ((k.val.factorial : ℝ) ^ 2))
    (fun _ => zero_le_one)
    (fun k => by positivity)
    (fun n k => by
      change (Nat.choose n.val k.val : ℝ) * (Nat.choose (m * (n.val + s)) k.val : ℝ) =
        1 * (H * Cᵀ) (rowMap n) (colMap k) * ((m : ℝ) ^ k.val / ((k.val.factorial : ℝ) ^ 2))
      rw [one_mul, hprod_eval]
      simp only [rowMap, colMap, newtonBasis_revAlpha_even, reversed_product_identity hm s n.val k.val]
      have hm_ne : (m : ℝ) ^ k.val ≠ 0 := by positivity
      have hfac_ne : (k.val.factorial : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hm_ne, hfac_ne])

/-- **Wang–Yang Conjecture 4.1 (Reversed Type B triangle)**: `[B(n, n - k)]` is totally
nonnegative for every integer `m ≥ 2`. -/
theorem matBRev_isTotallyNonneg {m : ℕ} (hm : 2 ≤ m) :
    (matBRev m).IsTotallyNonneg := by
  have heq : matBRev m =
      Matrix.of (fun n k => (Nat.choose n k : ℝ) * (Nat.choose (m * (n + 0)) k : ℝ)) := by
    ext n k
    simp [matBRev_eq]
  rw [heq]
  exact reversedUnified_isTotallyNonneg (by omega : 1 ≤ m) 0

/-- **Wang–Yang Conjecture 4.1 (Reversed Type A triangle)**: `[A(n, n - k)]` is totally
nonnegative for every integer `m ≥ 2`. -/
theorem matARev_isTotallyNonneg {m : ℕ} (hm : 2 ≤ m) :
    (matARev m).IsTotallyNonneg := by
  exact isTotallyNonneg_of_row_col_scale (reversedUnified_isTotallyNonneg (by omega : 1 ≤ m) 1)
    (r := fun _ => (1 : ℝ))
    (c := fun k => (((k + 1 : ℕ) : ℝ))⁻¹)
    (fun _ => zero_le_one)
    (fun k => by positivity)
    (fun n k => by
      rw [matARev_eq]
      simp only [Matrix.of_apply]
      ring)

end ReversedTriangles

/-! ### Combined statement of Wang–Yang Conjecture 4.1 -/

/-- **Wang–Yang Conjecture 4.1**: for every integer `m ≥ 2`, the four Fuss–Narayana triangles
`A(n, k)`, `B(n, k)`, `A(n, n - k)`, `B(n, n - k)` are totally nonnegative and the two
Fuss–Narayana squares `A(n + k, k)`, `B(n + k, k)` are strictly totally positive. -/
theorem wang_yang_fuss_narayana_conjecture {m : ℕ} (hm : 2 ≤ m) :
    (matB m).IsTotallyNonneg ∧
    (matA m).IsTotallyNonneg ∧
    (matBRev m).IsTotallyNonneg ∧
    (matARev m).IsTotallyNonneg ∧
    IsStrictlyTotallyPos (matBSquare m) ∧
    IsStrictlyTotallyPos (matASquare m) :=
  ⟨matB_isTotallyNonneg hm,
   matA_isTotallyNonneg hm,
   matBRev_isTotallyNonneg hm,
   matARev_isTotallyNonneg hm,
   matBSquare_isStrictlyTotallyPos hm,
   matASquare_isStrictlyTotallyPos hm⟩

end Conjectures.WangYangFussNarayana
end

open Prove2MeFussNarayana

open scoped BigOperators

theorem solution {m : ℕ} (hm : 2 ≤ m) :
    TotallyNonnegative (matB m) ∧
    TotallyNonnegative (matA m) ∧
    TotallyNonnegative (matBRev m) ∧
    TotallyNonnegative (matARev m) ∧
    IsStrictlyTotallyPos (matBSquare m) ∧
    IsStrictlyTotallyPos (matASquare m) :=
  Conjectures.WangYangFussNarayana.wang_yang_fuss_narayana_conjecture hm
