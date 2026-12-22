import Mathlib
import Definitions.Def_CaioloFerroniHosterRankFive
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/CaioloFerroniHoster{Arithmetic,FlagPolynomialsBasic,FlagPolynomials,
Certificate,Matroid,Subspaces,Flags,Graphs,}.lean, curated by OpenAI Codex and Cinna Davis
(discovery and attribution: issue #111; Lean replay review: issue #560). The construction method
is credited to Bérczi, Coron, Eur and Li; the conjecture is Conjecture 7.3 of Caiolo, Ferroni and
Hoster. The final step follows the repository's replay in integrations/prove2me/check_pilot_proof.py. Used under the MIT License:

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

Changes for Prove2Me: the nine modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); the source namespace `CaioloFerroniHoster` renamed to
`CFHSource`, because the platform's definition file uses the namespace `CaioloFerroniHoster` for
its own copies of the same definitions; and the final theorem `solution`, which applies
`CFHSource.counterexample_family` (the platform's definitions unfold to the same terms as the
original ones). The `universe u` declaration of the Subspaces module is moved to the top level, since the
merged sections are scoped and the Flags module also uses `u`. The four `decide +kernel` checks
are unchanged.
-/

universe u

-- ===== from lean/Conjectures/CaioloFerroniHosterArithmetic.lean =====
section
/-!
# Arithmetic for the Caiolo–Ferroni–Hoster counterexample

Ranks in a flag are listed from largest to smallest. The polynomial formulas
use the right-hand recurrences of CFH Propositions 4.6 and 4.7.
-/

namespace CFHSource

open Finset
open scoped BigOperators

/-- Gaussian binomial recurrence, with values in the coefficient ring. -/
def gaussian {A : Type*} [Semiring A] (q : A) : ℕ → ℕ → A
  | 0, i => if i = 0 then 1 else 0
  | _ + 1, 0 => 1
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

/-- Flag count in a product of a subspace lattice and a Boolean lattice. -/
def productFlag {A : Type*} [Semiring A] (q : A) (d t : ℕ) : List ℕ → A
  | [] => 1
  | r :: tail =>
    ∑ i ∈ range (r + 1),
      gaussian q d i * (Nat.choose t (r - i) : A) * productFlag q i (r - i) tail

/-- The falling-factorial polynomial `choose (q^4) i`. -/
def auxChoose {A : Type*} [Field A] (q : A) (i : ℕ) : A :=
  (∏ j ∈ range i, (q ^ 4 - (j : A))) / (i.factorial : A)

/-- Rank-flag counts predicted by the coalescence construction. -/
def coalescedFlag {A : Type*} [Field A] (q : A) : List ℕ → A
  | [] => 1
  | r :: tail =>
    if r = 4 then
      (gaussian q 8 4 - q ^ 16) * productFlag q 4 0 tail +
      q ^ 16 * productFlag q 4 1 tail +
      (gaussian q 8 3 * q ^ 4 - q ^ 16 * gaussian q 4 3) * productFlag q 3 1 tail +
      ∑ j ∈ range 3, gaussian q 8 (2 - j) * auxChoose q (j + 2) *
        productFlag q (2 - j) (j + 2) tail
    else
      ∑ i ∈ range (r + 1),
        gaussian q 8 i * auxChoose q (r - i) * productFlag q i (r - i) tail

/-- Every sublist of a rank list, paired with its inclusion–exclusion sign. -/
def signedSublists : List ℕ → List (List ℕ × ℤ)
  | [] => [([], 1)]
  | r :: tail =>
    (signedSublists tail).map (fun (s, sign) => (r :: s, sign)) ++
    (signedSublists tail).map (fun (s, sign) => (s, -sign))

def beta {A : Type*} [Ring A] (flag : List ℕ → A) (s : List ℕ) : A :=
  ((signedSublists s).map (fun (t, sign) => (sign : A) * flag t)).sum

def gammaZero {A : Type*} [Ring A] (flag : List ℕ → A) : A :=
  beta flag [4, 3, 2, 1]

def gammaOne {A : Type*} [Ring A] (flag : List ℕ → A) : A :=
  beta flag [4, 3, 2] + beta flag [4, 3, 1] + beta flag [4, 2, 1]

def gammaTwo {A : Type*} [Ring A] (flag : List ℕ → A) : A :=
  beta flag [4, 2]

def gammaOneAug {A : Type*} [Ring A] (flag : List ℕ → A) : A :=
  gammaOne flag + beta flag [3, 2, 1]

def gammaTwoAug {A : Type*} [Ring A] (flag : List ℕ → A) : A :=
  gammaTwo flag + beta flag [3, 2] + beta flag [3, 1]

/-- All possible internal rank lists between the endpoints of a rank-five lattice. -/
def ranks : List (List ℕ) :=
  (signedSublists [4, 3, 2, 1]).map Prod.fst

/-- Factor in the dual right augmented recursion across a positive rank gap. -/
def augmentedFactor {A : Type*} [CommRing A] (x : A) (gap : ℕ) : A :=
  -(-1 : A) ^ gap * ∑ j ∈ range (gap + 1), x ^ j

/-- Product of augmented recursion factors down a strict chain. -/
def augmentedWeight {A : Type*} [CommRing A] (x : A) (top : ℕ) : List ℕ → A
  | [] => augmentedFactor x top
  | r :: tail => augmentedFactor x (top - r) * augmentedWeight x r tail

/-- Prop. 4.7, after expansion of Prop. 4.6 on the intervals below the last step.
Combining the two possible contributions to the last step replaces its length
`gap + 1` geometric sum by the length `gap` sum. -/
def chowWeight {A : Type*} [CommRing A] (x : A) (top : ℕ) : List ℕ → A
  | [] => -(-1 : A) ^ top * ∑ j ∈ range top, x ^ j
  | r :: tail => (-(-1 : A) ^ (top - r) * ∑ j ∈ range (top - r), x ^ j) *
      augmentedWeight x r tail

def dualChow {A : Type*} [CommRing A] (flag : List ℕ → A) (x : A) : A :=
  (ranks.map (fun s => flag s * chowWeight x 5 s)).sum

def dualRightAugmented {A : Type*} [CommRing A] (flag : List ℕ → A) (x : A) : A :=
  (ranks.map (fun s => flag s * augmentedWeight x 5 s)).sum

theorem dualChow_gamma {A : Type*} [CommRing A] (flag : List ℕ → A) (x : A) :
    dualChow flag x =
      gammaZero flag * (1 + x) ^ 4 + gammaOne flag * x * (1 + x) ^ 2 +
        gammaTwo flag * x ^ 2 := by
  simp [dualChow, ranks, chowWeight, augmentedWeight, augmentedFactor, gammaZero, gammaOne,
    gammaTwo, beta, signedSublists, Finset.sum_range_succ]
  ring

theorem dualRightAugmented_gamma {A : Type*} [CommRing A] (flag : List ℕ → A) (x : A) :
    dualRightAugmented flag x = (1 + x) *
      (gammaZero flag * (1 + x) ^ 4 + gammaOneAug flag * x * (1 + x) ^ 2 +
        gammaTwoAug flag * x ^ 2) := by
  simp [dualRightAugmented, ranks, augmentedWeight, augmentedFactor, gammaZero, gammaOne,
    gammaTwo, gammaOneAug, gammaTwoAug, beta, signedSublists, Finset.sum_range_succ]
  ring


end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterFlagPolynomialsBasic.lean =====
section
/-! Rank-selected flag formulas used by the exact discriminant certificate. -/

namespace CFHSource

open Finset
open scoped BigOperators

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem gaussian_zero {A : Type*} [Semiring A] (q : A) {d i : ℕ} (h : d < i) :
    gaussian q d i = 0 := by
  induction d generalizing i with
  | zero =>
    have hi : i ≠ 0 := by omega
    simp [gaussian, hi]
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp [gaussian, ih (i := i) (by omega), ih (i := i + 1) (by omega)]

def productFlagPruned (q : ℝ) (d t : ℕ) : List ℕ → ℝ
  | [] => 1
  | r :: s => ∑ i ∈ range (r + 1), if i ≤ d ∧ r - i ≤ t then
    gaussian q d i * (Nat.choose t (r - i) : ℝ) * productFlagPruned q i (r - i) s else 0

theorem productFlag_prune (q : ℝ) (d t : ℕ) (s : List ℕ) :
    productFlag q d t s = productFlagPruned q d t s := by
  induction s generalizing d t with
  | nil => rfl
  | cons r s ih =>
    rw [productFlag, productFlagPruned]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hd : i ≤ d
    · by_cases ht : r - i ≤ t
      · simp [hd, ht, ih]
      · simp [ht, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)]
    · simp [hd, gaussian_zero q (Nat.lt_of_not_ge hd)]

theorem flagPolynomialEmpty (q : ℝ) : coalescedFlag q [] = 1 := rfl

@[local simp] theorem gaussian_4_0 (q : ℝ) : gaussian q 4 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_3_0 (q : ℝ) : gaussian q 3 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_2_0 (q : ℝ) : gaussian q 2 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_1_0 (q : ℝ) : gaussian q 1 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_0_0 (q : ℝ) : gaussian q 0 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_0_1 (q : ℝ) : gaussian q 0 1 = 0 := by
  exact gaussian_zero q (by decide)

@[local simp] theorem gaussian_1_1 (q : ℝ) : gaussian q 1 1 = 1 * q ^ 0 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_2_1 (q : ℝ) : gaussian q 2 1 = 1 * q ^ 0 + 1 * q ^ 1 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_3_1 (q : ℝ) : gaussian q 3 1 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_4_1 (q : ℝ) : gaussian q 4 1 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^ 3 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_5_1 (q : ℝ) : gaussian q 5 1 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^
    3 + 1 * q ^ 4 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_1_2 (q : ℝ) : gaussian q 1 2 = 0 := by
  exact gaussian_zero q (by decide)

@[local simp] theorem gaussian_2_2 (q : ℝ) : gaussian q 2 2 = 1 * q ^ 0 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_3_2 (q : ℝ) : gaussian q 3 2 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_4_2 (q : ℝ) : gaussian q 4 2 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 1 * q ^
    3 + 1 * q ^ 4 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_5_2 (q : ℝ) : gaussian q 5 2 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^
    3 + 2 * q ^ 4 + 1 * q ^ 5 + 1 * q ^ 6 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_6_2 (q : ℝ) : gaussian q 6 2 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^
    3 + 3 * q ^ 4 + 2 * q ^ 5 + 2 * q ^ 6 + 1 * q ^ 7 + 1 * q ^ 8 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_2_3 (q : ℝ) : gaussian q 2 3 = 0 := by
  exact gaussian_zero q (by decide)

@[local simp] theorem gaussian_3_3 (q : ℝ) : gaussian q 3 3 = 1 * q ^ 0 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_4_3 (q : ℝ) : gaussian q 4 3 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^ 3 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_5_3 (q : ℝ) : gaussian q 5 3 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^
    3 + 2 * q ^ 4 + 1 * q ^ 5 + 1 * q ^ 6 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_6_3 (q : ℝ) : gaussian q 6 3 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^
    3 + 3 * q ^ 4 + 3 * q ^ 5 + 3 * q ^ 6 + 2 * q ^ 7 + 1 * q ^ 8 + 1 * q ^ 9 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_7_3 (q : ℝ) : gaussian q 7 3 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^
    3 + 4 * q ^ 4 + 4 * q ^ 5 + 5 * q ^ 6 + 4 * q ^ 7 + 4 * q ^ 8 + 3 * q ^ 9 + 2 * q ^ 10 + 1 * q ^ 11 +
    1 * q ^ 12 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_3_4 (q : ℝ) : gaussian q 3 4 = 0 := by
  exact gaussian_zero q (by decide)

@[local simp] theorem gaussian_4_4 (q : ℝ) : gaussian q 4 4 = 1 * q ^ 0 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_5_4 (q : ℝ) : gaussian q 5 4 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^
    3 + 1 * q ^ 4 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_6_4 (q : ℝ) : gaussian q 6 4 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^
    3 + 3 * q ^ 4 + 2 * q ^ 5 + 2 * q ^ 6 + 1 * q ^ 7 + 1 * q ^ 8 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_7_4 (q : ℝ) : gaussian q 7 4 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^
    3 + 4 * q ^ 4 + 4 * q ^ 5 + 5 * q ^ 6 + 4 * q ^ 7 + 4 * q ^ 8 + 3 * q ^ 9 + 2 * q ^ 10 + 1 * q ^ 11 +
    1 * q ^ 12 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_8_4 (q : ℝ) : gaussian q 8 4 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^
    3 + 5 * q ^ 4 + 5 * q ^ 5 + 7 * q ^ 6 + 7 * q ^ 7 + 8 * q ^ 8 + 7 * q ^ 9 + 7 * q ^ 10 + 5 * q ^ 11 +
    5 * q ^ 12 + 3 * q ^ 13 + 2 * q ^ 14 + 1 * q ^ 15 + 1 * q ^ 16 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_5_0 (q : ℝ) : gaussian q 5 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_6_1 (q : ℝ) : gaussian q 6 1 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^
    3 + 1 * q ^ 4 + 1 * q ^ 5 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_7_2 (q : ℝ) : gaussian q 7 2 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^
    3 + 3 * q ^ 4 + 3 * q ^ 5 + 3 * q ^ 6 + 2 * q ^ 7 + 2 * q ^ 8 + 1 * q ^ 9 + 1 * q ^ 10 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_8_3 (q : ℝ) : gaussian q 8 3 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^
    3 + 4 * q ^ 4 + 5 * q ^ 5 + 6 * q ^ 6 + 6 * q ^ 7 + 6 * q ^ 8 + 6 * q ^ 9 + 5 * q ^ 10 + 4 * q ^ 11 +
    3 * q ^ 12 + 2 * q ^ 13 + 1 * q ^ 14 + 1 * q ^ 15 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_6_0 (q : ℝ) : gaussian q 6 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_7_1 (q : ℝ) : gaussian q 7 1 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^
    3 + 1 * q ^ 4 + 1 * q ^ 5 + 1 * q ^ 6 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_8_2 (q : ℝ) : gaussian q 8 2 = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^
    3 + 3 * q ^ 4 + 3 * q ^ 5 + 4 * q ^ 6 + 3 * q ^ 7 + 3 * q ^ 8 + 2 * q ^ 9 + 2 * q ^ 10 + 1 * q ^ 11 +
    1 * q ^ 12 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_7_0 (q : ℝ) : gaussian q 7 0 = 1 * q ^ 0 := by
  simp [gaussian]

@[local simp] theorem gaussian_8_1 (q : ℝ) : gaussian q 8 1 = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^
    3 + 1 * q ^ 4 + 1 * q ^ 5 + 1 * q ^ 6 + 1 * q ^ 7 := by
  rw [gaussian]
  first | simp; done | simp; ring

@[local simp] theorem gaussian_8_0 (q : ℝ) : gaussian q 8 0 = 1 * q ^ 0 := by
  simp [gaussian]

theorem flagPolynomial4 (q : ℝ) : coalescedFlag q [4] = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^ 3 +
    (67 / 12) * q ^ 4 + (35 / 6) * q ^ 5 + (25 / 3) * q ^ 6 + (28 / 3) * q ^ 7 + (271 / 24) * q ^ 8 + (65
    / 6) * q ^ 9 + (71 / 6) * q ^ 10 + (31 / 3) * q ^ 11 + (125 / 12) * q ^ 12 + (55 / 6) * q ^ 13 + (23 /
    3) * q ^ 14 + (17 / 3) * q ^ 15 + (101 / 24) * q ^ 16 + (13 / 6) * q ^ 17 + (7 / 6) * q ^ 18 + (2 / 3)
    * q ^ 19 + (1 / 2) * q ^ 20 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial3 (q : ℝ) : coalescedFlag q [3] = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 3 * q ^ 3 +
    (29 / 6) * q ^ 4 + (11 / 2) * q ^ 5 + (15 / 2) * q ^ 6 + (15 / 2) * q ^ 7 + (17 / 2) * q ^ 8 + 9 * q ^
    9 + 9 * q ^ 10 + 7 * q ^ 11 + (20 / 3) * q ^ 12 + (9 / 2) * q ^ 13 + (7 / 2) * q ^ 14 + (5 / 2) * q ^
    15 + 1 * q ^ 16 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial2 (q : ℝ) : coalescedFlag q [2] = 1 * q ^ 0 + 1 * q ^ 1 + 2 * q ^ 2 + 2 * q ^ 3 + (7
    / 2) * q ^ 4 + 4 * q ^ 5 + 5 * q ^ 6 + 4 * q ^ 7 + (9 / 2) * q ^ 8 + 3 * q ^ 9 + 3 * q ^ 10 + 2 * q ^
    11 + 1 * q ^ 12 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial1 (q : ℝ) : coalescedFlag q [1] = 1 * q ^ 0 + 1 * q ^ 1 + 1 * q ^ 2 + 1 * q ^ 3 + 2
    * q ^ 4 + 1 * q ^ 5 + 1 * q ^ 6 + 1 * q ^ 7 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_0_3 (q : ℝ) : productFlagPruned q 4 0 [3] = 1 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_1_3 (q : ℝ) : productFlagPruned q 4 1 [3] = 2 * q ^ 0 + 2 * q ^ 1 + 3
    * q ^ 2 + 2 * q ^ 3 + 1 * q ^ 4 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_1_3 (q : ℝ) : productFlagPruned q 3 1 [3] = 2 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_2_3 (q : ℝ) : productFlagPruned q 2 2 [3] = 3 * q ^ 0 + 1 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_3_3 (q : ℝ) : productFlagPruned q 1 3 [3] = 4 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_4_3 (q : ℝ) : productFlagPruned q 0 4 [3] = 4 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial43 (q : ℝ) : coalescedFlag q [4, 3] = 1 * q ^ 0 + 2 * q ^ 1 + 4 * q ^ 2 + 7 * q ^ 3
    + (71 / 6) * q ^ 4 + (52 / 3) * q ^ 5 + (143 / 6) * q ^ 6 + (91 / 3) * q ^ 7 + (223 / 6) * q ^ 8 +
    (124 / 3) * q ^ 9 + (136 / 3) * q ^ 10 + (281 / 6) * q ^ 11 + (271 / 6) * q ^ 12 + (265 / 6) * q ^ 13
    + (235 / 6) * q ^ 14 + (98 / 3) * q ^ 15 + (155 / 6) * q ^ 16 + (53 / 3) * q ^ 17 + (35 / 3) * q ^ 18
    + (37 / 6) * q ^ 19 + 3 * q ^ 20 + (1 / 2) * q ^ 21 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_0_2 (q : ℝ) : productFlagPruned q 4 0 [2] = 1 * q ^ 0 + 1 * q ^ 1 + 2
    * q ^ 2 + 1 * q ^ 3 + 1 * q ^ 4 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_1_2 (q : ℝ) : productFlagPruned q 4 1 [2] = 2 * q ^ 0 + 2 * q ^ 1 + 3
    * q ^ 2 + 2 * q ^ 3 + 1 * q ^ 4 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_1_2 (q : ℝ) : productFlagPruned q 3 1 [2] = 2 * q ^ 0 + 2 * q ^ 1 + 2
    * q ^ 2 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_2_2 (q : ℝ) : productFlagPruned q 2 2 [2] = 4 * q ^ 0 + 2 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_3_2 (q : ℝ) : productFlagPruned q 1 3 [2] = 6 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_4_2 (q : ℝ) : productFlagPruned q 0 4 [2] = 6 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial42 (q : ℝ) : coalescedFlag q [4, 2] = 1 * q ^ 0 + 2 * q ^ 1 + 5 * q ^ 2 + 8 * q ^ 3
    + (29 / 2) * q ^ 4 + 22 * q ^ 5 + 32 * q ^ 6 + 40 * q ^ 7 + (211 / 4) * q ^ 8 + 58 * q ^ 9 + 67 * q ^
    10 + 70 * q ^ 11 + (141 / 2) * q ^ 12 + 68 * q ^ 13 + 64 * q ^ 14 + 53 * q ^ 15 + (177 / 4) * q ^ 16 +
    30 * q ^ 17 + 19 * q ^ 18 + 10 * q ^ 19 + 4 * q ^ 20 + 1 * q ^ 21 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_0_1 (q : ℝ) : productFlagPruned q 4 0 [1] = 1 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_1_1 (q : ℝ) : productFlagPruned q 4 1 [1] = 2 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_1_1 (q : ℝ) : productFlagPruned q 3 1 [1] = 2 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_2_1 (q : ℝ) : productFlagPruned q 2 2 [1] = 3 * q ^ 0 + 1 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_3_1 (q : ℝ) : productFlagPruned q 1 3 [1] = 4 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_4_1 (q : ℝ) : productFlagPruned q 0 4 [1] = 4 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial41 (q : ℝ) : coalescedFlag q [4, 1] = 1 * q ^ 0 + 2 * q ^ 1 + 4 * q ^ 2 + 7 * q ^ 3
    + (71 / 6) * q ^ 4 + (52 / 3) * q ^ 5 + (143 / 6) * q ^ 6 + (91 / 3) * q ^ 7 + (223 / 6) * q ^ 8 +
    (124 / 3) * q ^ 9 + (136 / 3) * q ^ 10 + (281 / 6) * q ^ 11 + (271 / 6) * q ^ 12 + (265 / 6) * q ^ 13
    + (235 / 6) * q ^ 14 + (98 / 3) * q ^ 15 + (155 / 6) * q ^ 16 + (50 / 3) * q ^ 17 + (29 / 3) * q ^ 18
    + (31 / 6) * q ^ 19 + 2 * q ^ 20 + (1 / 2) * q ^ 21 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_3_2 (q : ℝ) : productFlagPruned q 0 3 [2] = 3 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_2_2 (q : ℝ) : productFlagPruned q 1 2 [2] = 3 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_1_2 (q : ℝ) : productFlagPruned q 2 1 [2] = 2 * q ^ 0 + 1 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_0_2 (q : ℝ) : productFlagPruned q 3 0 [2] = 1 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial32 (q : ℝ) : coalescedFlag q [3, 2] = 1 * q ^ 0 + 2 * q ^ 1 + 4 * q ^ 2 + 6 * q ^ 3
    + (21 / 2) * q ^ 4 + (27 / 2) * q ^ 5 + (37 / 2) * q ^ 6 + (43 / 2) * q ^ 7 + (49 / 2) * q ^ 8 + 27 *
    q ^ 9 + 28 * q ^ 10 + 25 * q ^ 11 + 23 * q ^ 12 + (35 / 2) * q ^ 13 + (27 / 2) * q ^ 14 + (19 / 2) * q
    ^ 15 + 5 * q ^ 16 + 2 * q ^ 17 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_3_1 (q : ℝ) : productFlagPruned q 0 3 [1] = 3 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_2_1 (q : ℝ) : productFlagPruned q 1 2 [1] = 3 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_1_1 (q : ℝ) : productFlagPruned q 2 1 [1] = 2 * q ^ 0 + 1 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_0_1 (q : ℝ) : productFlagPruned q 3 0 [1] = 1 * q ^ 0 + 1 * q ^ 1 + 1
    * q ^ 2 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial31 (q : ℝ) : coalescedFlag q [3, 1] = 1 * q ^ 0 + 2 * q ^ 1 + 4 * q ^ 2 + 6 * q ^ 3
    + (21 / 2) * q ^ 4 + (27 / 2) * q ^ 5 + (37 / 2) * q ^ 6 + (43 / 2) * q ^ 7 + (49 / 2) * q ^ 8 + 27 *
    q ^ 9 + 28 * q ^ 10 + 25 * q ^ 11 + 23 * q ^ 12 + (35 / 2) * q ^ 13 + (27 / 2) * q ^ 14 + (19 / 2) * q
    ^ 15 + 5 * q ^ 16 + 2 * q ^ 17 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_2_1 (q : ℝ) : productFlagPruned q 0 2 [1] = 2 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_1_1 (q : ℝ) : productFlagPruned q 1 1 [1] = 2 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_0_1 (q : ℝ) : productFlagPruned q 2 0 [1] = 1 * q ^ 0 + 1 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial21 (q : ℝ) : coalescedFlag q [2, 1] = 1 * q ^ 0 + 2 * q ^ 1 + 3 * q ^ 2 + 4 * q ^ 3
    + 6 * q ^ 4 + 8 * q ^ 5 + 9 * q ^ 6 + 9 * q ^ 7 + 9 * q ^ 8 + 7 * q ^ 9 + 6 * q ^ 10 + 5 * q ^ 11 + 2
    * q ^ 12 + 1 * q ^ 13 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_0_32 (q : ℝ) : productFlagPruned q 4 0 [3, 2] = 1 * q ^ 0 + 2 * q ^ 1
    + 3 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + 1 * q ^ 5 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_1_32 (q : ℝ) : productFlagPruned q 4 1 [3, 2] = 3 * q ^ 0 + 5 * q ^ 1
    + 8 * q ^ 2 + 7 * q ^ 3 + 5 * q ^ 4 + 2 * q ^ 5 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_1_32 (q : ℝ) : productFlagPruned q 3 1 [3, 2] = 3 * q ^ 0 + 4 * q ^ 1
    + 4 * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_2_32 (q : ℝ) : productFlagPruned q 2 2 [3, 2] = 7 * q ^ 0 + 5 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_3_32 (q : ℝ) : productFlagPruned q 1 3 [3, 2] = 12 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_4_32 (q : ℝ) : productFlagPruned q 0 4 [3, 2] = 12 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial432 (q : ℝ) : coalescedFlag q [4, 3, 2] = 1 * q ^ 0 + 3 * q ^ 1 + 7 * q ^ 2 + 13 * q
    ^ 3 + (45 / 2) * q ^ 4 + 38 * q ^ 5 + (109 / 2) * q ^ 6 + 73 * q ^ 7 + (191 / 2) * q ^ 8 + 111 * q ^ 9
    + 128 * q ^ 10 + (281 / 2) * q ^ 11 + (283 / 2) * q ^ 12 + (285 / 2) * q ^ 13 + (267 / 2) * q ^ 14 +
    116 * q ^ 15 + (195 / 2) * q ^ 16 + 71 * q ^ 17 + 48 * q ^ 18 + (55 / 2) * q ^ 19 + 13 * q ^ 20 + (9 /
    2) * q ^ 21 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_0_31 (q : ℝ) : productFlagPruned q 4 0 [3, 1] = 1 * q ^ 0 + 2 * q ^ 1
    + 3 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + 1 * q ^ 5 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_1_31 (q : ℝ) : productFlagPruned q 4 1 [3, 1] = 3 * q ^ 0 + 5 * q ^ 1
    + 8 * q ^ 2 + 7 * q ^ 3 + 5 * q ^ 4 + 2 * q ^ 5 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_3_1_31 (q : ℝ) : productFlagPruned q 3 1 [3, 1] = 3 * q ^ 0 + 4 * q ^ 1
    + 4 * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_2_2_31 (q : ℝ) : productFlagPruned q 2 2 [3, 1] = 7 * q ^ 0 + 5 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_1_3_31 (q : ℝ) : productFlagPruned q 1 3 [3, 1] = 12 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_0_4_31 (q : ℝ) : productFlagPruned q 0 4 [3, 1] = 12 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial431 (q : ℝ) : coalescedFlag q [4, 3, 1] = 1 * q ^ 0 + 3 * q ^ 1 + 7 * q ^ 2 + 13 * q
    ^ 3 + (45 / 2) * q ^ 4 + 38 * q ^ 5 + (109 / 2) * q ^ 6 + 73 * q ^ 7 + (191 / 2) * q ^ 8 + 111 * q ^ 9
    + 128 * q ^ 10 + (281 / 2) * q ^ 11 + (283 / 2) * q ^ 12 + (285 / 2) * q ^ 13 + (267 / 2) * q ^ 14 +
    116 * q ^ 15 + (195 / 2) * q ^ 16 + 71 * q ^ 17 + 48 * q ^ 18 + (55 / 2) * q ^ 19 + 13 * q ^ 20 + (9 /
    2) * q ^ 21 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_0_21 (q : ℝ) : productFlagPruned q 4 0 [2, 1] = 1 * q ^ 0 + 2 * q ^ 1
    + 3 * q ^ 2 + 3 * q ^ 3 + 2 * q ^ 4 + 1 * q ^ 5 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] theorem productFlags_4_1_21 (q : ℝ) : productFlagPruned q 4 1 [2, 1] = 3 * q ^ 0 + 4 * q ^ 1
    + 5 * q ^ 2 + 5 * q ^ 3 + 2 * q ^ 4 + 1 * q ^ 5 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterFlagPolynomials.lean =====
section
/-! Flag polynomial evaluations with three or four selected ranks. -/

namespace CFHSource

open Finset
open scoped BigOperators

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local simp]
  gaussian_4_0 gaussian_3_0 gaussian_2_0 gaussian_1_0 gaussian_0_0 gaussian_0_1
  gaussian_1_1 gaussian_2_1 gaussian_3_1 gaussian_4_1 gaussian_5_1 gaussian_1_2
  gaussian_2_2 gaussian_3_2 gaussian_4_2 gaussian_5_2 gaussian_6_2 gaussian_2_3
  gaussian_3_3 gaussian_4_3 gaussian_5_3 gaussian_6_3 gaussian_7_3 gaussian_3_4
  gaussian_4_4 gaussian_5_4 gaussian_6_4 gaussian_7_4 gaussian_8_4 gaussian_5_0
  gaussian_6_1 gaussian_7_2 gaussian_8_3 gaussian_6_0 gaussian_7_1 gaussian_8_2
  gaussian_7_0 gaussian_8_1 gaussian_8_0 productFlags_4_0_3 productFlags_4_1_3 productFlags_3_1_3
  productFlags_2_2_3 productFlags_1_3_3 productFlags_0_4_3 productFlags_4_0_2 productFlags_4_1_2 productFlags_3_1_2
  productFlags_2_2_2 productFlags_1_3_2 productFlags_0_4_2 productFlags_4_0_1 productFlags_4_1_1 productFlags_3_1_1
  productFlags_2_2_1 productFlags_1_3_1 productFlags_0_4_1 productFlags_0_3_2 productFlags_1_2_2 productFlags_2_1_2
  productFlags_3_0_2 productFlags_0_3_1 productFlags_1_2_1 productFlags_2_1_1 productFlags_3_0_1 productFlags_0_2_1
  productFlags_1_1_1 productFlags_2_0_1 productFlags_4_0_32 productFlags_4_1_32 productFlags_3_1_32
    productFlags_2_2_32
  productFlags_1_3_32 productFlags_0_4_32 productFlags_4_0_31 productFlags_4_1_31 productFlags_3_1_31
    productFlags_2_2_31
  productFlags_1_3_31 productFlags_0_4_31 productFlags_4_0_21 productFlags_4_1_21

@[local simp] private theorem productFlags_3_1_21 (q : ℝ) : productFlagPruned q 3 1 [2, 1] = 3 * q ^ 0 + 4
    * q ^ 1 + 4 * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_2_2_21 (q : ℝ) : productFlagPruned q 2 2 [2, 1] = 7 * q ^ 0 + 5
    * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_1_3_21 (q : ℝ) : productFlagPruned q 1 3 [2, 1] = 12 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_0_4_21 (q : ℝ) : productFlagPruned q 0 4 [2, 1] = 12 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial421 (q : ℝ) : coalescedFlag q [4, 2, 1] = 1 * q ^ 0 + 3 * q ^ 1 + 7 * q ^ 2 + 13 * q
    ^ 3 + (45 / 2) * q ^ 4 + 38 * q ^ 5 + (109 / 2) * q ^ 6 + 73 * q ^ 7 + (191 / 2) * q ^ 8 + 111 * q ^ 9
    + 128 * q ^ 10 + (281 / 2) * q ^ 11 + (283 / 2) * q ^ 12 + (285 / 2) * q ^ 13 + (267 / 2) * q ^ 14 +
    116 * q ^ 15 + (195 / 2) * q ^ 16 + 70 * q ^ 17 + 45 * q ^ 18 + (51 / 2) * q ^ 19 + 10 * q ^ 20 + (7 /
    2) * q ^ 21 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_0_3_21 (q : ℝ) : productFlagPruned q 0 3 [2, 1] = 6 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_1_2_21 (q : ℝ) : productFlagPruned q 1 2 [2, 1] = 6 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_2_1_21 (q : ℝ) : productFlagPruned q 2 1 [2, 1] = 3 * q ^ 0 + 3
    * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_3_0_21 (q : ℝ) : productFlagPruned q 3 0 [2, 1] = 1 * q ^ 0 + 2
    * q ^ 1 + 2 * q ^ 2 + 1 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial321 (q : ℝ) : coalescedFlag q [3, 2, 1] = 1 * q ^ 0 + 3 * q ^ 1 + 6 * q ^ 2 + 10 * q
    ^ 3 + 17 * q ^ 4 + 24 * q ^ 5 + 33 * q ^ 6 + 41 * q ^ 7 + 47 * q ^ 8 + 54 * q ^ 9 + 56 * q ^ 10 + 53 *
    q ^ 11 + 49 * q ^ 12 + 39 * q ^ 13 + 30 * q ^ 14 + 22 * q ^ 15 + 12 * q ^ 16 + 6 * q ^ 17 + 1 * q ^ 18
    := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_4_0_321 (q : ℝ) : productFlagPruned q 4 0 [3, 2, 1] = 1 * q ^ 0
    + 3 * q ^ 1 + 5 * q ^ 2 + 6 * q ^ 3 + 5 * q ^ 4 + 3 * q ^ 5 + 1 * q ^ 6 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_4_1_321 (q : ℝ) : productFlagPruned q 4 1 [3, 2, 1] = 4 * q ^ 0
    + 9 * q ^ 1 + 14 * q ^ 2 + 15 * q ^ 3 + 11 * q ^ 4 + 6 * q ^ 5 + 1 * q ^ 6 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_3_1_321 (q : ℝ) : productFlagPruned q 3 1 [3, 2, 1] = 4 * q ^ 0
    + 8 * q ^ 1 + 8 * q ^ 2 + 4 * q ^ 3 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_2_2_321 (q : ℝ) : productFlagPruned q 2 2 [3, 2, 1] = 12 * q ^
    0 + 12 * q ^ 1 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_1_3_321 (q : ℝ) : productFlagPruned q 1 3 [3, 2, 1] = 24 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

@[local simp] private theorem productFlags_0_4_321 (q : ℝ) : productFlagPruned q 0 4 [3, 2, 1] = 24 * q ^ 0 := by
  rw [productFlagPruned]
  norm_num [Finset.sum_range_succ, Nat.choose, productFlagPruned.eq_1] <;> ring

theorem flagPolynomial4321 (q : ℝ) : coalescedFlag q [4, 3, 2, 1] = 1 * q ^ 0 + 4 * q ^ 1 + 10 * q ^ 2 +
    20 * q ^ 3 + 35 * q ^ 4 + 63 * q ^ 5 + 93 * q ^ 6 + 129 * q ^ 7 + 173 * q ^ 8 + 207 * q ^ 9 + 245 * q
    ^ 10 + 276 * q ^ 11 + 285 * q ^ 12 + 293 * q ^ 13 + 280 * q ^ 14 + 249 * q ^ 15 + 215 * q ^ 16 + 161 *
    q ^ 17 + 112 * q ^ 18 + 67 * q ^ 19 + 32 * q ^ 20 + 13 * q ^ 21 + 1 * q ^ 22 := by
  rw [coalescedFlag]
  simp only [productFlag_prune]
  norm_num [Finset.sum_range_succ, auxChoose, Finset.prod_range_succ, productFlagPruned.eq_1] <;> ring

end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterCertificate.lean =====
section
/-! Exact coefficient certificates for the full range of the counterexample. -/

namespace CFHSource

open Finset
open scoped BigOperators

set_option linter.unusedSimpArgs false

private def horner (s : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + s * horner s cs

private theorem horner_nonneg {s : ℝ} (hs : 0 ≤ s) {cs : List ℚ}
    (hc : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ horner s cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    exact add_nonneg (by exact_mod_cast hc c (by simp))
      (mul_nonneg hs (ih fun d hd => hc d (List.mem_cons_of_mem _ hd)))

private theorem horner_pos {s : ℝ} (hs : 0 ≤ s) {c : ℚ} {cs : List ℚ}
    (hc : 0 < c) (hcs : ∀ d ∈ cs, 0 ≤ d) : 0 < horner s (c :: cs) :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast hc) (mul_nonneg hs (horner_nonneg hs hcs))

private def allNonneg (cs : List ℚ) : Bool :=
  cs.all (fun c => decide (0 ≤ c))

private theorem horner_pos_of_check {s : ℝ} (hs : 0 ≤ s) {cs : List ℚ}
    (h : (cs.head?.any fun c => decide (0 < c)) && allNonneg cs) : 0 < horner s cs := by
  cases cs with
  | nil => simp at h
  | cons c cs =>
    simp only [List.head?_cons, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact horner_pos hs h.1 fun d hd =>
      of_decide_eq_true (List.all_eq_true.mp h.2 d (List.mem_cons_of_mem _ hd))

private def g0Coeffs : List ℚ :=
  [1367432169863264385040621589, 1756970750216008289396160309, (2154920510017416552125846471 / 2),
    419535501859601903234590565, (465577778298510646104788065 / 4), (73423834057476003052825013 / 3),
    (24302828432962976793758269 / 6), 540792389903964943817209, (473844419245172318683273 / 8),
    (16146459327980125170154 / 3), 408728439651424174076, (78143123354005624468 / 3), (5579529638517449403
    / 4), (188054019289641199 / 3), (14125525080462599 / 6), (146713438001499 / 2), (15000508831547 / 8),
    (231994547245 / 6), 627541259, (46315693 / 6), 67656, (753 / 2), 1]

private def g1Coeffs : List ℚ :=
  [677031173160167651396287043, (2491120797985620458821596977 / 3), (969987378333396041585491787 / 2),
    179410511178962875621129006, (565897665010983177058164469 / 12), (28097637739182583932663940 / 3),
    (8753830942168232448045761 / 6), 182635960909072678061521, (149374672834114825152751 / 8),
    1575675721963306173058, 110469759666890432499, (38726316901744729939 / 6), (3771226464498440813 / 12),
    (38138665876923413 / 3), (2546930710916677 / 6), 11575725854897, (2029368263425 / 8), (26160757229 /
    6), 56625140, (3135209 / 6), 3054, (17 / 2)]

private def g2Coeffs : List ℚ :=
  [85823997163784007690567699, (314604943045103897253636895 / 3), (122043813666709320028185179 / 2),
    22489758976427604675083887, (70675745129548402589028065 / 12), (3496280543686613492509693 / 3),
    (1085293077047813835011645 / 6), 22560882083482775377137, (18385531634944261320373 / 8),
    (579729439781798499172 / 3), 13499800007567482064, (2357846229803337179 / 3), (457599961735233805 /
    12), (9222989808574237 / 6), (153442289627792 / 3), 1389942219036, (242833657943 / 8), (3119656703 /
    6), (13459015 / 2), (185668 / 3), (721 / 2), 1]

private def h1Coeffs : List ℚ :=
  [677047053626088109460305403, (2491170889149312771518448505 / 3), (970003959219814520196822679 / 2),
    179413094093366356241965432, (565904455020642563526511865 / 12), (28097915410083286112718484 / 3),
    (8753901237781213988149637 / 6), 182637134318299368697975, (149375426961681064503427 / 8),
    (4727045524900177160617 / 3), 110470081476503720976, (19363199476819382390 / 3), (3771232058064119215
    / 12), (38138703590874497 / 3), (2546932285085011 / 6), (23151459886669 / 2), (2029368621809 / 8),
    (26160759077 / 6), 56625141, (3135209 / 6), 3054, (17 / 2)]

private def h2Coeffs : List ℚ :=
  [85827739133054463066849240, 104872028042938821400283439, (122047282656520888788327309 / 2),
    22490265313286509373785947, (23558995598559326558774909 / 4), (3496327668921235721684605 / 3),
    (1085304084024062329936151 / 6), 22561050422567860364974, (18385629940344730177497 / 8),
    (579731592661619136011 / 3), 13499833536385614381, (2357849968265770139 / 3), (152533466147186435 /
    4), (9222994713932893 / 6), (153442330560962 / 3), 1389942378442, (242833667255 / 8), (3119656727 /
    6), (13459015 / 2), (185668 / 3), (721 / 2), 1]

private def discCoeffs : List ℚ :=
  [11062769241414341239970603495681493737981374532130995,
    52384613061462379622599730191498004304132831988224830,
    (849881645404681876009660185789216558400136222942779442 / 9),
    99473390777645609745976385128840829321835598749690015,
    (866125219154162630907411451022885432105787247957043515 / 12),
    (707359476711026252366235403477315248401572031766866479 / 18),
    (608791558555124286021348874314012465981332202257211319 / 36),
    (53586761383931736294731217516718110506019133279770202 / 9),
    (253117330150487571220815592467418604041495196681087447 / 144),
    (15950907204291697113984145871007194367932297979504323 / 36),
    (6962209473845055753351610729914698833374344293066229 / 72),
    (166233632914699523276186475623009490990741060913601 / 9),
    (149510974089773644410323723467486497632467064797985 / 48),
    (1401004607350066225123416030269799042684438751052 / 3),
    (4507538138060800549745406926701384203557408352001 / 72),
    (45234197319765372749734455275919511133782898815 / 6),
    (52392741957608131863293862120443143051888867899 / 64), (964828393950771827897049675534486603990075487
    / 12), (515524891428672378932238398623102732978922527 / 72),
    (41706433997052943486096565195526774424657729 / 72), (1534815322763030843817210234950801224623899 /
    36), (11430310983831545271542415323267301040797 / 4), 174523577285975377444021965680604427203,
    (116567686778109840869391748405433702923 / 12), (15764432398181791431830178525848382963 / 32),
    (181996979640465605794520287171655609 / 8), (3822406243478738676762260891948551 / 4),
    (328114444222171249909412954364470 / 9), (181546002229471813323053975005277 / 144),
    (2838082390840771708276551064157 / 72), (79971619329480337918768886035 / 72),
    (1011465292225582518671370287 / 36), (365723157274372315916713483 / 576), (917494047020241396542435 /
    72), (4058457879087361588997 / 18), (27880802405382444691 / 8), (1674681938256131027 / 36),
    (4226060105265401 / 8), (180112614546883 / 36), (115350744458 / 3), (460700877 / 2), (3027529 / 3),
    (11503 / 4), 4]

private def discAugCoeffs : List ℚ :=
  [11061733404916469626152098526056073213151599377977031,
    (157146723788713245753349602821023936105603298951011742 / 3),
    (849857832871206141033307418314882239450569547179877416 / 9),
    (298414424476824217202010263179754140792326213469378625 / 3),
    (866113069651253914227629736757572343869328793406104471 / 12),
    (707351986282586104349313045090898344109320776861374687 / 18),
    (608786573940506711673308094937072250590131999597707863 / 36),
    (53586416428598838975587567798661905127025634648024785 / 9),
    (253116033789352851974058990146046815624996803978157855 / 144),
    (15950841653814806298066138776316112207752921696215891 / 36),
    (6962186378472896353144353263871287875520218214814353 / 72),
    (332466371957978886975865381420154692691177062074991 / 18),
    (149510647477911322721900628554887923227366338840405 / 48),
    (1401002117632381795205856565660066425654857431334 / 3),
    (4507531621320158606135532356956642956632712325069 / 72),
    (30156096111199609686223990170810823827250103197 / 4),
    (157178076041086158824350777643246232318921442777 / 192),
    80402304158261290463870377523421778260060329, (515524570986389928085763223006252583491954925 / 72),
    (20853206598473295002858986376503865696093531 / 36), (3069629423951221985915110247347614399061447 /
    72), (11430307377707735858145398587308774414961 / 4), (523570601896502912434748990792199627298 / 3),
    (77711776141149078305165565814856500039 / 8), (15764430041996296529294744985381825367 / 32),
    (545990876649047112441812336723974657 / 24), (11467217745753646937550353553598195 / 12),
    (2624915386704393042313282090339459 / 72), (181545993818597582139737920786679 / 144),
    (2838082297151486802624232239473 / 72), (79971617495245560354877709671 / 72),
    (2022930553174247760249409807 / 72), (365723153600332328506432747 / 576), (917494041298483639132415 /
    72), (8116915728521998110799 / 36), (27880802350092265843 / 8), (1674681936632404553 / 36),
    (12678180310641107 / 24), (180112614522979 / 36), (115350744455 / 3), (460700877 / 2), (3027529 / 3),
    (11503 / 4), 4]


private theorem g0Unshifted (q : ℝ) : gammaZero (coalescedFlag q) =
    (-1 / 4) * q ^ 4 + (1 / 3) * q ^ 5 + (1 / 3) * q ^ 6 + (-1 / 6) * q ^ 7 + (7 / 24) * q ^ 8 + (-7 / 6)
    * q ^ 9 + (5 / 6) * q ^ 10 + (5 / 6) * q ^ 11 + (9 / 4) * q ^ 12 + (31 / 6) * q ^ 13 + (23 / 3) * q ^
    14 + (49 / 6) * q ^ 15 + (269 / 24) * q ^ 16 + (55 / 6) * q ^ 17 + (55 / 6) * q ^ 18 + (43 / 6) * q ^
    19 + (9 / 2) * q ^ 20 + (5 / 2) * q ^ 21 + 1 * q ^ 22 := by
  simp only [gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug, beta,
    signedSublists, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, flagPolynomialEmpty, flagPolynomial4, flagPolynomial3,
    flagPolynomial2, flagPolynomial1, flagPolynomial43, flagPolynomial42, flagPolynomial41,
    flagPolynomial32, flagPolynomial31, flagPolynomial21, flagPolynomial432, flagPolynomial431,
    flagPolynomial421, flagPolynomial321, flagPolynomial4321]
  ring

private theorem g1Unshifted (q : ℝ) : gammaOne (coalescedFlag q) =
    (19 / 12) * q ^ 4 + (25 / 6) * q ^ 5 + (61 / 6) * q ^ 6 + (56 / 3) * q ^ 7 + (821 / 24) * q ^ 8 + (283
    / 6) * q ^ 9 + (397 / 6) * q ^ 10 + (529 / 6) * q ^ 11 + (1217 / 12) * q ^ 12 + (346 / 3) * q ^ 13 +
    (713 / 6) * q ^ 14 + (343 / 3) * q ^ 15 + (2527 / 24) * q ^ 16 + (515 / 6) * q ^ 17 + (383 / 6) * q ^
    18 + (239 / 6) * q ^ 19 + (39 / 2) * q ^ 20 + (17 / 2) * q ^ 21 := by
  simp only [gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug, beta,
    signedSublists, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, flagPolynomialEmpty, flagPolynomial4, flagPolynomial3,
    flagPolynomial2, flagPolynomial1, flagPolynomial43, flagPolynomial42, flagPolynomial41,
    flagPolynomial32, flagPolynomial31, flagPolynomial21, flagPolynomial432, flagPolynomial431,
    flagPolynomial421, flagPolynomial321, flagPolynomial4321]
  ring

private theorem g2Unshifted (q : ℝ) : gammaTwo (coalescedFlag q) =
    1 * q ^ 2 + 3 * q ^ 3 + (65 / 12) * q ^ 4 + (73 / 6) * q ^ 5 + (56 / 3) * q ^ 6 + (80 / 3) * q ^ 7 +
    (887 / 24) * q ^ 8 + (265 / 6) * q ^ 9 + (313 / 6) * q ^ 10 + (173 / 3) * q ^ 11 + (709 / 12) * q ^ 12
    + (353 / 6) * q ^ 13 + (169 / 3) * q ^ 14 + (142 / 3) * q ^ 15 + (961 / 24) * q ^ 16 + (167 / 6) * q ^
    17 + (107 / 6) * q ^ 18 + (28 / 3) * q ^ 19 + (7 / 2) * q ^ 20 + 1 * q ^ 21 := by
  simp only [gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug, beta,
    signedSublists, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, flagPolynomialEmpty, flagPolynomial4, flagPolynomial3,
    flagPolynomial2, flagPolynomial1, flagPolynomial43, flagPolynomial42, flagPolynomial41,
    flagPolynomial32, flagPolynomial31, flagPolynomial21, flagPolynomial432, flagPolynomial431,
    flagPolynomial421, flagPolynomial321, flagPolynomial4321]
  ring

private theorem h1Unshifted (q : ℝ) : gammaOneAug (coalescedFlag q) =
    (23 / 12) * q ^ 4 + (11 / 3) * q ^ 5 + (32 / 3) * q ^ 6 + (121 / 6) * q ^ 7 + (869 / 24) * q ^ 8 +
    (313 / 6) * q ^ 9 + (433 / 6) * q ^ 10 + (571 / 6) * q ^ 11 + (1321 / 12) * q ^ 12 + (737 / 6) * q ^
    13 + (376 / 3) * q ^ 14 + (719 / 6) * q ^ 15 + (2599 / 24) * q ^ 16 + (527 / 6) * q ^ 17 + (389 / 6) *
    q ^ 18 + (239 / 6) * q ^ 19 + (39 / 2) * q ^ 20 + (17 / 2) * q ^ 21 := by
  simp only [gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug, beta,
    signedSublists, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, flagPolynomialEmpty, flagPolynomial4, flagPolynomial3,
    flagPolynomial2, flagPolynomial1, flagPolynomial43, flagPolynomial42, flagPolynomial41,
    flagPolynomial32, flagPolynomial31, flagPolynomial21, flagPolynomial432, flagPolynomial431,
    flagPolynomial421, flagPolynomial321, flagPolynomial4321]
  ring

private theorem h2Unshifted (q : ℝ) : gammaTwoAug (coalescedFlag q) =
    2 * q ^ 2 + 6 * q ^ 3 + (45 / 4) * q ^ 4 + (139 / 6) * q ^ 5 + (104 / 3) * q ^ 6 + (149 / 3) * q ^ 7 +
    (1547 / 24) * q ^ 8 + (463 / 6) * q ^ 9 + (523 / 6) * q ^ 10 + (275 / 3) * q ^ 11 + (363 / 4) * q ^ 12
    + (509 / 6) * q ^ 13 + (229 / 3) * q ^ 14 + (184 / 3) * q ^ 15 + (1153 / 24) * q ^ 16 + (191 / 6) * q
    ^ 17 + (107 / 6) * q ^ 18 + (28 / 3) * q ^ 19 + (7 / 2) * q ^ 20 + 1 * q ^ 21 := by
  simp only [gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug, beta,
    signedSublists, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, flagPolynomialEmpty, flagPolynomial4, flagPolynomial3,
    flagPolynomial2, flagPolynomial1, flagPolynomial43, flagPolynomial42, flagPolynomial41,
    flagPolynomial32, flagPolynomial31, flagPolynomial21, flagPolynomial432, flagPolynomial431,
    flagPolynomial421, flagPolynomial321, flagPolynomial4321]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem shiftedGamma (s : ℝ) :
    let f := coalescedFlag (s + 17)
    gammaZero f = horner s g0Coeffs ∧
    gammaOne f = horner s g1Coeffs ∧
    gammaTwo f = horner s g2Coeffs ∧
    gammaOneAug f = horner s h1Coeffs ∧
    gammaTwoAug f = horner s h2Coeffs := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [g0Unshifted, g1Unshifted, g2Unshifted, h1Unshifted, h2Unshifted,
      horner, g0Coeffs, g1Coeffs, g2Coeffs, h1Coeffs, h2Coeffs] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem shiftedDiscriminants (s : ℝ) :
    let f := coalescedFlag (s + 17)
    4 * gammaZero f * gammaTwo f - (gammaOne f) ^ 2 = horner s discCoeffs ∧
    4 * gammaZero f * gammaTwoAug f - (gammaOneAug f) ^ 2 =
      horner s discAugCoeffs := by
  obtain ⟨h0, h1, h2, ha1, ha2⟩ := shiftedGamma s
  dsimp only
  rw [h0, h1, h2, ha1, ha2]
  constructor <;>
    simp only [horner, g0Coeffs, g1Coeffs, g2Coeffs, h1Coeffs, h2Coeffs,
      discCoeffs, discAugCoeffs] <;> ring

theorem gamma_signs (q : ℝ) (hq : 17 ≤ q) :
    let f := coalescedFlag q
    0 < gammaTwo f ∧ 0 < gammaTwoAug f ∧
    0 < 4 * gammaZero f * gammaTwo f - (gammaOne f) ^ 2 ∧
    0 < 4 * gammaZero f * gammaTwoAug f - (gammaOneAug f) ^ 2 := by
  let s := q - 17
  have hs : 0 ≤ s := sub_nonneg.mpr hq
  have he : s + 17 = q := sub_add_cancel _ _
  obtain ⟨_, _, h2, _, ha2⟩ := shiftedGamma s
  obtain ⟨hd, hda⟩ := shiftedDiscriminants s
  rw [he] at h2 ha2 hd hda
  dsimp only
  rw [hd, hda, h2, ha2]
  exact ⟨horner_pos_of_check hs (by decide +kernel),
    horner_pos_of_check hs (by decide +kernel),
    horner_pos_of_check hs (by decide +kernel),
    horner_pos_of_check hs (by decide +kernel)⟩

theorem positive_gamma_quartic {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < 4 * a * c - b ^ 2) (x : ℝ) :
    0 < a * (1 + x) ^ 4 + b * x * (1 + x) ^ 2 + c * x ^ 2 := by
  by_cases hx : x = -1
  · simpa [hx]
  have hne : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have hp : 0 < (1 + x) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ hne)
  have h := add_pos_of_nonneg_of_pos (sq_nonneg (2 * c * x + b * (1 + x) ^ 2))
    (mul_pos hd hp)
  have he : (2 * c * x + b * (1 + x) ^ 2) ^ 2 +
      (4 * a * c - b ^ 2) * (1 + x) ^ 4 =
      (4 * c) * (a * (1 + x) ^ 4 + b * x * (1 + x) ^ 2 + c * x ^ 2) := by ring
  rw [he] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem coalescedChow_pos (q : ℝ) (hq : 17 ≤ q) (x : ℝ) :
    0 < dualChow (coalescedFlag q) x := by
  obtain ⟨h2, _, hd, _⟩ := gamma_signs q hq
  rw [dualChow_gamma]
  exact positive_gamma_quartic h2 hd x

theorem coalescedAug_factor (q : ℝ) (hq : 17 ≤ q) :
    ∃ f : ℝ → ℝ, (∀ x, 0 < f x) ∧
      ∀ x, dualRightAugmented (coalescedFlag q) x = (1 + x) * f x := by
  obtain ⟨_, h2, _, hd⟩ := gamma_signs q hq
  exact ⟨_, positive_gamma_quartic h2 hd, dualRightAugmented_gamma _⟩

end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterMatroid.lean =====
section
/-! Coalescing rank-five blocks in a projective geometry with free points. -/

namespace CFHSource

open Finset Submodule
open scoped Classical

noncomputable section

variable (F V X : Type*) [Field F] [AddCommGroup V] [Module F V]

/-- A geometric point is a one-dimensional subspace. The right summand is free. -/
abbrev Point := {L : Submodule F V // Module.finrank F L = 1} ⊕ X

/-- Untruncated flat of the direct sum of the geometry and a free matroid. -/
abbrev Frame := Submodule F V × Finset X

variable {F V X}

def pointFrame : Point F V X → Frame F V X
  | .inl L => (L, ∅)
  | .inr x => (⊥, {x})

def frameRank (A : Frame F V X) : ℕ := Module.finrank F A.1 + A.2.card

def carrier (A : Frame F V X) : Set (Point F V X) :=
  {e | pointFrame e ≤ A}

def spanPoints (I : Finset (Point F V X)) : Frame F V X :=
  I.sup pointFrame

@[simp] theorem spanPoints_le {I : Finset (Point F V X)} {A : Frame F V X} :
    spanPoints I ≤ A ↔ (I : Set (Point F V X)) ⊆ carrier A :=
  Finset.sup_le_iff

@[simp] theorem spanPoints_insert (e : Point F V X) (I : Finset (Point F V X)) :
    spanPoints (insert e I) = pointFrame e ⊔ spanPoints I :=
  Finset.sup_insert

theorem carrier_mono {A B : Frame F V X} (h : A ≤ B) : carrier A ⊆ carrier B :=
  fun _ he => le_trans he h

theorem carrier_le_iff {A B : Frame F V X} : carrier A ⊆ carrier B ↔ A ≤ B := by
  refine ⟨fun h => ⟨?_, ?_⟩, carrier_mono⟩
  · intro v hv
    by_cases hz : v = 0
    · simp [hz]
    have hm : pointFrame (Sum.inl ⟨F ∙ v, finrank_span_singleton hz⟩ :
        Point F V X) ≤ B :=
      h (show pointFrame (Sum.inl ⟨F ∙ v, finrank_span_singleton hz⟩ :
        Point F V X) ≤ A from ⟨(span_singleton_le_iff_mem v A.1).mpr hv, empty_subset _⟩)
    exact (span_singleton_le_iff_mem v B.1).mp hm.1
  · intro x hx
    have hm : pointFrame (Sum.inr x : Point F V X) ≤ B :=
      h (show pointFrame (Sum.inr x : Point F V X) ≤ A from
        ⟨bot_le, singleton_subset_iff.mpr hx⟩)
    exact singleton_subset_iff.mp hm.2

theorem carrier_injective : Function.Injective (carrier (F := F) (V := V) (X := X)) :=
  fun _ _ h => le_antisymm (carrier_le_iff.mp h.subset) (carrier_le_iff.mp h.symm.subset)

@[simp] theorem carrier_bot : carrier (⊥ : Frame F V X) = ∅ := by
  ext e
  constructor
  · intro he
    have h : pointFrame e ≤ ⊥ := he
    cases e with
    | inl L =>
      have heL : L.val = (⊥ : Submodule F V) := le_bot_iff.mp h.1
      have heR := L.property
      rw [heL, finrank_bot] at heR
      contradiction
    | inr x =>
      have hmem : x ∈ (⊥ : Frame F V X).2 := h.2 (mem_singleton_self x)
      simp at hmem
  · simp

theorem spanPoints_mono {I J : Finset (Point F V X)} (h : I ⊆ J) :
    spanPoints I ≤ spanPoints J :=
  Finset.sup_mono h

variable [Module.Finite F V]

theorem frameRank_mono {A B : Frame F V X} (h : A ≤ B) : frameRank A ≤ frameRank B :=
  Nat.add_le_add (Submodule.finrank_mono h.1) (Finset.card_le_card h.2)

theorem frameRank_strictMono : StrictMono (frameRank (F := F) (V := V) (X := X)) := by
  intro A B h
  have h₁ := Submodule.finrank_mono h.le.1
  have h₂ := Finset.card_le_card h.le.2
  by_contra! hr
  have hfst := Submodule.eq_of_le_of_finrank_le h.le.1 (show _ by
    dsimp [frameRank] at hr
    omega)
  have hsnd := Finset.eq_of_subset_of_card_le h.le.2 (show _ by
    dsimp [frameRank] at hr
    omega)
  exact h.ne (Prod.ext hfst hsnd)

omit [Module.Finite F V] in
@[simp] theorem frameRank_bot : frameRank (⊥ : Frame F V X) = 0 := by
  simp [frameRank]

omit [Module.Finite F V] in
@[simp] theorem pointFrame_rank (e : Point F V X) : frameRank (pointFrame e) = 1 := by
  cases e with
  | inl L =>
    change Module.finrank F L.val + (∅ : Finset X).card = 1
    simp [L.property]
  | inr x =>
    change Module.finrank F (⊥ : Submodule F V) + ({x} : Finset X).card = 1
    simp [finrank_bot]

theorem frameRank_sup_le (A B : Frame F V X) :
    frameRank (A ⊔ B) ≤ frameRank A + frameRank B := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq A.1 B.1
  have h₂ := Finset.card_union_le (s := A.2) (t := B.2)
  change Module.finrank F (A.1 ⊔ B.1 : Submodule F V) + (A.2 ∪ B.2).card ≤ _
  unfold frameRank
  omega

theorem span_insert_rank {I : Finset (Point F V X)} {e : Point F V X}
    (he : e ∉ carrier (spanPoints I)) :
    frameRank (spanPoints (insert e I)) = frameRank (spanPoints I) + 1 := by
  rw [spanPoints_insert]
  have hu := frameRank_sup_le (pointFrame e) (spanPoints I)
  rw [pointFrame_rank] at hu
  have hne : spanPoints I ≠ pointFrame e ⊔ spanPoints I := by
    intro h
    apply he
    change pointFrame e ≤ spanPoints I
    rw [h]
    exact le_sup_left
  have hl := frameRank_strictMono (lt_of_le_of_ne le_sup_right hne)
  omega

theorem span_rank_le_card (I : Finset (Point F V X)) : frameRank (spanPoints I) ≤ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [spanPoints]
  | @insert e I he ih =>
    rw [spanPoints_insert, Finset.card_insert_of_notMem he]
    have h := frameRank_sup_le (pointFrame e) (spanPoints I)
    rw [pointFrame_rank] at h
    omega

def freeIndependent (I : Finset (Point F V X)) : Prop :=
  frameRank (spanPoints I) = I.card

theorem freeIndependent_subset {I J : Finset (Point F V X)}
    (hJ : freeIndependent J) (hIJ : I ⊆ J) : freeIndependent I := by
  have he : (J \ I) ∪ I = J := sdiff_union_of_subset hIJ
  have hcard := Finset.card_sdiff_of_subset hIJ
  have hIJcard := Finset.card_le_card hIJ
  have hu := frameRank_sup_le (spanPoints (J \ I)) (spanPoints I)
  have hh := span_rank_le_card (J \ I)
  have hi := span_rank_le_card I
  unfold spanPoints at hu
  rw [← Finset.sup_union, he] at hu
  change frameRank (spanPoints J) ≤ frameRank (spanPoints (J \ I)) + frameRank (spanPoints I) at hu
  unfold freeIndependent at hJ ⊢
  omega

theorem freeIndependent_insert {I : Finset (Point F V X)} {e : Point F V X}
    (hI : freeIndependent I) :
    freeIndependent (insert e I) ↔ e ∈ I ∨ e ∉ carrier (spanPoints I) := by
  by_cases he : e ∈ I
  · simp [he, hI]
  simp only [he, false_or]
  by_cases hc : e ∈ carrier (spanPoints I)
  · have hu : spanPoints (insert e I) = spanPoints I := by
      rw [spanPoints_insert, sup_eq_right.mpr hc]
    simp only [hc, not_true_eq_false, iff_false]
    unfold freeIndependent at hI ⊢
    rw [hu, Finset.card_insert_of_notMem he, hI]
    omega
  · have hu := span_insert_rank hc
    unfold freeIndependent at hI ⊢
    rw [hu, Finset.card_insert_of_notMem he, hI]
    simp [hc]

theorem exists_outside {J : Finset (Point F V X)} {A : Frame F V X}
    (h : frameRank A < frameRank (spanPoints J)) :
    ∃ e ∈ J, e ∉ carrier A := by
  by_contra! hn
  exact (Nat.not_lt_of_ge (frameRank_mono (spanPoints_le.mpr hn))) h

theorem exists_free_basis (A : Frame F V X) :
    ∃ I : Finset (Point F V X), freeIndependent I ∧ spanPoints I = A := by
  have extension : ∀ I : Finset (Point F V X), freeIndependent I →
      spanPoints I ≤ A → ∃ J : Finset (Point F V X), freeIndependent J ∧ spanPoints J = A := by
    intro I
    induction h : frameRank A - frameRank (spanPoints I) using Nat.strong_induction_on
      generalizing I with
    | h n ih =>
      intro hI hIA
      by_cases he : spanPoints I = A
      · exact ⟨I, hI, he⟩
      obtain ⟨e, heA, heI⟩ : ∃ e, e ∈ carrier A ∧ e ∉ carrier (spanPoints I) := by
        by_contra! hn
        exact he (le_antisymm hIA (carrier_le_iff.mp hn))
      refine ih _ ?_ (insert e I) rfl ?_ ?_
      · rw [span_insert_rank heI]
        have := frameRank_strictMono (lt_of_le_of_ne hIA he)
        omega
      · exact (freeIndependent_insert hI).2 (Or.inr heI)
      · rw [spanPoints_insert]
        exact sup_le heA hIA
  exact extension ∅ (by simp [freeIndependent, spanPoints]) (by simp [spanPoints])

/-- Properties of the rank-five blocks needed for coalescence. -/
structure Blocks (B : Type*) where
  frame : B → Frame F V X
  rank_five : ∀ b, frameRank (frame b) = 5
  inf_rank_le : ∀ {a b}, a ≠ b → frameRank (frame a ⊓ frame b) ≤ 3

variable {B : Type*} (blocks : Blocks (F := F) (V := V) (X := X) B)

theorem Blocks.unique_above_four {A : Frame F V X} (hA : 4 ≤ frameRank A)
    {a b : B} (ha : A ≤ blocks.frame a) (hb : A ≤ blocks.frame b) : a = b := by
  by_contra hn
  have h := frameRank_mono (le_inf ha hb)
  have hb := blocks.inf_rank_le hn
  omega

def coalescedIndependent (I : Finset (Point F V X)) : Prop :=
  freeIndependent I ∧ I.card ≤ 5 ∧ ∀ b, spanPoints I ≤ blocks.frame b → I.card ≤ 4

private theorem coalesced_aug {I J : Finset (Point F V X)}
    (hI : coalescedIndependent blocks I) (hJ : coalescedIndependent blocks J)
    (hIJ : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ coalescedIndependent blocks (insert e I) := by
  obtain ⟨hi, hi5, _⟩ := hI
  obtain ⟨hj, hj5, hjB⟩ := hJ
  have hlt : frameRank (spanPoints I) < frameRank (spanPoints J) := by
    simpa [freeIndependent] using (hi.symm ▸ hj.symm ▸ hIJ)
  obtain ⟨e, heJ, he⟩ := exists_outside hlt
  have outside {x : Point F V X} (hx : x ∉ carrier (spanPoints I)) : x ∉ I := by
    intro hxI
    exact hx (spanPoints_le.mp (le_refl _) hxI)
  have insert_card {x : Point F V X} (hx : x ∉ carrier (spanPoints I)) :
      (insert x I).card = I.card + 1 := Finset.card_insert_of_notMem (outside hx)
  have insert_free {x : Point F V X} (hx : x ∉ carrier (spanPoints I)) :
      freeIndependent (insert x I) := (freeIndependent_insert hi).2 (Or.inr hx)
  by_cases hi4 : I.card < 4
  · exact ⟨e, heJ, outside he, insert_free he, (by rw [insert_card he]; omega),
      fun _ _ => by rw [insert_card he]; omega⟩
  have hi4' : I.card = 4 := by omega
  by_contra! hn
  have bad (x : Point F V X) (hxJ : x ∈ J) (hx : x ∉ carrier (spanPoints I)) :
      ∃ b, spanPoints (insert x I) ≤ blocks.frame b := by
    by_contra! hm
    apply hn x hxJ (outside hx)
    refine ⟨insert_free hx, by rw [insert_card hx, hi4'], ?_⟩
    exact fun b hb => (hm b hb).elim
  obtain ⟨b, hb⟩ := bad e heJ he
  have hIb : spanPoints I ≤ blocks.frame b :=
    (spanPoints_mono (Finset.subset_insert _ _)).trans hb
  have hjb : spanPoints J ≤ blocks.frame b := by
    rw [spanPoints_le]
    intro x hxJ
    by_cases hx : x ∈ carrier (spanPoints I)
    · exact carrier_mono hIb hx
    obtain ⟨c, hc⟩ := bad x hxJ hx
    have hIc := (spanPoints_mono (Finset.subset_insert _ _)).trans hc
    have heq := blocks.unique_above_four (show 4 ≤ frameRank (spanPoints I) by
      rw [hi, hi4']) hIc hIb
    subst c
    rw [spanPoints_insert] at hc
    exact le_sup_left.trans hc
  exact (show ¬ J.card ≤ 4 by omega) (hjB b hjb)

def coalescedMatroid : Matroid (Point F V X) :=
  (IndepMatroid.ofFinset Set.univ (coalescedIndependent blocks)
    (by simp [coalescedIndependent, freeIndependent, spanPoints])
    (fun _ _ hJ hIJ => ⟨freeIndependent_subset hJ.1 hIJ,
      (Finset.card_le_card hIJ).trans hJ.2.1,
      fun b hIb => by
        by_contra! hI
        have he : _ = _ := Finset.eq_of_subset_of_card_le hIJ (by
          have := hJ.2.1
          omega)
        subst_vars
        exact (Nat.not_le_of_gt hI) (hJ.2.2 b hIb)⟩)
    (fun _ _ => coalesced_aug blocks) (by simp)).matroid

@[simp] theorem coalescedMatroid_indep {I : Finset (Point F V X)} :
    (coalescedMatroid blocks).Indep (I : Set (Point F V X)) ↔ coalescedIndependent blocks I := by
  unfold coalescedMatroid
  exact IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep _ _ _ _ _ _)

@[simp] theorem coalescedMatroid_ground : (coalescedMatroid blocks).E = Set.univ := rfl

theorem indep_of_free_of_card_le_four {I : Finset (Point F V X)}
    (hI : freeIndependent I) (hcard : I.card ≤ 4) :
    (coalescedMatroid blocks).Indep (I : Set (Point F V X)) :=
  (coalescedMatroid_indep blocks).2 ⟨hI, hcard.trans (by decide), fun _ _ => hcard⟩

theorem closure_of_small_basis {I : Finset (Point F V X)} (hI : freeIndependent I)
    (hcard : I.card ≤ 4) :
    (coalescedMatroid blocks).closure (I : Set (Point F V X)) =
      {e | e ∈ carrier (spanPoints I) ∨
        (I.card = 4 ∧ ∃ b, spanPoints I ≤ blocks.frame b ∧ e ∈ carrier (blocks.frame b))} := by
  have hi := indep_of_free_of_card_le_four blocks hI hcard
  ext e
  by_cases he : e ∈ I
  · have hc := spanPoints_le.mp (le_refl (spanPoints I)) he
    exact iff_of_true ((coalescedMatroid blocks).subset_closure (I : Set _) hi.subset_ground he) (Or.inl hc)
  have hg : e ∈ (coalescedMatroid blocks).E := by simp
  have hinsert := hi.notMem_closure_iff_of_notMem (show e ∉ (I : Set _) from he) hg
  rw [← Finset.coe_insert, coalescedMatroid_indep] at hinsert
  change _ ↔ _ ∨ _
  rw [← not_iff_not, hinsert]
  simp only [coalescedIndependent, freeIndependent_insert hI, he, false_or, spanPoints_insert,
    Finset.card_insert_of_notMem he, sup_le_iff]
  constructor
  · rintro ⟨hc, _, hb⟩ (h | ⟨hr, b, hbI, hbe⟩)
    · exact hc h
    · have := hb b ⟨hbe, hbI⟩
      omega
  · intro hn
    refine ⟨fun h => hn (Or.inl h), by omega, ?_⟩
    intro b hb
    by_contra! hbad
    exact hn (Or.inr ⟨by omega, b, hb.2, hb.1⟩)

abbrev RankedFlat (M : Matroid (Point F V X)) (r : ℕ) :=
  {S : Set (Point F V X) // M.IsFlat S ∧ M.eRk S = (r : ℕ∞)}

private theorem closure_rank {I : Finset (Point F V X)}
    (hI : (coalescedMatroid blocks).Indep (I : Set (Point F V X))) :
    (coalescedMatroid blocks).eRk ((coalescedMatroid blocks).closure I) = (I.card : ℕ∞) := by
  rw [← hI.isBasis_closure.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard]

theorem small_flat {A : Frame F V X} (hA : frameRank A ≤ 4)
    (hb : frameRank A = 4 → ∀ b, ¬ A ≤ blocks.frame b) :
    (coalescedMatroid blocks).IsFlat (carrier A) ∧
      (coalescedMatroid blocks).eRk (carrier A) = (frameRank A : ℕ∞) := by
  obtain ⟨I, hi, hiA⟩ := exists_free_basis A
  have hr : I.card = frameRank A := hi.symm.trans (congrArg frameRank hiA)
  have hc : (coalescedMatroid blocks).closure (I : Set (Point F V X)) = carrier A := by
    rw [closure_of_small_basis blocks hi (hr ▸ hA), hiA, hr]
    ext e
    exact ⟨fun h => h.elim id fun h' => by
      obtain ⟨hd, b, hbA, _⟩ := h'
      exact (hb hd b hbA).elim, Or.inl⟩
  rw [← hc, ← hr]
  exact ⟨(coalescedMatroid blocks).isFlat_closure _,
    closure_rank blocks (indep_of_free_of_card_le_four blocks hi (hr ▸ hA))⟩

theorem block_flat {A : Frame F V X} (hA : frameRank A = 4)
    {b : B} (hAb : A ≤ blocks.frame b) :
    (coalescedMatroid blocks).IsFlat (carrier (blocks.frame b)) ∧
      (coalescedMatroid blocks).eRk (carrier (blocks.frame b)) = 4 := by
  obtain ⟨I, hi, hiA⟩ := exists_free_basis A
  have hr : I.card = 4 := hi.symm.trans ((congrArg frameRank hiA).trans hA)
  have hc : (coalescedMatroid blocks).closure (I : Set (Point F V X)) =
      carrier (blocks.frame b) := by
    rw [closure_of_small_basis blocks hi (by omega), hiA, hr]
    ext e
    constructor
    · rintro (he | ⟨_, c, hc, he⟩)
      · exact carrier_mono hAb he
      · rwa [blocks.unique_above_four (by omega) hc hAb] at he
    · intro he
      exact Or.inr ⟨rfl, b, hAb, he⟩
  rw [← hc]
  exact ⟨(coalescedMatroid blocks).isFlat_closure _, by
    rw [closure_rank blocks (indep_of_free_of_card_le_four blocks hi (by omega)), hr]
    rfl⟩

variable [Finite (Point F V X)]

theorem rankedFlat_description {r : ℕ} (hr : r ≤ 4)
    (S : RankedFlat (coalescedMatroid blocks) r) :
    (∃ A : Frame F V X, frameRank A = r ∧
      (r = 4 → ∀ b, ¬ A ≤ blocks.frame b) ∧ S.val = carrier A) ∨
      (r = 4 ∧ ∃ b, S.val = carrier (blocks.frame b)) := by
  obtain ⟨J, hJ⟩ := (coalescedMatroid blocks).exists_isBasis S.val S.property.1.subset_ground
  let I := (Set.toFinite J).toFinset
  have hI : (I : Set (Point F V X)) = J := Set.Finite.coe_toFinset _
  have hcard : I.card = r := by
    have he := hJ.encard_eq_eRk.trans S.property.2
    rw [← hI, Set.encard_coe_eq_coe_finsetCard] at he
    exact_mod_cast he
  have hi : (coalescedMatroid blocks).Indep (I : Set (Point F V X)) := hI ▸ hJ.indep
  have hf := ((coalescedMatroid_indep blocks).mp hi).1
  have hc : (coalescedMatroid blocks).closure (I : Set (Point F V X)) = S.val := by
    rw [hI, hJ.closure_eq_closure, S.property.1.closure]
  rw [closure_of_small_basis blocks hf (hcard ▸ hr), hcard] at hc
  by_cases hh : r = 4 ∧ ∃ b, spanPoints I ≤ blocks.frame b
  · obtain ⟨h4, b, hb⟩ := hh
    refine Or.inr ⟨h4, b, hc.symm.trans ?_⟩
    ext e
    constructor
    · rintro (he | ⟨_, c, hc', he⟩)
      · exact carrier_mono hb he
      · have heq := blocks.unique_above_four (show 4 ≤ frameRank (spanPoints I) by
          rw [show frameRank (spanPoints I) = I.card from hf, hcard, h4]) hc' hb
        simpa only [heq] using he
    · intro he
      exact Or.inr ⟨h4, b, hb, he⟩
  · refine Or.inl ⟨spanPoints I, hf.trans hcard,
      fun h b hb => hh ⟨h, b, hb⟩, hc.symm.trans ?_⟩
    ext e
    exact ⟨fun h => h.elim id fun ⟨h4, b, hb, _⟩ => (hh ⟨h4, b, hb⟩).elim, Or.inl⟩

end
end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterSubspaces.lean =====
section
/-! Counting subspaces by projection along one fixed line. -/

namespace CFHSource

open Submodule
open scoped Classical

noncomputable section


variable {F W : Type u} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
variable [Module.Finite F W]

abbrev SizedSubspace (F W : Type*) [Field F] [AddCommGroup W] [Module F W] (d : ℕ) :=
  {S : Submodule F W // Module.finrank F S = d}

instance [Finite W] : Finite (Submodule F W) :=
  Finite.of_injective (fun S : Submodule F W => (S : Set W)) SetLike.coe_injective

private def vertical : Submodule F (W × F) :=
  (⊥ : Submodule F W).prod ⊤

private def proj (S : Submodule F (W × F)) : Submodule F W :=
  S.map (LinearMap.fst F W F)

private def pull (T : Submodule F W) : Submodule F (W × F) :=
  T.prod ⊤

omit [Fintype F] [Module.Finite F W] in
private theorem mem_vertical {v : W × F} : v ∈ vertical (F := F) (W := W) ↔ v.1 = 0 := by
  simp [vertical]

omit [Fintype F] [Module.Finite F W] in
private theorem mem_pull {T : Submodule F W} {v : W × F} : v ∈ pull T ↔ v.1 ∈ T := by
  simp [pull]

omit [Fintype F] [Module.Finite F W] in
private theorem proj_pull (T : Submodule F W) : proj (pull T) = T := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_pull.mp hv
  · intro hx
    exact ⟨(x, 0), mem_pull.mpr hx, rfl⟩

omit [Fintype F] [Module.Finite F W] in
private theorem pull_proj {S : Submodule F (W × F)} (h : vertical ≤ S) :
    pull (proj S) = S := by
  ext v
  rw [mem_pull]
  constructor
  · rintro ⟨w, hw, hv⟩
    have hz : v - w ∈ vertical := mem_vertical.mpr (sub_eq_zero.mpr hv.symm)
    simpa using S.add_mem (h hz) hw
  · exact fun hv => ⟨v, hv, rfl⟩

private def pullEquiv (T : Submodule F W) : pull T ≃ₗ[F] T × F where
  toFun v := (⟨v.val.1, mem_pull.mp v.property⟩, v.val.2)
  invFun v := ⟨(v.1.val, v.2), mem_pull.mpr v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] in
private theorem pull_rank (T : Submodule F W) :
    Module.finrank F (pull T) = Module.finrank F T + 1 := by
  rw [(pullEquiv T).finrank_eq, Module.finrank_prod, Module.finrank_self]

private def projMap (S : Submodule F (W × F)) : S →ₗ[F] proj S :=
  ((LinearMap.fst F W F).comp S.subtype).codRestrict (proj S) fun v => ⟨v, v.property, rfl⟩

omit [Fintype F] in
private theorem vertical_atom : IsAtom (vertical (F := F) (W := W)) := by
  rw [Submodule.isAtom_iff_finrank_eq_one]
  change Module.finrank F (pull (⊥ : Submodule F W)) = 1
  rw [pull_rank, finrank_bot]

omit [Fintype F] in
private theorem projMap_bijective {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    Function.Bijective (projMap S) := by
  have hbot : S ⊓ vertical = ⊥ :=
    (vertical_atom.le_iff.mp inf_le_right).resolve_right
      (fun he => h (he ▸ inf_le_left))
  refine ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    change projMap S v = 0 at hv
    have hfst : v.val.1 = 0 := congrArg Subtype.val hv
    have hz : v.val ∈ S ⊓ vertical := ⟨v.property, mem_vertical.mpr hfst⟩
    rw [hbot, Submodule.mem_bot] at hz
    simpa only [Submodule.mem_bot] using (Subtype.ext hz : v = 0)
  · rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

private def projectEquiv {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    S ≃ₗ[F] proj S :=
  LinearEquiv.ofBijective (projMap S) (projMap_bijective h)

private def graphOver (T : Submodule F W) (l : T →ₗ[F] F) : Submodule F (W × F) :=
  (T.subtype.prod l).range

omit [Fintype F] [Module.Finite F W] in
private theorem mem_graphOver {T : Submodule F W} {l : T →ₗ[F] F} {v : W × F} :
    v ∈ graphOver T l ↔ ∃ x : T, (x.val, l x) = v := Iff.rfl

omit [Fintype F] [Module.Finite F W] in
private theorem proj_graphOver (T : Submodule F W) (l : T →ₗ[F] F) :
    proj (graphOver T l) = T := by
  ext x
  constructor
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    exact w.property
  · intro hx
    exact ⟨(x, l ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩

omit [Fintype F] [Module.Finite F W] in
private theorem vertical_not_le_graphOver (T : Submodule F W) (l : T →ₗ[F] F) :
    ¬ vertical ≤ graphOver T l := by
  intro h
  obtain ⟨x, hx⟩ := mem_graphOver.mp (h (show (0, 1) ∈ vertical from mem_vertical.mpr rfl))
  have h0 : x = 0 := Subtype.ext (congrArg Prod.fst hx)
  have h1 := congrArg Prod.snd hx
  simp [h0] at h1

private def graphOverOf {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    proj S →ₗ[F] F :=
  (LinearMap.snd F W F).comp (S.subtype.comp (projectEquiv h).symm.toLinearMap)

omit [Fintype F] in
private theorem graphOver_eq {S : Submodule F (W × F)} (h : ¬ vertical ≤ S) :
    graphOver (proj S) (graphOverOf h) = S := by
  have hfst (x : proj S) : ((projectEquiv h).symm x).val.1 = x.val :=
    congrArg Subtype.val ((projectEquiv h).apply_symm_apply x)
  ext v
  rw [mem_graphOver]
  constructor
  · rintro ⟨x, rfl⟩
    have he : (x.val, graphOverOf h x) = ((projectEquiv h).symm x).val :=
      Prod.ext (hfst x).symm rfl
    rw [he]
    exact ((projectEquiv h).symm x).property
  · intro hv
    refine ⟨projectEquiv h ⟨v, hv⟩, Prod.ext rfl ?_⟩
    change ((projectEquiv h).symm (projectEquiv h ⟨v, hv⟩)).val.2 = v.2
    rw [LinearEquiv.symm_apply_apply]

omit [Fintype F] [Module.Finite F W] in
private theorem graphOver_inj (T : Submodule F W) {f g : T →ₗ[F] F}
    (he : graphOver T f = graphOver T g) : f = g := by
  ext x
  have hx : (x.val, f x) ∈ graphOver T g := he ▸ mem_graphOver.mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := mem_graphOver.mp hx
  have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
  exact (hyx ▸ congrArg Prod.snd hy).symm

private def containsEquiv (i : ℕ) :
    SizedSubspace F W i ≃ {S : SizedSubspace F (W × F) (i + 1) // vertical ≤ S.val} where
  toFun T := ⟨⟨pull T, by rw [pull_rank, T.property]⟩, fun _ hv =>
    mem_pull.mpr (by rw [mem_vertical.mp hv]; exact T.val.zero_mem)⟩
  invFun S := ⟨proj S.val.val, by
    have h := pull_rank (proj S.val.val)
    rw [pull_proj S.property, S.val.property] at h
    omega⟩
  left_inv T := Subtype.ext (proj_pull T.val)
  right_inv S := Subtype.ext (Subtype.ext (pull_proj S.property))

private def omitsEquiv (i : ℕ) :
    (Σ T : SizedSubspace F W i, T.val →ₗ[F] F) ≃
      {S : SizedSubspace F (W × F) i // ¬ vertical ≤ S.val} :=
  Equiv.ofBijective (fun ⟨T, l⟩ =>
    let h := vertical_not_le_graphOver T.val l
    ⟨⟨graphOver T.val l, by rw [(projectEquiv h).finrank_eq, proj_graphOver, T.property]⟩, h⟩)
    (by
      constructor
      · rintro ⟨T, f⟩ ⟨U, g⟩ he
        have he' : graphOver T.val f = graphOver U.val g := congrArg (fun S => S.val.val) he
        have hTU : T = U := Subtype.ext (by simpa only [proj_graphOver] using congrArg proj he')
        subst U
        rw [graphOver_inj T.val he']
      · intro S
        let h := S.property
        let T : SizedSubspace F W i := ⟨proj S.val.val,
          (projectEquiv h).finrank_eq.symm.trans S.val.property⟩
        exact ⟨⟨T, graphOverOf h⟩, Subtype.ext (Subtype.ext (graphOver_eq h))⟩)

private theorem sizedSpace_succ (i : ℕ) :
    Nat.card (SizedSubspace F (W × F) (i + 1)) =
      Nat.card (SizedSubspace F W i) +
        Fintype.card F ^ (i + 1) * Nat.card (SizedSubspace F W (i + 1)) := by
  have : Finite W := Module.finite_of_finite F
  rw [← Nat.card_congr (Equiv.sumCompl
    (fun S : SizedSubspace F (W × F) (i + 1) => vertical ≤ S.val)),
    Nat.card_sum, ← Nat.card_congr (containsEquiv i), ← Nat.card_congr (omitsEquiv (i + 1))]
  let _ : Fintype (SizedSubspace F W (i + 1)) := Fintype.ofFinite _
  let _ (T : SizedSubspace F W (i + 1)) : Finite (T.val →ₗ[F] F) :=
    Finite.of_injective (fun l : T.val →ₗ[F] F => (l : T.val → F)) DFunLike.coe_injective
  rw [Nat.card_sigma]
  congr 1
  have hc (T : SizedSubspace F W (i + 1)) :
      Nat.card (T.val →ₗ[F] F) = Fintype.card F ^ (i + 1) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    change _ ^ Module.finrank F (Module.Dual F T.val) = _
    rw [Subspace.dual_finrank_eq, T.property]
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm, Nat.cast_id]

private def sizedSpaceCongr {V : Type*} [AddCommGroup V] [Module F V]
    (e : W ≃ₗ[F] V) (i : ℕ) : SizedSubspace F W i ≃ SizedSubspace F V i where
  toFun S := ⟨S.val.map e.toLinearMap, (e.submoduleMap S.val).finrank_eq.symm.trans S.property⟩
  invFun S := ⟨S.val.map e.symm.toLinearMap,
    (e.symm.submoduleMap S.val).finrank_eq.symm.trans S.property⟩
  left_inv S := Subtype.ext (by simp [← Submodule.map_comp])
  right_inv S := Subtype.ext (by simp [← Submodule.map_comp])


theorem card_sizedSubspace (i : ℕ) :
    Nat.card (SizedSubspace F W i) = gaussian (Fintype.card F) (Module.finrank F W) i := by
  generalize hn : Module.finrank F W = n
  induction n generalizing W i with
  | zero =>
    cases i with
    | zero =>
      simp only [gaussian, ite_true]
      have : Unique (SizedSubspace F W 0) :=
        ⟨⟨⟨⊥, finrank_bot _ _⟩⟩, fun T => Subtype.ext (finrank_eq_zero.mp T.property)⟩
      exact Nat.card_unique
    | succ i =>
      simp only [gaussian, Nat.succ_ne_zero, ite_false, Nat.card_eq_zero]
      exact Or.inl ⟨fun T => by
        have := Submodule.finrank_le T.val
        rw [T.property, hn] at this
        omega⟩
  | succ n ih =>
    cases i with
    | zero =>
      rw [gaussian]
      have : Unique (SizedSubspace F W 0) :=
        ⟨⟨⟨⊥, finrank_bot _ _⟩⟩, fun T => Subtype.ext (finrank_eq_zero.mp T.property)⟩
      exact Nat.card_unique
    | succ i =>
      let V := Fin n → F
      have hV : Module.finrank F V = n := by simp [V, Module.finrank_fintype_fun_eq_card]
      have hWV : Module.finrank F W = Module.finrank F (V × F) := by
        rw [hn, Module.finrank_prod, Module.finrank_self, hV]
      let e := LinearEquiv.ofFinrankEq W (V × F) hWV
      rw [Nat.card_congr (sizedSpaceCongr e _), sizedSpace_succ, ih _ hV, ih _ hV, gaussian]

end
end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterFlags.lean =====
section
/-! Rank-selected flags of the product lattice and of the coalesced matroid. -/

namespace CFHSource

open Finset Submodule
open scoped Classical

noncomputable section

variable {F V X : Type u} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
variable [Module.Finite F V] [Finite V] [Finite X]

/-- Frames of rank `r` below a specified frame. -/
abbrev FrameLayer (A : Frame F V X) (r : ℕ) :=
  {B : Frame F V X // B ≤ A ∧ frameRank B = r}

private def subspaceBelowEquiv (A : Submodule F V) (r : ℕ) :
    {B : Submodule F V // B ≤ A ∧ Module.finrank F B = r} ≃ SizedSubspace F A r :=
  {
    toFun := fun B => ⟨B.val.comap A.subtype,
      (Submodule.comapSubtypeEquivOfLe B.property.1).finrank_eq.trans B.property.2⟩
    invFun := fun B => ⟨B.val.map A.subtype, Submodule.map_subtype_le _ _,
      (Submodule.finrank_map_subtype_eq A B.val).trans B.property⟩
    left_inv := fun B => Subtype.ext (by
      change Submodule.map A.subtype (Submodule.comap A.subtype B.val) = B.val
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr B.property.1])
    right_inv := fun B => Subtype.ext <| (Submodule.MapSubtype.orderIso A).left_inv B.val
  }

private abbrev subsetsOfSize (A : Finset X) (t : ℕ) :=
  {B : Finset X // B ⊆ A ∧ B.card = t}

omit [Finite X] in
private theorem card_subsetsOfSize (A : Finset X) (t : ℕ) :
    Nat.card (subsetsOfSize A t) = A.card.choose t := by
  have h : (subsetsOfSize A t) ≃ ↥(A.powersetCard t) :=
    Equiv.subtypeEquivProp (by ext B; exact Finset.mem_powersetCard.symm)
  rw [Nat.card_congr h, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard]

/-- Below `A`, separate a rank layer according to its geometric dimension. -/
private def frameLayerEquiv (A : Frame F V X) (r : ℕ) :
    FrameLayer A r ≃
      Σ i : Fin (r + 1),
        {B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
          subsetsOfSize A.2 (r - i.val) where
  toFun B := by
    have hr := B.property.2
    unfold frameRank at hr
    exact ⟨⟨Module.finrank F B.val.1, by omega⟩, ⟨B.val.1, B.property.1.1, rfl⟩,
      ⟨B.val.2, B.property.1.2, by change _ = r - Module.finrank F B.val.1; omega⟩⟩
  invFun := fun ⟨i, U, S⟩ => ⟨(U.val, S.val), ⟨U.property.1, S.property.1⟩, by
    have hi := i.isLt
    change Module.finrank F U.val + S.val.card = r
    rw [U.property.2, S.property.2]
    omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨U, hU, hr⟩, S, hS, hs⟩
    dsimp at hr
    subst i
    rfl

/-- Strict rank flags are counted from their largest chosen flat down. -/
def FrameFlag (A : Frame F V X) : List ℕ → Type u
  | [] => PUnit
  | r :: s => Σ B : FrameLayer A r, FrameFlag B.val s

instance frameFlag_finite (A : Frame F V X) (s : List ℕ) : Finite (FrameFlag A s) := by
  induction s generalizing A with
  | nil => change Finite PUnit; infer_instance
  | cons r s ih =>
    change Finite (Σ B : FrameLayer A r, FrameFlag B.val s)
    let _ (B : FrameLayer A r) : Finite (FrameFlag B.val s) := ih B.val
    infer_instance

theorem card_sigma_by_layer {A : Frame F V X} {r : ℕ} (f : FrameLayer A r → ℕ)
    (v : ℕ → ℕ → ℕ) (hf : ∀ B, f B = v (Module.finrank F B.val.1) B.val.2.card) :
    let _ := Fintype.ofFinite (FrameLayer A r)
    ∑ B : FrameLayer A r, f B =
      ∑ i ∈ range (r + 1),
        gaussian (Fintype.card F) (Module.finrank F A.1) i *
          A.2.card.choose (r - i) * v i (r - i) := by
  classical
  let _ := Fintype.ofFinite (FrameLayer A r)
  let _ (i : Fin (r + 1)) :=
    Fintype.ofFinite ({B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
      subsetsOfSize A.2 (r - i.val))
  let e := frameLayerEquiv A r
  calc
    _ = ∑ p : Σ i : Fin (r + 1),
          {B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
            subsetsOfSize A.2 (r - i.val), f (e.symm p) := by
          exact Fintype.sum_equiv e _ _ (by simp)
    _ = _ := by
      rw [Fintype.sum_sigma]
      have hinner (i : Fin (r + 1)) : (∑ d, f (e.symm ⟨i, d⟩)) =
          gaussian (Fintype.card F) (Module.finrank F A.1) i.val *
            A.2.card.choose (r - i.val) * v i.val (r - i.val) := by
        simp_rw [hf]
        have hd (d : {B : Submodule F V // B ≤ A.1 ∧ Module.finrank F B = i.val} ×
            subsetsOfSize A.2 (r - i.val)) :
            Module.finrank F (e.symm ⟨i, d⟩).val.1 = i.val ∧
              (e.symm ⟨i, d⟩).val.2.card = r - i.val :=
          ⟨d.1.property.2, d.2.property.2⟩
        simp only [(hd _).1, (hd _).2, sum_const, card_univ, nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_congr (subspaceBelowEquiv A.1 i.val),
          card_sizedSubspace, card_subsetsOfSize]
        rfl
      simp_rw [hinner]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        gaussian (Fintype.card F) (Module.finrank F A.1) i *
          A.2.card.choose (r - i) * v i (r - i)) (r + 1)

theorem card_frameFlag (A : Frame F V X) (s : List ℕ) :
    Nat.card (FrameFlag A s) =
      productFlag (Fintype.card F) (Module.finrank F A.1) A.2.card s := by
  induction s generalizing A with
  | nil => change Nat.card PUnit = 1; exact Nat.card_unique
  | cons r s ih =>
    let _ := Fintype.ofFinite (FrameLayer A r)
    change Nat.card (Σ B : FrameLayer A r, FrameFlag B.val s) = _
    rw [Nat.card_sigma, productFlag]
    exact card_sigma_by_layer (A := A) (fun B => Nat.card (FrameFlag B.val s))
      (fun d t => productFlag (Fintype.card F) d t s) (fun B => ih B.val)

/-- Rank flags of actual flats, with a specified inclusive upper bound. -/
def FlatFlag (M : Matroid (Point F V X)) (A : Set (Point F V X)) : List ℕ → Type u
  | [] => PUnit
  | r :: s => Σ B : {B : RankedFlat M r // B.val ⊆ A}, FlatFlag M B.val.val s

instance flatFlag_finite (M : Matroid (Point F V X)) (A : Set (Point F V X)) (s : List ℕ) :
    Finite (FlatFlag M A s) := by
  induction s generalizing A with
  | nil => change Finite PUnit; infer_instance
  | cons r s ih =>
    change Finite (Σ B : {B : RankedFlat M r // B.val ⊆ A}, FlatFlag M B.val.val s)
    let _ (B : {B : RankedFlat M r // B.val ⊆ A}) : Finite (FlatFlag M B.val.val s) := ih _
    infer_instance

variable {B : Type*} (blocks : Blocks (F := F) (V := V) (X := X) B)

private def lowLayerEquiv (A : Frame F V X) {r : ℕ} (hr : r ≤ 3) :
    FrameLayer A r ≃ {C : RankedFlat (coalescedMatroid blocks) r // C.val ⊆ carrier A} :=
  Equiv.ofBijective (fun C =>
    let h := small_flat blocks (A := C.val) (by rw [C.property.2]; omega)
      (by rw [C.property.2]; intro h; omega)
    ⟨⟨carrier C.val, h.1, h.2.trans (congrArg Nat.cast C.property.2)⟩,
      carrier_mono C.property.1⟩) (by
    constructor
    · intro C D h
      exact Subtype.ext <| carrier_injective <| congrArg (fun S => S.val.val) h
    · intro C
      obtain ⟨D, hd, _, hc⟩ | h :=
        rankedFlat_description blocks (by omega) C.val
      · exact ⟨⟨D, carrier_le_iff.mp (hc ▸ C.property), hd⟩,
          Subtype.ext (Subtype.ext hc.symm)⟩
      · omega)

private def lowFlagEquiv (A : Frame F V X) (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 3) :
    FrameFlag A s ≃ FlatFlag (coalescedMatroid blocks) (carrier A) s := by
  induction s generalizing A with
  | nil => exact Equiv.refl _
  | cons r s ih =>
    exact Equiv.sigmaCongr (lowLayerEquiv blocks A (hs r (by simp))) fun C =>
      ih C.val (fun t ht => hs t (List.mem_cons_of_mem _ ht))

theorem card_lowFlatFlag (A : Frame F V X) (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 3) :
    Nat.card (FlatFlag (coalescedMatroid blocks) (carrier A) s) =
      productFlag (Fintype.card F) (Module.finrank F A.1) A.2.card s :=
  (Nat.card_congr (lowFlagEquiv blocks A s hs).symm).trans (card_frameFlag A s)

variable [Fintype X] [Finite B]

def topFrame : Frame F V X := (⊤, univ)

omit [Fintype F] [Module.Finite F V] [Finite V] [Finite X] in
theorem le_topFrame (A : Frame F V X) : A ≤ topFrame := ⟨le_top, subset_univ _⟩

omit [Fintype F] [Module.Finite F V] [Finite V] [Finite X] in
@[simp] theorem carrier_topFrame :
    carrier (topFrame : Frame F V X) = Set.univ := by
  ext e
  exact iff_of_true (le_topFrame (pointFrame e)) (Set.mem_univ _)

private abbrev OldLayer :=
  {A : FrameLayer (topFrame : Frame F V X) 4 // ∀ b, ¬ A.val ≤ blocks.frame b}

private abbrev RemovedLayer :=
  {A : FrameLayer (topFrame : Frame F V X) 4 // ¬ ∀ b, ¬ A.val ≤ blocks.frame b}

private def removedEquiv :
    (Σ b : B, FrameLayer (blocks.frame b) 4) ≃ RemovedLayer blocks :=
  Equiv.ofBijective (fun ⟨b, A⟩ => ⟨⟨A.val, le_topFrame _, A.property.2⟩,
    fun h => h b A.property.1⟩) (by
    constructor
    · rintro ⟨b, A⟩ ⟨c, C⟩ he
      have he' : A.val = C.val := congrArg (fun (D : RemovedLayer blocks) => D.val.val) he
      have hbc := blocks.unique_above_four (show 4 ≤ frameRank A.val by rw [A.property.2])
        A.property.1 (he'.symm ▸ C.property.1)
      subst c
      rw [Subtype.ext he']
    · intro A
      obtain ⟨b, hb⟩ : ∃ b, A.val.val ≤ blocks.frame b := by
        simpa only [not_forall, not_not] using A.property
      exact ⟨⟨b, ⟨A.val.val, hb, A.val.property.2⟩⟩, rfl⟩)

private def hyperplaneEquiv
    (hblock : ∀ b, Nonempty (FrameLayer (blocks.frame b) 4)) :
    OldLayer blocks ⊕ B ≃
      {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)} :=
  let oldMap (A : OldLayer blocks) := by
    have h := small_flat blocks (A := A.val.val) (by rw [A.val.property.2]) (fun _ => A.property)
    refine (⟨⟨carrier A.val.val, h.1, ?_⟩, carrier_mono A.val.property.1⟩ :
      {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)})
    rw [h.2, A.val.property.2]
  let blockMap (b : B) := by
    let A := (hblock b).some
    have h := block_flat blocks A.property.2 A.property.1
    exact (⟨⟨carrier (blocks.frame b), h.1, h.2⟩, carrier_mono (le_topFrame _)⟩ :
      {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)})
  Equiv.ofBijective (Sum.elim oldMap blockMap) (by
    constructor
    · intro A C hAC
      have h := congrArg (fun S => S.val.val) hAC
      rcases A with A | b <;> rcases C with C | c
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (carrier_injective h)))
      · have hc := carrier_injective h
        have ha := A.val.property.2
        change A.val.val = blocks.frame c at hc
        rw [hc, blocks.rank_five] at ha
        omega
      · have hc := carrier_injective h.symm
        have ha := C.val.property.2
        change C.val.val = blocks.frame b at hc
        rw [hc, blocks.rank_five] at ha
        omega
      · have hc := carrier_injective h
        exact congrArg Sum.inr (blocks.unique_above_four (by rw [blocks.rank_five]; decide)
          (le_refl _) hc.le)
    · intro S
      rcases rankedFlat_description blocks (le_refl 4) S.val with ⟨A, hA, hgood, hS⟩ | ⟨_, b, hb⟩
      · exact ⟨.inl ⟨⟨A, le_topFrame _, hA⟩, hgood rfl⟩,
          Subtype.ext (Subtype.ext hS.symm)⟩
      · exact ⟨.inr b, Subtype.ext (Subtype.ext hb.symm)⟩)

set_option maxHeartbeats 1500000 in
omit [Fintype F] in
theorem hyperplane_replacement_count
    (hblock : ∀ b, Nonempty (FrameLayer (blocks.frame b) 4))
    (s : List ℕ) (hs : ∀ r ∈ s, r ≤ 3) :
    Nat.card (FlatFlag (coalescedMatroid blocks) (carrier (topFrame : Frame F V X)) (4 :: s)) +
      Nat.card (Σ b : B, FrameFlag (blocks.frame b) (4 :: s)) =
    Nat.card (FrameFlag (topFrame : Frame F V X) (4 :: s)) +
      Nat.card (Σ b : B, FrameFlag (blocks.frame b) s) := by
  let good := Σ A : OldLayer blocks, FrameFlag A.val.val s
  let bad := Σ A : RemovedLayer blocks, FrameFlag A.val.val s
  let new := Σ b : B, FrameFlag (blocks.frame b) s
  have hactual :
      Nat.card (FlatFlag (coalescedMatroid blocks) (carrier (topFrame : Frame F V X)) (4 :: s)) =
        Nat.card good + Nat.card new := by
    rw [← Nat.card_sum]
    let fibers : OldLayer blocks ⊕ B → Type _ :=
      Sum.elim (fun A => FrameFlag A.val.val s) (fun b => FrameFlag (blocks.frame b) s)
    let target (C : {S : RankedFlat (coalescedMatroid blocks) 4 //
        S.val ⊆ carrier (topFrame : Frame F V X)}) := FlatFlag (coalescedMatroid blocks) C.val.val s
    have fiberEquiv (A : OldLayer blocks ⊕ B) :
        fibers A ≃ target (hyperplaneEquiv blocks hblock A) := by
      cases A with
      | inl A => exact lowFlagEquiv blocks A.val.val s hs
      | inr b => exact lowFlagEquiv blocks (blocks.frame b) s hs
    exact Nat.card_congr (((Equiv.sumSigmaDistrib fibers).symm.trans
      (Equiv.sigmaCongr (hyperplaneEquiv blocks hblock) fiberEquiv)).symm)
  have hbase : Nat.card (FrameFlag (topFrame : Frame F V X) (4 :: s)) =
      Nat.card good + Nat.card bad := by
    rw [← Nat.card_sum]
    let e := Equiv.sumCompl (fun A : FrameLayer (topFrame : Frame F V X) 4 =>
      ∀ b, ¬ A.val ≤ blocks.frame b)
    let fibers (A : OldLayer blocks ⊕ RemovedLayer blocks) := FrameFlag (e A).val s
    exact Nat.card_congr (((Equiv.sumSigmaDistrib fibers).symm.trans
      (Equiv.sigmaCongr e (fun A => Equiv.refl (fibers A)))).symm)
  have hbad : Nat.card (Σ b : B, FrameFlag (blocks.frame b) (4 :: s)) =
      Nat.card bad :=
    Nat.card_congr ((Equiv.sigmaAssoc _).symm.trans
      (Equiv.sigmaCongr (removedEquiv blocks) (fun _ => Equiv.refl _)))
  dsimp only [new] at hactual
  rw [hactual, hbase, hbad]
  ac_rfl

end
end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHosterGraphs.lean =====
section
/-! The finite-field graph subspaces in the rank-five counterexample. -/

namespace CFHSource

open Polynomial
open scoped BigOperators

section Graphs

variable {F K : Type*} [Field F] [Field K] [Fintype F]
variable [Finite K] [Algebra F K]

/-- The polynomial for the chosen linear combination of Frobenius powers. -/
noncomputable def graphPolynomial {n : ℕ} (a : Fin n → K) : K[X] :=
  ∑ i : Fin n, C (a i) * X ^ ((Fintype.card F) ^ (i : ℕ))

/-- The linear transformation defining each graph in the construction. -/
noncomputable def graphMap {n : ℕ} (a : Fin n → K) : K →ₗ[F] K :=
  ∑ i : Fin n, a i • ((FiniteField.frobeniusAlgHom F K) ^ (i : ℕ)).toLinearMap

omit [Finite K] in
theorem graphMap_apply {n : ℕ} (a : Fin n → K) (t : K) :
    graphMap (F := F) a t = (graphPolynomial (F := F) a).eval t := by
  simp [graphMap, graphPolynomial, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,
    pow_iterate, Polynomial.eval_finsetSum]

omit [Finite K] [Algebra F K] in
theorem graphPolynomial_coeff {n : ℕ} (a : Fin n → K) (i : Fin n) :
    (graphPolynomial (F := F) a).coeff ((Fintype.card F) ^ (i : ℕ)) = a i := by
  classical
  simp only [graphPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hn : Fintype.card F ^ (i : ℕ) ≠ Fintype.card F ^ (j : ℕ) :=
      fun h => hji (Fin.ext (Nat.pow_right_injective Fintype.one_lt_card h).symm)
    simp [hn]
  · simp

omit [Finite K] [Algebra F K] in
theorem graphPolynomial_ne_zero {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) :
    graphPolynomial (F := F) a ≠ 0 := by
  intro h
  apply ha
  funext i
  rw [← graphPolynomial_coeff (F := F) a i, h]
  rfl

omit [Finite K] [Algebra F K] in
theorem graphPolynomial_degree_le {n d : ℕ} (a : Fin n → K)
    (ha : ∀ i : Fin n, d < i.val → a i = 0) :
    (graphPolynomial (F := F) a).natDegree ≤ (Fintype.card F) ^ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : i.val ≤ d
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right Fintype.card_pos hi)
  · simp [ha i (Nat.lt_of_not_ge hi)]

omit [Finite K] in
private theorem graphMap_sub {n : ℕ} (a b : Fin n → K) :
    graphMap (F := F) a - graphMap (F := F) b = graphMap (F := F) (a - b) := by
  unfold graphMap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext x
  simp [sub_mul]

theorem graphMap_ker_finrank_le {n d : ℕ} {a : Fin n → K}
    (ha : a ≠ 0) (hd : ∀ i : Fin n, d < i.val → a i = 0) :
    Module.finrank F (LinearMap.ker (graphMap (F := F) a)) ≤ d := by
  have : Module.Finite F K := .of_finite
  let p := graphPolynomial (F := F) a
  have hp : p ≠ 0 := graphPolynomial_ne_zero ha
  let i : LinearMap.ker (graphMap (F := F) a) → p.rootSet K :=
    fun t => ⟨t, (mem_rootSet_of_ne hp).2 (by
      simp [p, aeval_def, ← graphMap_apply])⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun v : p.rootSet K => (v : K)) h)
  have hcard := (Nat.card_le_card_of_injective i hi).trans (p.ncard_rootSet_le K)
  rw [Module.natCard_eq_pow_finrank (K := F), ← Fintype.card_eq_nat_card] at hcard
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1
    (hcard.trans (graphPolynomial_degree_le a hd))

/-- The graph plane indexed by its four coefficients. -/
noncomputable def graphSpace (a : Fin 4 → K) : Submodule F (K × K) :=
  (graphMap (F := F) a).graph

private noncomputable def graphEquiv {V : Type*} [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) : V ≃ₗ[F] f.graph where
  toFun x := ⟨(x, f x), rfl⟩
  invFun v := v.val.1
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext rfl ((f.mem_graph_iff v.val).1 v.property).symm)
  map_add' x y := Subtype.ext (Prod.ext rfl (f.map_add x y))
  map_smul' c x := Subtype.ext (Prod.ext rfl (f.map_smul c x))

omit [Finite K] in
theorem graphSpace_finrank (hK : Module.finrank F K = 4) (a : Fin 4 → K) :
    Module.finrank F (graphSpace (F := F) a) = 4 :=
  (graphEquiv (graphMap (F := F) a)).finrank_eq.symm.trans hK

private noncomputable def graphInfEquiv (f g : K →ₗ[F] K) :
    (f - g).ker ≃ₗ[F] (f.graph ⊓ g.graph : Submodule F (K × K)) where
  toFun t := ⟨(t, f t), rfl, (sub_eq_zero.1 (LinearMap.mem_ker.1 t.property))⟩
  invFun z := ⟨z.val.1, LinearMap.mem_ker.2 <| sub_eq_zero.2 <|
    ((f.mem_graph_iff _).1 z.property.1).symm.trans ((g.mem_graph_iff _).1 z.property.2)⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl ((f.mem_graph_iff _).1 z.property.1).symm)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (f.map_add ..))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (f.map_smul ..))

theorem graphSpace_inf_finrank {a b : Fin 4 → K} (hab : a ≠ b) (d : ℕ)
    (hd : ∀ i : Fin 4, d < i.val → a i = b i) :
    Module.finrank F (graphSpace (F := F) a ⊓ graphSpace (F := F) b :
      Submodule F (K × K)) ≤ d := by
  rw [graphSpace, graphSpace, ← (graphInfEquiv _ _).finrank_eq, graphMap_sub]
  exact graphMap_ker_finrank_le (sub_ne_zero.mpr hab) fun i hi => sub_eq_zero.2 (hd i hi)

theorem graphSpace_injective (hK : Module.finrank F K = 4) :
    Function.Injective (graphSpace (F := F) (K := K)) := by
  intro a b he
  by_contra hn
  have h := graphSpace_inf_finrank (F := F) hn 3 (fun i hi => by omega)
  rw [he, inf_idem, graphSpace_finrank hK] at h
  omega

theorem graphSpace_inf_same_label {a b : Fin 4 → K} (hab : a ≠ b) (hlabel : a 3 = b 3) :
    Module.finrank F (graphSpace (F := F) a ⊓ graphSpace (F := F) b :
      Submodule F (K × K)) ≤ 2 :=
  graphSpace_inf_finrank hab 2 fun i hi => by
    have he : i = 3 := Fin.ext (by have := i.isLt; omega)
    simpa only [he] using hlabel

end Graphs
end CFHSource
end

-- ===== from lean/Conjectures/CaioloFerroniHoster.lean =====
section
/-!
# The Caiolo–Ferroni–Hoster counterexample family

Theorem 4.9 and the recurrences of Propositions 4.6–4.7 refer to the
characteristic-kernel invariants of the lattice of flats (arXiv:2605.28474v1).
The construction follows the hyperplane-coalescence method of Bérczi, Coron,
Eur, and Li (arXiv:2610.17135v1), applied to the dual invariants.
-/

namespace CFHSource

open Finset Submodule Polynomial
open scoped Classical BigOperators

noncomputable section

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

private def geometryBlocks (hK : Module.finrank F K = 4) :
    Blocks (F := F) (V := K × K) (X := K) (Fin 4 → K) where
  frame a := (graphSpace a, {a 3})
  rank_five a := by
    change Module.finrank F (graphSpace a : Submodule F (K × K)) + ({a 3} : Finset K).card = 5
    rw [graphSpace_finrank hK, card_singleton]
  inf_rank_le {a b} hab := by
    change Module.finrank F (graphSpace a ⊓ graphSpace b : Submodule F (K × K)) +
      (({a 3} : Finset K) ∩ {b 3}).card ≤ 3
    by_cases he : a 3 = b 3
    · have hr := graphSpace_inf_same_label (F := F) hab he
      rw [he, inter_self, card_singleton]
      omega
    · have hr := graphSpace_inf_finrank (F := F) hab 3 (fun i hi => by omega)
      have hi : ({a 3} : Finset K) ∩ {b 3} = ∅ := by simp [he]
      rwa [hi, card_empty, add_zero]

private theorem geometryBlocks_cover_four (hK : Module.finrank F K = 4) (a : Fin 4 → K) :
    Nonempty (FrameLayer ((geometryBlocks hK).frame a) 4) := by
  refine ⟨⟨(graphSpace a, ∅), ⟨le_rfl, empty_subset _⟩, ?_⟩⟩
  change Module.finrank F (graphSpace a : Submodule F (K × K)) + (∅ : Finset K).card = 4
  rw [graphSpace_finrank hK, card_empty, add_zero]

/-- The actual simple rank-five matroid, built from its independent sets. -/
def witness (hK : Module.finrank F K = 4) : Matroid (Point F (K × K) K) :=
  coalescedMatroid (geometryBlocks hK)

/-- Simplicity expressed via independence of every set of at most two points. -/
def IsSimple {P : Type*} (M : Matroid P) : Prop :=
  ∀ (I : Finset P), I.card ≤ 2 → M.Indep (I : Set P)

theorem witness_simple (hK : Module.finrank F K = 4) : IsSimple (witness hK) := by
  intro I hI
  apply indep_of_free_of_card_le_four (geometryBlocks hK) _ (hI.trans (by decide))
  induction I using Finset.induction_on with
  | empty => simp [freeIndependent, spanPoints]
  | @insert e I he ih =>
    rw [Finset.card_insert_of_notMem he] at hI
    have hfree := ih (by omega)
    refine (freeIndependent_insert hfree).2 (Or.inr ?_)
    intro hc
    have hr : frameRank (spanPoints I) ≤ 1 := (span_rank_le_card I).trans (by omega)
    have hle : pointFrame e ≤ spanPoints I := hc
    have hEq : pointFrame e = spanPoints I := by
      by_contra hn
      have h := frameRank_strictMono (lt_of_le_of_ne hle hn)
      rw [pointFrame_rank] at h
      omega
    obtain hzero | hone : I.card = 0 ∨ I.card = 1 := by omega
    · have hh := congrArg frameRank hEq
      rw [pointFrame_rank, hfree, hzero] at hh
      contradiction
    · obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hone
      subst I
      rw [show spanPoints {f} = pointFrame f by simp [spanPoints]] at hEq
      have hpoint : Function.Injective (pointFrame (F := F) (V := K × K) (X := K)) := by
        intro x y hh
        cases x <;> cases y
        · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst hh))
        · have hz := congrArg Prod.snd hh
          simp [pointFrame] at hz
        · have hz := congrArg Prod.snd hh
          simp [pointFrame] at hz
        · exact congrArg Sum.inr (Finset.singleton_injective (congrArg Prod.snd hh))
      exact he (hpoint hEq ▸ mem_singleton_self f)

private theorem witness_rank (hK : Module.finrank F K = 4) (hk : 5 ≤ Fintype.card K) :
    (witness hK).eRank = 5 := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset K)) (by simpa using hk)
  let J : Finset (Point F (K × K) K) := A.map ⟨Sum.inr, Sum.inr_injective⟩
  have hj : J.card = 5 := by simpa [J] using hA.2
  have hs : spanPoints J = (⊥, A) := by
    apply le_antisymm
    · rw [spanPoints_le]
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
      exact ⟨le_rfl, singleton_subset_iff.mpr hx⟩
    · refine ⟨bot_le, ?_⟩
      intro x hx
      have he : (Sum.inr x : Point F (K × K) K) ∈ J := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact (spanPoints_le.mp (le_refl (spanPoints J)) he).2 (mem_singleton_self x)
  have hbase : (witness hK).Indep (J : Set _) := by
    refine (coalescedMatroid_indep (geometryBlocks hK)).2 ⟨?_, hj.le, ?_⟩
    · rw [freeIndependent, hs, hj]
      change Module.finrank F (⊥ : Submodule F (K × K)) + A.card = 5
      rw [finrank_bot, zero_add, hA.2]
    · intro b hb
      rw [hs] at hb
      have h := Finset.card_le_card hb.2
      change A.card ≤ ({b 3} : Finset K).card at h
      rw [hA.2, card_singleton] at h
      omega
  have hcl := hbase.isBasis_closure
  have hu : (witness hK).closure J = (witness hK).E := by
    refine le_antisymm ((witness hK).closure_subset_ground _) ?_
    intro e he
    by_contra hnot
    have heJ : e ∉ J := fun h => hnot ((witness hK).subset_closure _ hbase.subset_ground h)
    have hi := (hbase.notMem_closure_iff_of_notMem heJ he).mp hnot
    have hcard := ((coalescedMatroid_indep (geometryBlocks hK)).mp
      (Finset.coe_insert e J ▸ hi)).2.1
    rw [Finset.card_insert_of_notMem heJ, hj] at hcard
    omega
  rw [hu] at hcl
  rw [Matroid.eRank_def, ← hcl.encard_eq_eRk, Set.encard_coe_eq_coe_finsetCard, hj]
  rfl

private theorem gaussian_real (q : ℕ) (d i : ℕ) :
    ((gaussian q d i : ℕ) : ℝ) = gaussian (q : ℝ) d i := by
  induction d generalizing i with
  | zero => simp [gaussian]
  | succ d ih => cases i <;> simp [gaussian, ih]

private theorem productFlag_real (q d t : ℕ) (s : List ℕ) :
    ((productFlag q d t s : ℕ) : ℝ) = productFlag (q : ℝ) d t s := by
  induction s generalizing d t with
  | nil => simp [productFlag]
  | cons r s ih => simp [productFlag, Nat.cast_sum, gaussian_real, ih]

private theorem auxChoose_real (q i : ℕ) (hi : i ≤ q ^ 4) :
    auxChoose (q : ℝ) i = (Nat.choose (q ^ 4) i : ℝ) := by
  have hn : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [auxChoose, div_eq_iff_mul_eq hn, ← Nat.cast_mul, Nat.mul_comm ((q ^ 4).choose i),
    ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Nat.cast_sub (show j ≤ q ^ 4 by grind), Nat.cast_pow]

private theorem flag_count (hK : Module.finrank F K = 4)
    (hq : 4 ≤ (Fintype.card F) ^ 4) (s : List ℕ)
    (hs : ∀ r ∈ s, r ≤ 4) (ht : ∀ r ∈ s.tail, r ≤ 3) :
    (Nat.card (FlatFlag (witness hK) Set.univ s) : ℝ) =
      coalescedFlag (Fintype.card F : ℝ) s := by
  let q := Fintype.card F
  have hdim : Module.finrank F (K × K) = 8 := by rw [Module.finrank_prod, hK]
  have hsize : Fintype.card K = q ^ 4 := by
    rw [Module.card_eq_pow_finrank (K := F), hK]
  have hcfg : Fintype.card (Fin 4 → K) = q ^ 16 := by
    rw [Fintype.card_fun, Fintype.card_fin, hsize, ← pow_mul]
  let g := geometryBlocks hK
  let A : Frame F (K × K) K := topFrame
  have hdimA : Module.finrank F A.1 = 8 := (finrank_top _ _).trans hdim
  have hcardA : A.2.card = q ^ 4 := (Finset.card_univ).trans hsize
  cases s with
  | nil => simp [FlatFlag, coalescedFlag]
  | cons r s =>
    have hr := hs r (by simp)
    by_cases h4 : r = 4
    · subst r
      have h := hyperplane_replacement_count g (geometryBlocks_cover_four hK) s ht
      have hsum (t : List ℕ) : Nat.card (Σ b : Fin 4 → K, FrameFlag (g.frame b) t) =
          q ^ 16 * productFlag q 4 1 t := by
        rw [Nat.card_sigma]
        simp only [card_frameFlag, show ∀ b, Module.finrank F (g.frame b).1 = 4 from
          graphSpace_finrank hK, show ∀ b, (g.frame b).2.card = 1 from fun _ => card_singleton _,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcfg, Nat.cast_id]
        rfl
      rw [hsum, hsum, card_frameFlag, hdimA, hcardA, carrier_topFrame] at h
      have hre := congrArg (fun n : ℕ => (n : ℝ)) h
      push_cast [productFlag_real] at hre
      rw [coalescedFlag, witness]
      have hstep (d t : ℕ) : productFlag (q : ℝ) d t (4 :: s) =
          ∑ i ∈ range (4 + 1), gaussian (q : ℝ) d i * (Nat.choose t (4 - i) : ℝ) *
            productFlag (q : ℝ) i (4 - i) s := rfl
      rw [hstep 4 1, hstep 8 (q ^ 4)] at hre
      simp only [Finset.sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub] at hre ⊢
      have ha (i : ℕ) (hi : i ≤ 4) := auxChoose_real q i (hi.trans hq)
      rw [ha 4 (by decide), ha 3 (by decide), ha 2 (by decide)]
      have hgg : gaussian (q : ℝ) 4 4 = 1 := by norm_num [gaussian]
      have hc0 : Nat.choose 1 4 = 0 := by decide
      have hc1 : Nat.choose 1 3 = 0 := by decide
      have hc2 : Nat.choose 1 2 = 0 := by decide
      simp only [hc0, hc1, hc2, Nat.cast_zero, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one, Nat.cast_pow, mul_zero, zero_mul, mul_one, one_mul, zero_add, hgg] at hre
      split_ifs
      all_goals first | contradiction | linear_combination hre
    · have hu : ∀ i ∈ r :: s, i ≤ 3 := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact ht i hi
      rw [← carrier_topFrame (F := F) (V := K × K) (X := K), witness,
        card_lowFlatFlag g A _ hu, hdimA, hcardA, productFlag_real, productFlag, coalescedFlag]
      simp only [h4, ite_false]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [auxChoose_real q (r - i) (Nat.sub_le .. |>.trans (hr.trans hq))]

section Polynomial

variable {F₀ V X : Type} [Field F₀] [AddCommGroup V] [Module F₀ V]

/-- Number of flags with the given internal ranks in the lattice of flats. -/
def matroidFlag (M : Matroid (Point F₀ V X)) (s : List ℕ) : ℝ :=
  Nat.card (FlatFlag M M.E s)

/-- The dual Chow polynomial of the characteristic kernel in rank five.
The defining chain factors are the expanded CFH Propositions 4.6–4.7. -/
def matroidDualChow (M : Matroid (Point F₀ V X)) : ℝ[X] :=
  dualChow (fun s => C (matroidFlag M s)) Polynomial.X

/-- The dual right augmented Chow polynomial of the characteristic kernel in rank five. -/
def matroidDualAugmented (M : Matroid (Point F₀ V X)) : ℝ[X] :=
  dualRightAugmented (fun s => C (matroidFlag M s)) Polynomial.X

private def gammaQuartic (a b c : ℝ) : ℝ[X] :=
  C a * (1 + Polynomial.X) ^ 4 + C b * Polynomial.X * (1 + Polynomial.X) ^ 2 +
    C c * Polynomial.X ^ 2

private theorem gammaQuartic_degree {a b c : ℝ} (ha : a ≠ 0) :
    (gammaQuartic a b c).natDegree = 4 := by
  unfold gammaQuartic
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree
  · have h₁ : (C b * Polynomial.X * (1 + Polynomial.X) ^ 2).natDegree ≤ 3 := by compute_degree
    have h₂ : (C c * Polynomial.X ^ 2).natDegree ≤ 2 := by compute_degree
    rw [coeff_add_eq_left_of_lt (show _ < 4 from h₂.trans_lt (by decide)),
      coeff_add_eq_left_of_lt (show _ < 4 from h₁.trans_lt (by decide)), coeff_C_mul]
    have hm : Monic ((1 + Polynomial.X : ℝ[X]) ^ 4) := by
      rw [add_comm 1 Polynomial.X, ← C_1]
      exact (monic_X_add_C (1 : ℝ)).pow _
    have hdeg : ((1 + Polynomial.X : ℝ[X]) ^ 4).natDegree = 4 := by
      rw [add_comm 1 Polynomial.X, ← C_1, (monic_X_add_C (1 : ℝ)).natDegree_pow, natDegree_X_add_C]
    have hc := hm.coeff_natDegree
    conv at hc => enter [1, 2]; rw [hdeg]
    rw [hc, mul_one]
    exact ha

private theorem beta_C (f : List ℕ → ℝ) (s : List ℕ) :
    beta (fun t => C (f t)) s = C (beta f s) := by
  simp [beta, map_list_sum, List.map_map, Function.comp_def]

private theorem chow_eq_gamma (M : Matroid (Point F₀ V X)) :
    matroidDualChow M =
      gammaQuartic (gammaZero (matroidFlag M)) (gammaOne (matroidFlag M))
        (gammaTwo (matroidFlag M)) := by
  rw [matroidDualChow, dualChow_gamma]
  simp [gammaQuartic, gammaZero, gammaOne, gammaTwo, beta_C]

private theorem augmented_eq_gamma (M : Matroid (Point F₀ V X)) :
    matroidDualAugmented M = (1 + Polynomial.X) *
      gammaQuartic (gammaZero (matroidFlag M)) (gammaOneAug (matroidFlag M))
        (gammaTwoAug (matroidFlag M)) := by
  rw [matroidDualAugmented, dualRightAugmented_gamma]
  simp [gammaQuartic, gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug, beta_C]

end Polynomial

private theorem matchingFlags (hK : Module.finrank F K = 4)
    (hq : 4 ≤ Fintype.card F ^ 4) (s : List ℕ) (hs : s ∈ ranks) :
    matroidFlag (witness hK) s = coalescedFlag (Fintype.card F : ℝ) s := by
  change Nat.cast (Nat.card (FlatFlag (witness hK) (witness hK).E s)) = _
  rw [witness, coalescedMatroid_ground]
  apply flag_count hK hq s
  all_goals
    simp [ranks, signedSublists] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide

private theorem matchingGammas (hK : Module.finrank F K = 4)
    (hq : 4 ≤ Fintype.card F ^ 4) :
    let f := matroidFlag (witness hK)
    let g := coalescedFlag (Fintype.card F : ℝ)
    gammaZero f = gammaZero g ∧ gammaOne f = gammaOne g ∧ gammaTwo f = gammaTwo g ∧
      gammaOneAug f = gammaOneAug g ∧ gammaTwoAug f = gammaTwoAug g := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) [gammaZero, gammaOne, gammaTwo, gammaOneAug, gammaTwoAug,
      beta, signedSublists, matchingFlags hK hq]

theorem witness_root_properties (hK : Module.finrank F K = 4)
    (hq : 17 ≤ Fintype.card F) :
    let H := matroidDualChow (witness hK)
    let A := matroidDualAugmented (witness hK)
    H.natDegree = 4 ∧ (∀ x : ℝ, 0 < H.eval x) ∧
      A.natDegree = 5 ∧ (∀ x : ℝ, A.eval x = 0 ↔ x = -1) ∧
      A.derivative.eval (-1) ≠ 0 ∧ ¬ H.Splits ∧ ¬ A.Splits := by
  have hq' : 4 ≤ Fintype.card F ^ 4 :=
    (by decide : 4 ≤ (17 : ℕ) ^ 4).trans (Nat.pow_le_pow_left hq _)
  obtain ⟨h0, h1, h2, ha1, ha2⟩ := matchingGammas hK hq'
  let q : ℝ := Fintype.card F
  have hreal : 17 ≤ q := by dsimp [q]; exact_mod_cast hq
  let f := coalescedFlag q
  have hsign := gamma_signs q hreal
  have hpos0 : 0 < gammaZero f := by
    by_contra! hn
    have hm := mul_nonpos_of_nonpos_of_nonneg hn hsign.1.le
    nlinarith [hsign.2.2.1, sq_nonneg (gammaOne f)]
  dsimp only
  rw [chow_eq_gamma, augmented_eq_gamma, h0, h1, h2, ha1, ha2]
  have hhdeg := gammaQuartic_degree (b := gammaOne f) (c := gammaTwo f) hpos0.ne'
  have hadeg := gammaQuartic_degree (b := gammaOneAug f) (c := gammaTwoAug f) hpos0.ne'
  have hhpos (x : ℝ) : 0 < (gammaQuartic (gammaZero f) (gammaOne f) (gammaTwo f)).eval x := by
    have h := coalescedChow_pos q hreal x
    rw [dualChow_gamma] at h
    simpa [gammaQuartic, f] using h
  have hapos (x : ℝ) :
      0 < (gammaQuartic (gammaZero f) (gammaOneAug f) (gammaTwoAug f)).eval x := by
    simp only [gammaQuartic, eval_add, eval_mul, eval_C, eval_pow, eval_one, eval_X]
    exact positive_gamma_quartic hsign.2.1 hsign.2.2.2 x
  let Q := gammaQuartic (gammaZero f) (gammaOneAug f) (gammaTwoAug f)
  change _ ∧ _ ∧ ((1 + Polynomial.X) * Q).natDegree = 5 ∧
    (∀ x : ℝ, ((1 + Polynomial.X) * Q).eval x = 0 ↔ x = -1) ∧
      ((1 + Polynomial.X) * Q).derivative.eval (-1) ≠ 0 ∧
        ¬ (gammaQuartic (gammaZero f) (gammaOne f) (gammaTwo f)).Splits ∧
        ¬ ((1 + Polynomial.X) * Q).Splits
  have hQ : Q ≠ 0 := by
    intro he
    change Q.natDegree = 4 at hadeg
    simp [he] at hadeg
  have hlin : (1 + Polynomial.X : ℝ[X]) ≠ 0 := by
    rw [add_comm, ← C_1]
    exact (monic_X_add_C (1 : ℝ)).ne_zero
  refine ⟨hhdeg, hhpos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_mul hlin hQ, add_comm 1 Polynomial.X, ← C_1, natDegree_X_add_C]
    rw [hadeg]
  · intro x
    rw [eval_mul, mul_eq_zero, or_iff_left (hapos x).ne']
    simp only [eval_add, eval_one, eval_X]
    constructor <;> intro h <;> linarith
  · simpa [derivative_mul] using (hapos (-1)).ne'
  · intro hsplit
    obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero
      (degree_ne_of_natDegree_ne (by rw [hhdeg]; decide))
    exact (hhpos x).ne' hx
  · intro hsplit
    have hl : (1 + Polynomial.X : ℝ[X]).Splits := by
      rw [add_comm, ← C_1]
      exact Polynomial.Splits.X_add_C _
    have hs := (splits_mul_iff_right hlin hl).mp hsplit
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero
      (degree_ne_of_natDegree_ne (by rw [hadeg]; decide))
    exact (hapos x).ne' hx

/-- For every prime power at least 17, the coalesced projective geometry
refutes both assertions accompanying CFH Conjecture 7.3. -/
theorem counterexample_family (q : ℕ) (hprime : IsPrimePow q) (hq : 17 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K), Fintype.card F = q ∧ Module.finrank F K = 4 ∧
      ∃ M : Matroid (Point F (K × K) K),
        M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧
        (matroidDualChow M).natDegree = 4 ∧
        (∀ x : ℝ, 0 < (matroidDualChow M).eval x) ∧
        (matroidDualAugmented M).natDegree = 5 ∧
        (∀ x : ℝ, (matroidDualAugmented M).eval x = 0 ↔ x = -1) ∧
        (matroidDualAugmented M).derivative.eval (-1) ≠ 0 ∧
        ¬ (matroidDualChow M).Splits ∧ ¬ (matroidDualAugmented M).Splits := by
  obtain ⟨p, n, hp, hn, hpn⟩ := hprime
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p n
  let K := FiniteField.Extension F p 4
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have hF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne', hpn]
  have hK : Module.finrank F K = 4 := FiniteField.finrank_extension F p 4
  have hcardK : 5 ≤ Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := F), hK, hF]
    exact (by decide : 5 ≤ (17 : ℕ) ^ 4).trans (Nat.pow_le_pow_left hq _)
  refine ⟨F, K, inferInstance, inferInstance, ‹Fintype F›, ‹Fintype K›, inferInstance,
    hF, hK, witness hK, coalescedMatroid_ground _, witness_simple hK,
    witness_rank hK hcardK, witness_root_properties hK (hF ▸ hq)⟩

end
end CFHSource
end

open CaioloFerroniHoster Polynomial
open scoped Classical

theorem solution (q : ℕ) (hprime : IsPrimePow q) (hq : 17 ≤ q) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K), Fintype.card F = q ∧ Module.finrank F K = 4 ∧
      ∃ M : Matroid (Point F (K × K) K),
        M.E = Set.univ ∧ IsSimple M ∧ M.eRank = 5 ∧
        (matroidDualChow M).natDegree = 4 ∧
        (∀ x : ℝ, 0 < (matroidDualChow M).eval x) ∧
        (matroidDualAugmented M).natDegree = 5 ∧
        (∀ x : ℝ, (matroidDualAugmented M).eval x = 0 ↔ x = -1) ∧
        (matroidDualAugmented M).derivative.eval (-1) ≠ 0 ∧
        ¬ (matroidDualChow M).Splits ∧ ¬ (matroidDualAugmented M).Splits :=
  CFHSource.counterexample_family q hprime hq
