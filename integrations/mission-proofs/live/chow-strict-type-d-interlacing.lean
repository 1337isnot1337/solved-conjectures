import Mathlib
import Definitions.Def_Prove2MeChowStrictTypeD

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/Chow*.lean (ChowCone, ChowRefinement, ChowBase, ChowRowProperties,
ChowInitial, ChowRootSigns, ChowSignedPermutationsBasic, ChowSignedPermutationsParity,
ChowSignedPermutations, ChowStrictInterlacing, Chow), curated by OpenAI Codex and Cinna Davis,
who are credited with the deduction from Savage-Visontai and the strictness proof (coordination
issue #77). The question is from T. Chow, J. Math. Anal. Appl. (2022), Sections 2 and 5. Used under the MIT License:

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
in a `section`. Backport edits for Mathlib 0df444a: `ite_eq_left` / `ite_eq_right` written
`if_pos` / `if_neg` (and the `dite` analogues). No other change to the source. The namespace
`ChowBridge` and the final theorem `solution` are new: they prove that the platform's
`eulerian (r+2)` equals the repository's `typeDEulerian r` and read the roots off the factorizations
given by `typeD_consecutive_strict_interlacing`.
-/

-- ===== from lean/Conjectures/ChowCone.lean =====
section
/-!
# Ordered complex inequalities for the refined type-D recurrence

The recurrence preserves two explicit inequalities in the upper half-plane.
The preservation proof is algebraic: it expands each new imaginary part as
a sum of old ordered imaginary parts and nonnegative squared moduli.
-/


namespace Chow

open scoped BigOperators ComplexConjugate

/-- The two ordered inequalities used by the refined recurrence. The
diagonal is included, so nonnegative sums can be handled uniformly. -/
def OrderedCone {ι : Type*} [Preorder ι] (z : ℂ) (f : ι → ℂ) : Prop :=
  ∀ i j, i ≤ j →
    0 ≤ (f j * conj (f i)).im ∧
    0 ≤ (z * f i * conj (f j)).im

theorem orderedCone_sum_pair {ι : Type*} [Preorder ι]
    {z : ℂ} {f : ι → ℂ} (hf : OrderedCone z f) (s t : Finset ι)
    (hst : ∀ i ∈ s, ∀ j ∈ t, i ≤ j) :
    0 ≤ ((∑ j ∈ t, f j) * conj (∑ i ∈ s, f i)).im ∧
    0 ≤ (z * (∑ i ∈ s, f i) * conj (∑ j ∈ t, f j)).im := by
  constructor
  · have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ t, (f j * conj (f i)).im := by
      exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
        (hf i j (hst i hi j hj)).1
    simpa only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.im_sum] using h
  · have h : 0 ≤ ∑ j ∈ t, ∑ i ∈ s, (z * f i * conj (f j)).im := by
      exact Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun i hi =>
        (hf i j (hst i hi j hj)).2
    simpa only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.im_sum] using h

theorem cone_step_first_identity (z A B C : ℂ) :
    ((z * A + z * B + C) * conj (z * A + B + C)).im =
      Complex.normSq z * (B * conj A).im +
      (z * A * conj B).im + z.im * Complex.normSq B +
      (z * B * conj C).im + (C * conj B).im := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem cone_step_second_identity (z A B C : ℂ) :
    (z * (z * A + B + C) * conj (z * A + z * B + C)).im =
      z.im * Complex.normSq (z * A + C) +
      Complex.normSq z * (z * A * conj B).im +
      Complex.normSq z * (B * conj A).im +
      (z * B * conj C).im +
      Complex.normSq z * (C * conj B).im := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem cone_step {z A B C : ℂ} (hz : 0 ≤ z.im)
    (hAB : 0 ≤ (B * conj A).im ∧ 0 ≤ (z * A * conj B).im)
    (hBC : 0 ≤ (C * conj B).im ∧ 0 ≤ (z * B * conj C).im) :
    0 ≤ ((z * A + z * B + C) * conj (z * A + B + C)).im ∧
    0 ≤ (z * (z * A + B + C) * conj (z * A + z * B + C)).im := by
  constructor
  · rw [cone_step_first_identity]
    exact add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (Complex.normSq_nonneg z) hAB.1) hAB.2)
      (mul_nonneg hz (Complex.normSq_nonneg B))) hBC.2) hBC.1
  · rw [cone_step_second_identity]
    exact add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg hz (Complex.normSq_nonneg (z * A + C)))
        (mul_nonneg (Complex.normSq_nonneg z) hAB.2))
      (mul_nonneg (Complex.normSq_nonneg z) hAB.1)) hBC.2)
      (mul_nonneg (Complex.normSq_nonneg z) hBC.1)

/-- The evaluation-level cutoff recurrence. -/
noncomputable def cutValue {n : ℕ} (z : ℂ) (f : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, if i.val < k then z * f i else f i

theorem cutValue_pair {n : ℕ} {z : ℂ} (hz : 0 ≤ z.im)
    {f : Fin n → ℂ} (hf : OrderedCone z f) (k l : ℕ) (hkl : k ≤ l) :
    0 ≤ (cutValue z f l * conj (cutValue z f k)).im ∧
    0 ≤ (z * cutValue z f k * conj (cutValue z f l)).im := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => i.val < k
  let t : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i.val ∧ i.val < l
  let u : Finset (Fin n) := Finset.univ.filter fun i => l ≤ i.val
  let A := ∑ i ∈ s, f i
  let B := ∑ i ∈ t, f i
  let C := ∑ i ∈ u, f i
  have hAB : 0 ≤ (B * conj A).im ∧
      0 ≤ (z * A * conj B).im := by
    apply orderedCone_sum_pair hf s t
    intro i hi j hj
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hBC : 0 ≤ (C * conj B).im ∧
      0 ≤ (z * B * conj C).im := by
    apply orderedCone_sum_pair hf t u
    intro i hi j hj
    simp only [t, u, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hk : cutValue z f k = z * A + B + C := by
    dsimp [cutValue, A, B, C, s, t, u]
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hik : i.val < k
    · simp [hik, show ¬k ≤ i.val by omega, show ¬l ≤ i.val by omega]
    · by_cases hil : i.val < l
      · simp [hik, hil, show k ≤ i.val by omega, show ¬l ≤ i.val by omega]
      · simp [hik, hil, show k ≤ i.val by omega, show l ≤ i.val by omega]
  have hl : cutValue z f l = z * A + z * B + C := by
    dsimp [cutValue, A, B, C, s, t, u]
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hik : i.val < k
    · simp [hik, show i.val < l by omega, show ¬k ≤ i.val by omega,
        show ¬l ≤ i.val by omega]
    · by_cases hil : i.val < l
      · simp [hik, hil, show k ≤ i.val by omega, show ¬l ≤ i.val by omega]
      · simp [hik, hil, show k ≤ i.val by omega, show l ≤ i.val by omega]
  rw [hk, hl]
  exact cone_step hz hAB hBC

theorem orderedCone_cutValue {n m : ℕ} {z : ℂ} (hz : 0 ≤ z.im)
    {f : Fin n → ℂ} (hf : OrderedCone z f) (k : Fin m → ℕ) (hk : Monotone k) :
    OrderedCone z (fun i => cutValue z f (k i)) := by
  intro i j hij
  exact cutValue_pair hz hf (k i) (k j) (hk hij)

end Chow
end

-- ===== from lean/Conjectures/ChowRefinement.lean =====
section
/-!
# The type-D refined recurrence

Ranks start at two: `refinedRow r` is the row for rank `r + 2`.
The separate signed-permutation module proves that this recurrence enumerates
the literal source objects. No enumeration theorem is assumed here.
-/


namespace Chow

open Polynomial
open scoped BigOperators

noncomputable section

/-- The cutoff in the rank-`n` to rank-`n+1` recurrence. On the new row's
index range this is `ceil (n*i/(n+1))`, written without real division. -/
def cutoff (n i : ℕ) : ℕ := if i ≤ n then i else i - 1

theorem cutoff_monotone (n : ℕ) : Monotone (cutoff n) := by
  intro i j hij
  unfold cutoff
  split_ifs <;> omega

@[simp] theorem cutoff_zero (n : ℕ) : cutoff n 0 = 0 := by
  simp [cutoff]

theorem cutoff_le (n i : ℕ) (hi : i < 2 * (n + 1)) : cutoff n i ≤ 2 * n := by
  unfold cutoff
  split_ifs <;> omega

theorem cutoff_surjective (n : ℕ) (j : Fin (2 * n + 1)) :
    ∃ i : Fin (2 * (n + 1)), cutoff n i.val = j.val := by
  by_cases hj : j.val ≤ n
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    simp [cutoff, hj]
  · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
    simp [cutoff, show ¬j.val + 1 ≤ n by omega]

/-- One step of the refined recurrence, indexed in descending signed order. -/
def nextRow (n : ℕ) (f : Fin (2 * n) → ℝ[X])
    (i : Fin (2 * (n + 1))) : ℝ[X] :=
  ∑ j : Fin (2 * n), if j.val < cutoff n i.val then X * f j else f j

/-- The rank-two row `(2, 2X, 2X, 2X²)`. -/
def baseRow2 (i : Fin 4) : ℝ[X] :=
  if i.val = 0 then C 2 else if i.val = 3 then C 2 * X ^ 2 else C 2 * X

/-- The defining rank-two formula is exported in its original module. -/
theorem baseRow2_apply (i : Fin 4) : baseRow2 i =
    if i.val = 0 then C 2 else if i.val = 3 then C 2 * X ^ 2 else C 2 * X := by
  simp only [baseRow2]

/-- `refinedRow r` is the refinement at the actual rank `r+2`. -/
def refinedRow : (r : ℕ) → Fin (2 * (r + 2)) → ℝ[X]
  | 0 => baseRow2
  | r + 1 => nextRow (r + 2) (refinedRow r)

def totalRow (r : ℕ) : ℝ[X] := ∑ i, refinedRow r i

/-- The total-row formula is exported before downstream modules unfold it. -/
theorem totalRow_eq_sum (r : ℕ) : totalRow r = ∑ i, refinedRow r i := by
  simp only [totalRow]

@[simp] theorem refinedRow_zero (i : Fin 4) : refinedRow 0 i = baseRow2 i := by
  simp only [refinedRow]

@[simp] theorem refinedRow_succ (r : ℕ) (i : Fin (2 * (r + 1 + 2))) :
    refinedRow (r + 1) i = nextRow (r + 2) (refinedRow r) i := by
  simp only [refinedRow]

theorem nextRow_first (n : ℕ) (f : Fin (2 * n) → ℝ[X]) :
    nextRow n f ⟨0, by omega⟩ = ∑ j, f j := by
  simp [nextRow]

theorem refinedRow_first (r : ℕ) :
    refinedRow (r + 1) ⟨0, by omega⟩ = totalRow r := by
  exact nextRow_first (r + 2) (refinedRow r)

end

end Chow
end

-- ===== from lean/Conjectures/ChowBase.lean =====
section
/-!
# Exact rank-four certificates and all-rank ordered inequalities

Each rank-four certificate is an explicit polynomial identity expressing an
imaginary part as `Im z` times a sum of nonnegative squared moduli with
positive rational coefficients. Lean checks each identity by ring arithmetic.
The induction then uses the proved cutoff recurrence preservation theorem.
-/


namespace Chow

open Polynomial
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Complex evaluation of a real polynomial. -/
def ceval (P : ℝ[X]) (z : ℂ) : ℂ := (P.map Complex.ofRealHom).eval z

/-- The explicit rank-four row from the refined recurrence. -/
def baseRow4 (i : Fin 8) : ℝ[X] :=
  let v : ℝ[X] := X
  match i.val with
  | 0 => 2 * (v + 1) * (v ^ 2 + 10 * v + 1)
  | 1 => 4 * v * (v + 1) * (v + 5)
  | 2 => 2 * v * (3 * v ^ 2 + 14 * v + 7)
  | 3 => 2 * v * (5 * v ^ 2 + 14 * v + 5)
  | 4 => 2 * v * (5 * v ^ 2 + 14 * v + 5)
  | 5 => 2 * v * (7 * v ^ 2 + 14 * v + 3)
  | 6 => 4 * v * (v + 1) * (5 * v + 1)
  | _ => 2 * v * (v + 1) * (v ^ 2 + 10 * v + 1)

/-- The same explicit row evaluated at a complex point. -/
def baseValue4 (i : Fin 8) (v : ℂ) : ℂ :=
  match i.val with
  | 0 => 2 * (v + 1) * (v ^ 2 + 10 * v + 1)
  | 1 => 4 * v * (v + 1) * (v + 5)
  | 2 => 2 * v * (3 * v ^ 2 + 14 * v + 7)
  | 3 => 2 * v * (5 * v ^ 2 + 14 * v + 5)
  | 4 => 2 * v * (5 * v ^ 2 + 14 * v + 5)
  | 5 => 2 * v * (7 * v ^ 2 + 14 * v + 3)
  | 6 => 4 * v * (v + 1) * (5 * v + 1)
  | _ => 2 * v * (v + 1) * (v ^ 2 + 10 * v + 1)

theorem baseRow4_ceval (i : Fin 8) (z : ℂ) : ceval (baseRow4 i) z = baseValue4 i z := by
  fin_cases i <;> simp [ceval, baseRow4, baseValue4]

theorem refinedRow_two (i : Fin 8) : refinedRow 2 i = baseRow4 i := by
  fin_cases i <;> norm_num [refinedRow, nextRow, baseRow2, cutoff, baseRow4,
    Fin.sum_univ_succ, Polynomial.C_ofNat] <;> ring

private theorem base_pair_0_1 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 1 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 1 z)).im := by
  constructor
  · have h : (baseValue4 1 z * conj (baseValue4 0 z)).im =
        z.im * (40 * Complex.normSq (1 + (6 / 5) * z + (1 / 5) * z ^ 2) + (192 / 5) * Complex.normSq (z + z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + (6 / 5) * z + (1 / 5) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + z ^ 2))))
  · have h : (z * baseValue4 0 z * conj (baseValue4 1 z)).im =
        z.im * (392 * Complex.normSq (z + (54 / 49) * z ^ 2 + (5 / 49) * z ^ 3) + (192 / 49) * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (54 / 49) * z ^ 2 + (5 / 49) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))
private theorem base_pair_0_2 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 2 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 2 z)).im := by
  constructor
  · have h : (baseValue4 2 z * conj (baseValue4 0 z)).im =
        z.im * (28 * Complex.normSq (1 + 2 * z + (3 / 7) * z ^ 2) + 208 * Complex.normSq (z + (5 / 13) * z ^ 2) + (3648 / 91) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + 2 * z + (3 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 13) * z ^ 2)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 0 z * conj (baseValue4 2 z)).im =
        z.im * (252 * Complex.normSq (z + (74 / 63) * z ^ 2 + (1 / 9) * z ^ 3) + (10352 / 63) * Complex.normSq (z ^ 2 + (91 / 647) * z ^ 3) + (3648 / 647) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (74 / 63) * z ^ 2 + (1 / 9) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (91 / 647) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_0_3 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 3 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 3 z)).im := by
  constructor
  · have h : (baseValue4 3 z * conj (baseValue4 0 z)).im =
        z.im * (20 * Complex.normSq (1 + (14 / 5) * z + z ^ 2) + (1296 / 5) * Complex.normSq (z + (5 / 9) * z ^ 2) + 64 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + (14 / 5) * z + z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 9) * z ^ 2)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 0 z * conj (baseValue4 3 z)).im =
        z.im * (164 * Complex.normSq (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3) + (7056 / 41) * Complex.normSq (z ^ 2 + (9 / 49) * z ^ 3) + (576 / 49) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (9 / 49) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_0_4 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 4 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 4 z)).im := by
  constructor
  · have h : (baseValue4 4 z * conj (baseValue4 0 z)).im =
        z.im * (20 * Complex.normSq (1 + (14 / 5) * z + z ^ 2) + (1296 / 5) * Complex.normSq (z + (5 / 9) * z ^ 2) + 64 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + (14 / 5) * z + z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 9) * z ^ 2)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 0 z * conj (baseValue4 4 z)).im =
        z.im * (164 * Complex.normSq (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3) + (7056 / 41) * Complex.normSq (z ^ 2 + (9 / 49) * z ^ 3) + (576 / 49) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (9 / 49) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_0_5 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 5 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 5 z)).im := by
  constructor
  · have h : (baseValue4 5 z * conj (baseValue4 0 z)).im =
        z.im * (12 * Complex.normSq (1 + (14 / 3) * z + (7 / 3) * z ^ 2) + (752 / 3) * Complex.normSq (z + (31 / 47) * z ^ 2) + (3648 / 47) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + (14 / 3) * z + (7 / 3) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (31 / 47) * z ^ 2)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 0 z * conj (baseValue4 5 z)).im =
        z.im * (76 * Complex.normSq (z + (26 / 19) * z ^ 2 + (3 / 19) * z ^ 3) + (3376 / 19) * Complex.normSq (z ^ 2 + (47 / 211) * z ^ 3) + (3648 / 211) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (26 / 19) * z ^ 2 + (3 / 19) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (47 / 211) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_0_6 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 6 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 6 z)).im := by
  constructor
  · have h : (baseValue4 6 z * conj (baseValue4 0 z)).im =
        z.im * (8 * Complex.normSq (1 + 6 * z + 5 * z ^ 2) + 192 * Complex.normSq (z + z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + 6 * z + 5 * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + z ^ 2))))
  · have h : (z * baseValue4 0 z * conj (baseValue4 6 z)).im =
        z.im * (40 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + (192 / 5) * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))
private theorem base_pair_0_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 0 z)).im ∧
    0 ≤ (z * baseValue4 0 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 0 z)).im =
        z.im * (4 * Complex.normSq (1 + 11 * z + 11 * z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (mul_nonneg (by norm_num) (Complex.normSq_nonneg (1 + 11 * z + 11 * z ^ 2 + z ^ 3)))
  · have h : (z * baseValue4 0 z * conj (baseValue4 7 z)).im =
        z.im * (0) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (by norm_num)
private theorem base_pair_1_2 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 2 z * conj (baseValue4 1 z)).im ∧
    0 ≤ (z * baseValue4 1 z * conj (baseValue4 2 z)).im := by
  constructor
  · have h : (baseValue4 2 z * conj (baseValue4 1 z)).im =
        z.im * (224 * Complex.normSq (z + (2 / 7) * z ^ 2) + (96 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (2 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 1 z * conj (baseValue4 2 z)).im =
        z.im * (280 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + (1024 / 5) * Complex.normSq (z ^ 2 + (7 / 32) * z ^ 3) + 3 * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (7 / 32) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_1_3 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 3 z * conj (baseValue4 1 z)).im ∧
    0 ≤ (z * baseValue4 1 z * conj (baseValue4 3 z)).im := by
  constructor
  · have h : (baseValue4 3 z * conj (baseValue4 1 z)).im =
        z.im * (320 * Complex.normSq (z + (1 / 2) * z ^ 2) + 48 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (1 / 2) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 1 z * conj (baseValue4 3 z)).im =
        z.im * (200 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + 224 * Complex.normSq (z ^ 2 + (2 / 7) * z ^ 3) + (96 / 7) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (2 / 7) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_1_4 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 4 z * conj (baseValue4 1 z)).im ∧
    0 ≤ (z * baseValue4 1 z * conj (baseValue4 4 z)).im := by
  constructor
  · have h : (baseValue4 4 z * conj (baseValue4 1 z)).im =
        z.im * (320 * Complex.normSq (z + (1 / 2) * z ^ 2) + 48 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (1 / 2) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 1 z * conj (baseValue4 4 z)).im =
        z.im * (200 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + 224 * Complex.normSq (z ^ 2 + (2 / 7) * z ^ 3) + (96 / 7) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (2 / 7) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_1_5 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 5 z * conj (baseValue4 1 z)).im ∧
    0 ≤ (z * baseValue4 1 z * conj (baseValue4 5 z)).im := by
  constructor
  · have h : (baseValue4 5 z * conj (baseValue4 1 z)).im =
        z.im * (416 * Complex.normSq (z + (8 / 13) * z ^ 2) + (864 / 13) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (8 / 13) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 1 z * conj (baseValue4 5 z)).im =
        z.im * (120 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + (1216 / 5) * Complex.normSq (z ^ 2 + (13 / 38) * z ^ 3) + (432 / 19) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (13 / 38) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_1_6 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 6 z * conj (baseValue4 1 z)).im ∧
    0 ≤ (z * baseValue4 1 z * conj (baseValue4 6 z)).im := by
  constructor
  · have h : (baseValue4 6 z * conj (baseValue4 1 z)).im =
        z.im * (384 * Complex.normSq (z + z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + z ^ 2)))
  · have h : (z * baseValue4 1 z * conj (baseValue4 6 z)).im =
        z.im * (80 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + (384 / 5) * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))
private theorem base_pair_1_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 1 z)).im ∧
    0 ≤ (z * baseValue4 1 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 1 z)).im =
        z.im * (392 * Complex.normSq (z + (54 / 49) * z ^ 2 + (5 / 49) * z ^ 3) + (192 / 49) * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (54 / 49) * z ^ 2 + (5 / 49) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))
  · have h : (z * baseValue4 1 z * conj (baseValue4 7 z)).im =
        z.im * (40 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + (192 / 5) * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))
private theorem base_pair_2_3 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 3 z * conj (baseValue4 2 z)).im ∧
    0 ≤ (z * baseValue4 2 z * conj (baseValue4 3 z)).im := by
  constructor
  · have h : (baseValue4 3 z * conj (baseValue4 2 z)).im =
        z.im * (112 * Complex.normSq (z + (5 / 7) * z ^ 2) + (384 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 2 z * conj (baseValue4 3 z)).im =
        z.im * (140 * Complex.normSq (z + 2 * z ^ 2 + (3 / 7) * z ^ 3) + 144 * Complex.normSq (z ^ 2 + (1 / 3) * z ^ 3) + (128 / 7) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 2 * z ^ 2 + (3 / 7) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (1 / 3) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_2_4 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 4 z * conj (baseValue4 2 z)).im ∧
    0 ≤ (z * baseValue4 2 z * conj (baseValue4 4 z)).im := by
  constructor
  · have h : (baseValue4 4 z * conj (baseValue4 2 z)).im =
        z.im * (112 * Complex.normSq (z + (5 / 7) * z ^ 2) + (384 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 2 z * conj (baseValue4 4 z)).im =
        z.im * (140 * Complex.normSq (z + 2 * z ^ 2 + (3 / 7) * z ^ 3) + 144 * Complex.normSq (z ^ 2 + (1 / 3) * z ^ 3) + (128 / 7) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 2 * z ^ 2 + (3 / 7) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (1 / 3) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_2_5 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 5 z * conj (baseValue4 2 z)).im ∧
    0 ≤ (z * baseValue4 2 z * conj (baseValue4 5 z)).im := by
  constructor
  · have h : (baseValue4 5 z * conj (baseValue4 2 z)).im =
        z.im * (224 * Complex.normSq (z + (5 / 7) * z ^ 2) + (768 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 2 z * conj (baseValue4 5 z)).im =
        z.im * (84 * Complex.normSq (z + 2 * z ^ 2 + (3 / 7) * z ^ 3) + 288 * Complex.normSq (z ^ 2 + (1 / 3) * z ^ 3) + (256 / 7) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 2 * z ^ 2 + (3 / 7) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (1 / 3) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_2_6 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 6 z * conj (baseValue4 2 z)).im ∧
    0 ≤ (z * baseValue4 2 z * conj (baseValue4 6 z)).im := by
  constructor
  · have h : (baseValue4 6 z * conj (baseValue4 2 z)).im =
        z.im * (224 * Complex.normSq (z + (8 / 7) * z ^ 2) + (864 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (8 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 2 z * conj (baseValue4 6 z)).im =
        z.im * (56 * Complex.normSq (z + 2 * z ^ 2 + (3 / 7) * z ^ 3) + 192 * Complex.normSq (z ^ 2 + (1 / 2) * z ^ 3) + (432 / 7) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 2 * z ^ 2 + (3 / 7) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (1 / 2) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_2_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 2 z)).im ∧
    0 ≤ (z * baseValue4 2 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 2 z)).im =
        z.im * (252 * Complex.normSq (z + (74 / 63) * z ^ 2 + (1 / 9) * z ^ 3) + (10352 / 63) * Complex.normSq (z ^ 2 + (91 / 647) * z ^ 3) + (3648 / 647) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (74 / 63) * z ^ 2 + (1 / 9) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (91 / 647) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
  · have h : (z * baseValue4 2 z * conj (baseValue4 7 z)).im =
        z.im * (28 * Complex.normSq (z + 2 * z ^ 2 + (3 / 7) * z ^ 3) + 208 * Complex.normSq (z ^ 2 + (5 / 13) * z ^ 3) + (3648 / 91) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 2 * z ^ 2 + (3 / 7) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (5 / 13) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_3_4 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 4 z * conj (baseValue4 3 z)).im ∧
    0 ≤ (z * baseValue4 3 z * conj (baseValue4 4 z)).im := by
  constructor
  · have h : (baseValue4 4 z * conj (baseValue4 3 z)).im =
        z.im * (0) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (by norm_num)
  · have h : (z * baseValue4 3 z * conj (baseValue4 4 z)).im =
        z.im * (100 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3)))
private theorem base_pair_3_5 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 5 z * conj (baseValue4 3 z)).im ∧
    0 ≤ (z * baseValue4 3 z * conj (baseValue4 5 z)).im := by
  constructor
  · have h : (baseValue4 5 z * conj (baseValue4 3 z)).im =
        z.im * (112 * Complex.normSq (z + (5 / 7) * z ^ 2) + (384 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 3 z * conj (baseValue4 5 z)).im =
        z.im * (60 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3) + (1168 / 5) * Complex.normSq (z ^ 2 + (35 / 73) * z ^ 3) + (1920 / 73) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (35 / 73) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_3_6 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 6 z * conj (baseValue4 3 z)).im ∧
    0 ≤ (z * baseValue4 3 z * conj (baseValue4 6 z)).im := by
  constructor
  · have h : (baseValue4 6 z * conj (baseValue4 3 z)).im =
        z.im * (128 * Complex.normSq (z + (5 / 4) * z ^ 2) + 120 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 4) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 3 z * conj (baseValue4 6 z)).im =
        z.im * (40 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3) + (992 / 5) * Complex.normSq (z ^ 2 + (20 / 31) * z ^ 3) + (2400 / 31) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (20 / 31) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_3_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 3 z)).im ∧
    0 ≤ (z * baseValue4 3 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 3 z)).im =
        z.im * (164 * Complex.normSq (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3) + (7056 / 41) * Complex.normSq (z ^ 2 + (9 / 49) * z ^ 3) + (576 / 49) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (9 / 49) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
  · have h : (z * baseValue4 3 z * conj (baseValue4 7 z)).im =
        z.im * (20 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3) + (1296 / 5) * Complex.normSq (z ^ 2 + (5 / 9) * z ^ 3) + 64 * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (5 / 9) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_4_5 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 5 z * conj (baseValue4 4 z)).im ∧
    0 ≤ (z * baseValue4 4 z * conj (baseValue4 5 z)).im := by
  constructor
  · have h : (baseValue4 5 z * conj (baseValue4 4 z)).im =
        z.im * (112 * Complex.normSq (z + (5 / 7) * z ^ 2) + (384 / 7) * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 7) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 4 z * conj (baseValue4 5 z)).im =
        z.im * (60 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3) + (1168 / 5) * Complex.normSq (z ^ 2 + (35 / 73) * z ^ 3) + (1920 / 73) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (35 / 73) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_4_6 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 6 z * conj (baseValue4 4 z)).im ∧
    0 ≤ (z * baseValue4 4 z * conj (baseValue4 6 z)).im := by
  constructor
  · have h : (baseValue4 6 z * conj (baseValue4 4 z)).im =
        z.im * (128 * Complex.normSq (z + (5 / 4) * z ^ 2) + 120 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (5 / 4) * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 4 z * conj (baseValue4 6 z)).im =
        z.im * (40 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3) + (992 / 5) * Complex.normSq (z ^ 2 + (20 / 31) * z ^ 3) + (2400 / 31) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (20 / 31) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_4_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 4 z)).im ∧
    0 ≤ (z * baseValue4 4 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 4 z)).im =
        z.im * (164 * Complex.normSq (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3) + (7056 / 41) * Complex.normSq (z ^ 2 + (9 / 49) * z ^ 3) + (576 / 49) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (50 / 41) * z ^ 2 + (5 / 41) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (9 / 49) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
  · have h : (z * baseValue4 4 z * conj (baseValue4 7 z)).im =
        z.im * (20 * Complex.normSq (z + (14 / 5) * z ^ 2 + z ^ 3) + (1296 / 5) * Complex.normSq (z ^ 2 + (5 / 9) * z ^ 3) + 64 * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 5) * z ^ 2 + z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (5 / 9) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_5_6 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 6 z * conj (baseValue4 5 z)).im ∧
    0 ≤ (z * baseValue4 5 z * conj (baseValue4 6 z)).im := by
  constructor
  · have h : (baseValue4 6 z * conj (baseValue4 5 z)).im =
        z.im * (32 * Complex.normSq (z + 2 * z ^ 2) + 96 * Complex.normSq (z ^ 2)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 2 * z ^ 2))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2))))
  · have h : (z * baseValue4 5 z * conj (baseValue4 6 z)).im =
        z.im * (24 * Complex.normSq (z + (14 / 3) * z ^ 2 + (7 / 3) * z ^ 3) + (256 / 3) * Complex.normSq (z ^ 2 + (7 / 8) * z ^ 3) + 84 * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 3) * z ^ 2 + (7 / 3) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (7 / 8) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_5_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 5 z)).im ∧
    0 ≤ (z * baseValue4 5 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 5 z)).im =
        z.im * (76 * Complex.normSq (z + (26 / 19) * z ^ 2 + (3 / 19) * z ^ 3) + (3376 / 19) * Complex.normSq (z ^ 2 + (47 / 211) * z ^ 3) + (3648 / 211) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (26 / 19) * z ^ 2 + (3 / 19) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (47 / 211) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
  · have h : (z * baseValue4 5 z * conj (baseValue4 7 z)).im =
        z.im * (12 * Complex.normSq (z + (14 / 3) * z ^ 2 + (7 / 3) * z ^ 3) + (752 / 3) * Complex.normSq (z ^ 2 + (31 / 47) * z ^ 3) + (3648 / 47) * Complex.normSq (z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (14 / 3) * z ^ 2 + (7 / 3) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + (31 / 47) * z ^ 3)))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 3))))
private theorem base_pair_6_7 (z : ℂ) (hz : 0 ≤ z.im) :
    0 ≤ (baseValue4 7 z * conj (baseValue4 6 z)).im ∧
    0 ≤ (z * baseValue4 6 z * conj (baseValue4 7 z)).im := by
  constructor
  · have h : (baseValue4 7 z * conj (baseValue4 6 z)).im =
        z.im * (40 * Complex.normSq (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3) + (192 / 5) * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + (6 / 5) * z ^ 2 + (1 / 5) * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))
  · have h : (z * baseValue4 6 z * conj (baseValue4 7 z)).im =
        z.im * (8 * Complex.normSq (z + 6 * z ^ 2 + 5 * z ^ 3) + 192 * Complex.normSq (z ^ 2 + z ^ 3)) := by
      norm_num [baseValue4, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, pow_succ]
      ring
    rw [h]
    exact mul_nonneg hz (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z + 6 * z ^ 2 + 5 * z ^ 3))) (mul_nonneg (by norm_num) (Complex.normSq_nonneg (z ^ 2 + z ^ 3))))

theorem baseValue4_orderedCone (z : ℂ) (hz : 0 ≤ z.im) :
    OrderedCone z (fun i => baseValue4 i z) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact base_pair_0_1 z hz
    · exact base_pair_0_2 z hz
    · exact base_pair_0_3 z hz
    · exact base_pair_0_4 z hz
    · exact base_pair_0_5 z hz
    · exact base_pair_0_6 z hz
    · exact base_pair_0_7 z hz
    · exact base_pair_1_2 z hz
    · exact base_pair_1_3 z hz
    · exact base_pair_1_4 z hz
    · exact base_pair_1_5 z hz
    · exact base_pair_1_6 z hz
    · exact base_pair_1_7 z hz
    · exact base_pair_2_3 z hz
    · exact base_pair_2_4 z hz
    · exact base_pair_2_5 z hz
    · exact base_pair_2_6 z hz
    · exact base_pair_2_7 z hz
    · exact base_pair_3_4 z hz
    · exact base_pair_3_5 z hz
    · exact base_pair_3_6 z hz
    · exact base_pair_3_7 z hz
    · exact base_pair_4_5 z hz
    · exact base_pair_4_6 z hz
    · exact base_pair_4_7 z hz
    · exact base_pair_5_6 z hz
    · exact base_pair_5_7 z hz
    · exact base_pair_6_7 z hz
  · constructor
    · simp [Complex.mul_im, mul_comm]
    · have h : (z * baseValue4 i z * conj (baseValue4 i z)).im =
          z.im * Complex.normSq (baseValue4 i z) := by
        simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        ring
      rw [h]
      exact mul_nonneg hz (Complex.normSq_nonneg _)

theorem ceval_nextRow (n : ℕ) (f : Fin (2 * n) → ℝ[X])
    (i : Fin (2 * (n + 1))) (z : ℂ) :
    ceval (nextRow n f i) z = cutValue z (fun j => ceval (f j) z) (cutoff n i.val) := by
  simp [ceval, nextRow, cutValue, Polynomial.map_sum, Polynomial.eval_finsetSum, apply_ite]

theorem refinedRow_orderedCone (r : ℕ) (hr : 2 ≤ r) (z : ℂ) (hz : 0 ≤ z.im) :
    OrderedCone z (fun i => ceval (refinedRow r i) z) := by
  induction r, hr using Nat.le_induction with
  | base => simpa only [refinedRow_two, baseRow4_ceval] using baseValue4_orderedCone z hz
  | succ r hr ih =>
    have hcut : Monotone (fun i : Fin (2 * (r + 2 + 1)) => cutoff (r + 2) i.val) := by
      intro i j hij
      exact cutoff_monotone (r + 2) hij
    simpa only [refinedRow_succ, ceval_nextRow] using orderedCone_cutValue hz ih _ hcut

end

end Chow
end

-- ===== from lean/Conjectures/ChowRowProperties.lean =====
section
/-!
# Positivity, degree, and absence of a common refined-row zero

These facts follow directly from the full recurrence. In particular, the
absence of a common zero is proved at every complex point and every rank.
-/


namespace Chow

open Polynomial
open scoped BigOperators

theorem ceval_ofReal (P : ℝ[X]) (x : ℝ) : ceval P (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  exact Polynomial.eval_map_apply (p := P) Complex.ofRealHom x

theorem refinedRow_coeff_nonneg (r : ℕ) (i : Fin (2 * (r + 2))) (k : ℕ) :
    0 ≤ (refinedRow r i).coeff k := by
  induction r generalizing k with
  | zero =>
    fin_cases i <;> simp [refinedRow, baseRow2, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
      <;> positivity
  | succ r ih =>
    simp only [refinedRow_succ, nextRow, finsetSum_coeff]
    apply Finset.sum_nonneg
    intro j hj
    split_ifs
    · cases k with
      | zero => simp
      | succ k => simpa only [coeff_X_mul] using ih j k
    · exact ih j k

theorem totalRow_coeff_nonneg (r k : ℕ) : 0 ≤ (totalRow r).coeff k := by
  simp only [totalRow, finsetSum_coeff]
  exact Finset.sum_nonneg fun i _ => refinedRow_coeff_nonneg r i k

theorem refinedRow_natDegree_le (r : ℕ) (i : Fin (2 * (r + 2))) :
    (refinedRow r i).natDegree ≤ r + 2 := by
  induction r with
  | zero =>
    fin_cases i <;> norm_num [refinedRow, baseRow2, Polynomial.C_ofNat]
  | succ r ih =>
    change (nextRow (r + 2) (refinedRow r) i).natDegree ≤ r + 1 + 2
    apply natDegree_sum_le_of_forall_le
    intro j hj
    split_ifs
    · have hj' := ih j
      exact natDegree_mul_le.trans (by simp only [natDegree_X]; omega)
    · exact (ih j).trans (by omega)

theorem totalRow_natDegree_le (r : ℕ) : (totalRow r).natDegree ≤ r + 2 := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => refinedRow_natDegree_le r i

theorem nextRow_last (n : ℕ) (f : Fin (2 * n) → ℝ[X]) :
    nextRow n f ⟨2 * n + 1, by omega⟩ = X * ∑ j, f j := by
  have hcut : cutoff n (2 * n + 1) = 2 * n := by
    simp [cutoff, show ¬2 * n + 1 ≤ n by omega]
  simp only [nextRow, hcut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_pos j.isLt]

theorem refinedRow_last (r : ℕ) :
    refinedRow (r + 1) ⟨2 * (r + 2) + 1, by omega⟩ = X * totalRow r :=
  nextRow_last (r + 2) (refinedRow r)

theorem totalRow_top_coeff_pos (r : ℕ) : 0 < (totalRow r).coeff (r + 2) := by
  induction r with
  | zero => norm_num [totalRow, refinedRow, baseRow2, Fin.sum_univ_succ]
  | succ r ih =>
    let i : Fin (2 * (r + 1 + 2)) := ⟨2 * (r + 2) + 1, by omega⟩
    have hi : 0 < (refinedRow (r + 1) i).coeff (r + 1 + 2) := by
      rw [show refinedRow (r + 1) i = X * totalRow r from refinedRow_last r]
      simpa only [coeff_X_mul] using ih
    apply hi.trans_le
    simp only [totalRow, finsetSum_coeff]
    exact Finset.single_le_sum (fun j _ => refinedRow_coeff_nonneg (r + 1) j _)
      (Finset.mem_univ i)

theorem totalRow_natDegree (r : ℕ) : (totalRow r).natDegree = r + 2 := by
  exact (totalRow_natDegree_le r).antisymm
    (le_natDegree_of_ne_zero (totalRow_top_coeff_pos r).ne')

theorem totalRow_leadingCoeff_pos (r : ℕ) : 0 < (totalRow r).leadingCoeff := by
  simpa only [leadingCoeff, totalRow_natDegree] using totalRow_top_coeff_pos r

theorem totalRow_eval_zero_pos (r : ℕ) : 0 < (totalRow r).eval 0 := by
  rw [← coeff_zero_eq_eval_zero]
  induction r with
  | zero => norm_num [totalRow, refinedRow, baseRow2, Fin.sum_univ_succ]
  | succ r ih =>
    let i : Fin (2 * (r + 1 + 2)) := ⟨0, by omega⟩
    have hi : 0 < (refinedRow (r + 1) i).coeff 0 := by
      rw [show refinedRow (r + 1) i = totalRow r from refinedRow_first r]
      exact ih
    apply hi.trans_le
    simp only [totalRow, finsetSum_coeff]
    exact Finset.single_le_sum (fun j _ => refinedRow_coeff_nonneg (r + 1) j 0)
      (Finset.mem_univ i)

theorem refinedRow_eval_one_pos (r : ℕ) (i : Fin (2 * (r + 2))) :
    0 < (refinedRow r i).eval 1 := by
  induction r with
  | zero => fin_cases i <;> norm_num [refinedRow, baseRow2]
  | succ r ih =>
    simp only [refinedRow_succ, nextRow, eval_finsetSum]
    simp only [apply_ite, eval_mul, eval_X, one_mul, ite_self]
    exact Finset.sum_pos (fun j _ => ih j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

theorem cutValue_succ {n : ℕ} (z : ℂ) (f : Fin n → ℂ) (k : Fin n) :
    cutValue z f (k.val + 1) - cutValue z f k.val = (z - 1) * f k := by
  classical
  simp only [cutValue, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp
    ring
  · intro i hi hik
    have hval : i.val ≠ k.val := fun h => hik (Fin.ext h)
    by_cases hil : i.val < k.val
    · simp [hil, show i.val < k.val + 1 by omega]
    · simp [hil, show ¬i.val < k.val + 1 by omega]
  · simp

theorem refinedRow_no_common_zero (r : ℕ) (z : ℂ) :
    ∃ i : Fin (2 * (r + 2)), ceval (refinedRow r i) z ≠ 0 := by
  classical
  induction r with
  | zero =>
    refine ⟨0, ?_⟩
    norm_num [refinedRow, baseRow2, ceval]
  | succ r ih =>
    by_contra h
    push Not at h
    by_cases hz : z = 1
    · subst z
      have hzero := h ⟨0, by omega⟩
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ceval_ofReal] at hzero
      have hreal : (refinedRow (r + 1) ⟨0, by omega⟩).eval 1 = 0 :=
        Complex.ofReal_eq_zero.mp hzero
      exact (refinedRow_eval_one_pos (r + 1) ⟨0, by omega⟩).ne' hreal
    · obtain ⟨j, hj⟩ := ih
      obtain ⟨a, ha⟩ := cutoff_surjective (r + 2) ⟨j.val, by omega⟩
      obtain ⟨b, hb⟩ := cutoff_surjective (r + 2) ⟨j.val + 1, by omega⟩
      have hA := h a
      have hB := h b
      simp only [refinedRow_succ, ceval_nextRow, ha, hb] at hA hB
      have heq := cutValue_succ z (fun i => ceval (refinedRow r i) z) j
      rw [hA, hB, sub_self] at heq
      exact hj ((mul_eq_zero.mp heq.symm).resolve_left (sub_ne_zero.mpr hz))

end Chow
end

-- ===== from lean/Conjectures/ChowInitial.lean =====
section
/-!
# The exact rank-two and rank-three starting polynomials
-/


namespace Chow

open Polynomial
open scoped BigOperators

noncomputable def rankThreeRoots (i : Fin 3) : ℝ :=
  if i.val = 0 then -5 - 2 * Real.sqrt 6
  else if i.val = 1 then -1 else -5 + 2 * Real.sqrt 6

theorem rankThreeRoots_strictMono : StrictMono rankThreeRoots := by
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (6 : ℝ)
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [rankThreeRoots] <;> nlinarith

theorem rankThreeRoots_neg (i : Fin 3) : rankThreeRoots i < 0 := by
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (6 : ℝ)
  fin_cases i <;> norm_num [rankThreeRoots] <;> nlinarith

theorem totalRow_zero_explicit : totalRow 0 = 2 * (X + 1) ^ 2 := by
  norm_num [totalRow, refinedRow, baseRow2, Fin.sum_univ_succ, Polynomial.C_ofNat]
  ring

theorem totalRow_one_explicit : totalRow 1 = 2 * (X + 1) * (X ^ 2 + 10 * X + 1) := by
  norm_num [totalRow, refinedRow, nextRow, baseRow2, cutoff, Fin.sum_univ_succ,
    Polynomial.C_ofNat]
  ring

theorem rankThreeRoots_product :
    (∏ i : Fin 3, (X - C (rankThreeRoots i))) = (X + 1) * (X ^ 2 + 10 * X + 1) := by
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hC : (C (Real.sqrt 6) : ℝ[X]) ^ 2 = 6 := by
    rw [← map_pow, hs]
    norm_num [Polynomial.C_ofNat]
  norm_num [rankThreeRoots, Fin.prod_univ_succ, map_add, map_sub, map_mul,
    map_neg, Polynomial.C_ofNat]
  ring_nf
  rw [hC]
  ring

theorem totalRow_one_roots :
    totalRow 1 = C (totalRow 1).leadingCoeff * ∏ i : Fin 3, (X - C (rankThreeRoots i)) := by
  have hf : totalRow 1 = C 2 * ∏ i : Fin 3, (X - C (rankThreeRoots i)) := by
    rw [rankThreeRoots_product, totalRow_one_explicit]
    norm_num [Polynomial.C_ofNat]
    ring
  have hl : (totalRow 1).leadingCoeff = 2 := by
    rw [hf]
    exact (monic_prod_X_sub_C rankThreeRoots Finset.univ).leadingCoeff_C_mul 2
  rw [hl]
  exact hf

theorem totalRow_zero_roots :
    totalRow 0 = C (totalRow 0).leadingCoeff * ∏ _i : Fin 2, (X - C (-1 : ℝ)) := by
  have hf : totalRow 0 = C 2 * ∏ _i : Fin 2, (X - C (-1 : ℝ)) := by
    rw [totalRow_zero_explicit]
    norm_num [Fin.prod_univ_succ, Polynomial.C_ofNat]
  have hl : (totalRow 0).leadingCoeff = 2 := by
    rw [hf]
    exact (monic_prod_X_sub_C (fun _i : Fin 2 => (-1 : ℝ)) Finset.univ).leadingCoeff_C_mul 2
  rw [hl]
  exact hf

theorem initial_weak_interlacing (i : Fin 2) :
    rankThreeRoots i.castSucc ≤ -1 ∧ -1 ≤ rankThreeRoots i.succ := by
  have hs : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (6 : ℝ)
  fin_cases i <;> norm_num [rankThreeRoots] <;> nlinarith

end Chow
end

-- ===== from lean/Conjectures/ChowRootSigns.lean =====
section
/-!
# Real-root signs from the ordered complex inequalities

At a real root `a`, write `p = (X-a) r` and approach `a` from the upper
half-plane. The imaginary-part inequality becomes a real-part inequality;
continuity gives `q(a) p'(a) ≤ 0`. The proved absence of a common refined-row
zero makes the corresponding inequality for the next total strict.
-/


namespace Chow

open Polynomial Filter
open scoped BigOperators ComplexConjugate Topology

theorem imaginary_factor_identity (u v : ℂ) (t : ℝ) :
    (u * conj ((t : ℂ) * Complex.I * v)).im =
      -t * (u * conj v).re := by
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

theorem cone_root_sign (p q : ℝ[X]) (a : ℝ) (ha : p.eval a = 0)
    (hcone : ∀ z : ℂ, 0 < z.im → 0 ≤ (ceval q z * conj (ceval p z)).im) :
    q.eval a * p.derivative.eval a ≤ 0 := by
  obtain ⟨r, hr⟩ := (Polynomial.dvd_iff_isRoot.mpr ha : X - C a ∣ p)
  have hder : p.derivative.eval a = r.eval a := by
    simp [hr, derivative_mul]
  let F : ℝ → ℝ := fun t =>
    (ceval q ((a : ℂ) + (t : ℂ) * Complex.I) *
      conj (ceval r ((a : ℂ) + (t : ℂ) * Complex.I))).re
  have hF : Continuous F := by
    dsimp [F, ceval]
    fun_prop
  have hnonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ≤ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h := hcone ((a : ℂ) + (t : ℂ) * Complex.I) (by simpa using ht')
    have hfactor : ceval p ((a : ℂ) + (t : ℂ) * Complex.I) =
        (t : ℂ) * Complex.I * ceval r ((a : ℂ) + (t : ℂ) * Complex.I) := by
      simp [ceval, hr]
    rw [hfactor, imaginary_factor_identity] at h
    have hmul : t * F t ≤ 0 := by
      dsimp [F]
      linarith
    exact nonpos_of_mul_nonpos_right hmul ht'
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hlim hnonpos
  rw [hder]
  simpa [F, ceval_ofReal] using h

theorem refinedRow_sign_at_total_root (r : ℕ) (hr : 1 ≤ r) (a : ℝ)
    (ha : (totalRow r).eval a = 0) (hder : (totalRow r).derivative.eval a ≠ 0) :
    (totalRow (r + 1)).eval a * (totalRow r).derivative.eval a < 0 := by
  have hsign (j : Fin (2 * (r + 1 + 2))) :
      (refinedRow (r + 1) j).eval a * (totalRow r).derivative.eval a ≤ 0 := by
    apply cone_root_sign (totalRow r) (refinedRow (r + 1) j) a ha
    intro z hz
    have h := (refinedRow_orderedCone (r + 1) (by omega) z hz.le)
      ⟨0, by omega⟩ j (by simp)
    simpa only [refinedRow_first] using h.1
  obtain ⟨j, hj⟩ := refinedRow_no_common_zero (r + 1) (a : ℂ)
  rw [ceval_ofReal] at hj
  have hj' : (refinedRow (r + 1) j).eval a ≠ 0 := by
    exact fun h => hj (by rw [h]; simp)
  have hstrict : (refinedRow (r + 1) j).eval a *
      (totalRow r).derivative.eval a < 0 :=
    lt_of_le_of_ne (hsign j) (mul_ne_zero hj' hder)
  have hsum : (∑ i, (refinedRow (r + 1) i).eval a *
      (totalRow r).derivative.eval a) < ∑ _i : Fin (2 * (r + 1 + 2)), (0 : ℝ) :=
    Finset.sum_lt_sum (fun i _ => hsign i) ⟨j, Finset.mem_univ j, hstrict⟩
  simpa [totalRow, eval_finsetSum, Finset.sum_mul] using hsum

end Chow
end

-- ===== from lean/Conjectures/ChowSignedPermutationsBasic.lean =====
section
/-!
# Literal signed permutations for Chow's conjecture

A signed permutation consists of a permutation of the absolute values and
one Boolean sign at each position. `true` means negative. The integer window
and the type-D descent statistic below are the source definitions.

Appending a last letter inserts its absolute value into the ordered alphabet.
The ordered insertion preserves comparisons and the sign of the sum of the
first two entries; this is the combinatorial basis of the refined recurrence.
-/


namespace Chow

open Polynomial
open scoped BigOperators

abbrev SignedLetter (n : ℕ) := Fin n × Bool

abbrev SignedPermutation (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The actual nonzero signed integer represented by an absolute value and sign. -/
def letterValue {n : ℕ} (a : SignedLetter n) : ℤ :=
  if a.2 then -((a.1.val : ℤ) + 1) else (a.1.val : ℤ) + 1

def negLetter {n : ℕ} (a : SignedLetter n) : SignedLetter n := (a.1, !a.2)

@[simp] theorem letterValue_negLetter {n : ℕ} (a : SignedLetter n) :
    letterValue (negLetter a) = -letterValue a := by
  rcases a with ⟨a, b⟩
  cases b <;> simp [letterValue, negLetter]

theorem letterValue_ne_zero {n : ℕ} (a : SignedLetter n) : letterValue a ≠ 0 := by
  rcases a with ⟨a, b⟩
  cases b <;> simp [letterValue] <;> omega

@[simp] theorem letterValue_neg_iff {n : ℕ} (a : SignedLetter n) :
    letterValue a < 0 ↔ a.2 = true := by
  rcases a with ⟨a, b⟩
  cases b <;> simp [letterValue] <;> omega

@[simp] theorem letterValue_natAbs {n : ℕ} (a : SignedLetter n) :
    (letterValue a).natAbs = a.1.val + 1 := by
  rcases a with ⟨a, b⟩
  have hcast : (a.val : ℤ) + 1 = ((a.val + 1 : ℕ) : ℤ) := by omega
  cases b <;> simp only [letterValue, Bool.false_eq_true, ite_false, ite_true,
    hcast, Int.natAbs_neg, Int.natAbs_natCast]

def entry {n : ℕ} (σ : SignedPermutation n) (i : Fin n) : ℤ :=
  letterValue (σ.1 i, σ.2 i)

/-- Every absolute value `1,...,n` occurs exactly once in the integer window. -/
theorem entry_natAbs {n : ℕ} (σ : SignedPermutation n) (i : Fin n) :
    (entry σ i).natAbs = (σ.1 i).val + 1 := letterValue_natAbs _

theorem entry_natAbs_injective {n : ℕ} (σ : SignedPermutation n) :
    Function.Injective (fun i => (entry σ i).natAbs) := by
  intro i j h
  simp only [entry_natAbs, Nat.add_right_cancel_iff] at h
  exact σ.1.injective (Fin.ext h)

/-- The source statistic at rank `r+2`, with no recurrence in its definition. -/
def desD (r : ℕ) (σ : SignedPermutation (r + 2)) : ℕ :=
  (if entry σ 0 + entry σ 1 < 0 then 1 else 0) +
    ∑ i : Fin (r + 1), if entry σ i.castSucc > entry σ i.succ then 1 else 0

def negativeCount {n : ℕ} (σ : SignedPermutation n) : ℕ :=
  (Finset.univ.filter (fun i => σ.2 i = true)).card

theorem negativeCount_eq_window {n : ℕ} (σ : SignedPermutation n) :
    negativeCount σ = (Finset.univ.filter (fun i => entry σ i < 0)).card := by
  simp [negativeCount, entry]

noncomputable def allSignedEulerian (r : ℕ) : ℝ[X] :=
  ∑ σ : SignedPermutation (r + 2), X ^ desD r σ

/-- The ordinary type-D Eulerian polynomial, at actual rank `r+2`. -/
noncomputable def typeDEulerian (r : ℕ) : ℝ[X] :=
  ∑ σ : SignedPermutation (r + 2), if Even (negativeCount σ) then X ^ desD r σ else 0

/-- Index of a signed letter in the descending order `n,...,1,-1,...,-n`. -/
def letterIndex {n : ℕ} (a : SignedLetter n) : Fin (2 * n) :=
  if a.2 then ⟨n + a.1.val, by have := a.1.isLt; omega⟩
  else ⟨n - 1 - a.1.val, by have := a.1.isLt; omega⟩

def indexLetter (n : ℕ) (i : Fin (2 * n)) : SignedLetter n :=
  if h : i.val < n then (⟨n - 1 - i.val, by omega⟩, false)
  else (⟨i.val - n, by have := i.isLt; omega⟩, true)

theorem indexLetter_letterIndex {n : ℕ} (a : SignedLetter n) :
    indexLetter n (letterIndex a) = a := by
  rcases a with ⟨a, b⟩
  have ha := a.isLt
  cases b
  · have h : n - 1 - a.val < n := by omega
    simp only [letterIndex, Bool.false_eq_true, ite_false, indexLetter, h, dite_true]
    congr 1
    apply Fin.ext
    change n - 1 - (n - 1 - a.val) = a.val
    omega
  · have h : ¬ n + a.val < n := by omega
    simp [letterIndex, indexLetter, h]

theorem letterIndex_indexLetter (n : ℕ) (i : Fin (2 * n)) :
    letterIndex (indexLetter n i) = i := by
  have hi := i.isLt
  by_cases h : i.val < n
  · apply Fin.ext
    simp [indexLetter, h, letterIndex]
    omega
  · apply Fin.ext
    simp [indexLetter, h, letterIndex]
    omega

def letterIndexEquiv (n : ℕ) : SignedLetter n ≃ Fin (2 * n) where
  toFun := letterIndex
  invFun := indexLetter n
  left_inv := indexLetter_letterIndex
  right_inv := letterIndex_indexLetter n

def lastIndex {n : ℕ} (σ : SignedPermutation (n + 1)) : Fin (2 * (n + 1)) :=
  letterIndex (σ.1 (Fin.last n), σ.2 (Fin.last n))

noncomputable def literalRefinedRow (r : ℕ) (i : Fin (2 * (r + 2))) : ℝ[X] :=
  ∑ σ : SignedPermutation (r + 2), if lastIndex σ = i then X ^ desD r σ else 0

theorem sum_literalRefinedRow (r : ℕ) :
    (∑ i, literalRefinedRow r i) = allSignedEulerian r := by
  unfold literalRefinedRow allSignedEulerian
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp

/-- Ordered insertion of a new absolute value; signs are unchanged. -/
def liftLetter {n : ℕ} (a : Fin (n + 1)) (x : SignedLetter n) : SignedLetter (n + 1) :=
  (a.succAbove x.1, x.2)

theorem letterValue_lift_lt_iff {n : ℕ} (a : Fin (n + 1)) (x y : SignedLetter n) :
    letterValue (liftLetter a x) < letterValue (liftLetter a y) ↔
      letterValue x < letterValue y := by
  rcases x with ⟨x, b⟩
  rcases y with ⟨y, c⟩
  have hxy : (a.succAbove x).val < (a.succAbove y).val ↔ x.val < y.val :=
    Fin.succAbove_lt_succAbove_iff
  have hyx : (a.succAbove y).val < (a.succAbove x).val ↔ y.val < x.val :=
    Fin.succAbove_lt_succAbove_iff
  cases b <;> cases c <;> simp only [letterValue, liftLetter,
    Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem letterValue_lift_sum_neg_iff {n : ℕ} (a : Fin (n + 1)) (x y : SignedLetter n) :
    letterValue (liftLetter a x) + letterValue (liftLetter a y) < 0 ↔
      letterValue x + letterValue y < 0 := by
  have h := letterValue_lift_lt_iff a x (negLetter y)
  have heq : liftLetter a (negLetter y) = negLetter (liftLetter a y) := rfl
  rw [heq, letterValue_negLetter, letterValue_negLetter] at h
  omega

/-- Append a final absolute value, inserting its missing place in the ordered alphabet. -/
def appendPermutation {n : ℕ} (a : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' a).symm)

@[simp] theorem appendPermutation_last {n : ℕ} (a : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) : appendPermutation a σ (Fin.last n) = a := by
  simp [appendPermutation]

@[simp] theorem appendPermutation_castSucc {n : ℕ} (a : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    appendPermutation a σ j.castSucc = a.succAbove (σ j) := by
  simp [appendPermutation, finSuccEquiv'_last_apply_castSucc]

def appendSigned {n : ℕ} (a : SignedLetter (n + 1)) (σ : SignedPermutation n) :
    SignedPermutation (n + 1) := (appendPermutation a.1 σ.1, Fin.snoc σ.2 a.2)

@[simp] theorem appendSigned_lastIndex {n : ℕ} (a : SignedLetter (n + 1))
    (σ : SignedPermutation n) : lastIndex (appendSigned a σ) = letterIndex a := by
  simp [lastIndex, appendSigned]

@[simp] theorem appendSigned_entry_last {n : ℕ} (a : SignedLetter (n + 1))
    (σ : SignedPermutation n) : entry (appendSigned a σ) (Fin.last n) = letterValue a := by
  simp [entry, appendSigned]

@[simp] theorem appendSigned_entry_castSucc {n : ℕ} (a : SignedLetter (n + 1))
    (σ : SignedPermutation n) (j : Fin n) :
    entry (appendSigned a σ) j.castSucc = letterValue (liftLetter a.1 (σ.1 j, σ.2 j)) := by
  simp [entry, appendSigned, liftLetter]

theorem appendSigned_injective (n : ℕ) :
    Function.Injective (fun p : SignedLetter (n + 1) × SignedPermutation n =>
      appendSigned p.1 p.2) := by
  rintro ⟨⟨a, b⟩, σ, s⟩ ⟨⟨a', b'⟩, σ', s'⟩ h
  have ha : a = a' := by
    have h' := congrArg (fun p : SignedPermutation (n + 1) => p.1 (Fin.last n)) h
    simpa [appendSigned] using h'
  have hb : b = b' := by
    have h' := congrArg (fun p : SignedPermutation (n + 1) => p.2 (Fin.last n)) h
    simpa [appendSigned] using h'
  subst a'
  subst b'
  have hσ : σ = σ' := by
    apply Equiv.ext
    intro j
    have h' := congrArg (fun p : SignedPermutation (n + 1) => p.1 j.castSucc) h
    simpa [appendSigned] using h'
  have hs : s = s' := by
    funext j
    have h' := congrArg (fun p : SignedPermutation (n + 1) => p.2 j.castSucc) h
    simpa [appendSigned] using h'
  subst σ'
  subst s'
  rfl

theorem appendSigned_bijective (n : ℕ) :
    Function.Bijective (fun p : SignedLetter (n + 1) × SignedPermutation n =>
      appendSigned p.1 p.2) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨appendSigned_injective n, ?_⟩
  simp only [SignedLetter, SignedPermutation,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, Nat.factorial_succ, pow_succ]
  ring

/-- Exact insertion/deletion of the final signed letter. -/
noncomputable def appendSignedEquiv (n : ℕ) :
    SignedLetter (n + 1) × SignedPermutation n ≃ SignedPermutation (n + 1) :=
  Equiv.ofBijective _ (appendSigned_bijective n)

end Chow
end

-- ===== from lean/Conjectures/ChowSignedPermutationsParity.lean =====
section
/-!
# Even and odd signed permutations have the same type-D enumerator

Negating the first entry exchanges the first-sum descent and the first
adjacent descent. All other adjacent descents are unchanged. This gives an
explicit parity-changing involution on the actual signed permutations.
-/


namespace Chow

open Polynomial
open scoped BigOperators

def flipFirst {n : ℕ} (σ : SignedPermutation (n + 1)) : SignedPermutation (n + 1) :=
  (σ.1, Function.update σ.2 0 (!σ.2 0))

theorem flipFirst_involutive (n : ℕ) :
    Function.Involutive (flipFirst : SignedPermutation (n + 1) → SignedPermutation (n + 1)) := by
  intro σ
  apply Prod.ext
  · rfl
  · funext i
    by_cases hi : i = 0 <;> simp [flipFirst, hi]

def flipFirstEquiv (n : ℕ) : Equiv.Perm (SignedPermutation (n + 1)) where
  toFun := flipFirst
  invFun := flipFirst
  left_inv := flipFirst_involutive n
  right_inv := flipFirst_involutive n

@[simp] theorem entry_flipFirst_zero {n : ℕ} (σ : SignedPermutation (n + 1)) :
    entry (flipFirst σ) 0 = -entry σ 0 := by
  change letterValue (σ.1 0, Function.update σ.2 0 (!σ.2 0) 0) = _
  rw [Function.update_self]
  exact letterValue_negLetter (σ.1 0, σ.2 0)

theorem entry_flipFirst_of_ne_zero {n : ℕ} (σ : SignedPermutation (n + 1))
    (i : Fin (n + 1)) (hi : i ≠ 0) : entry (flipFirst σ) i = entry σ i := by
  simp [entry, flipFirst, hi]

@[simp] theorem entry_flipFirst_succ {n : ℕ} (σ : SignedPermutation (n + 1))
    (i : Fin n) : entry (flipFirst σ) i.succ = entry σ i.succ :=
  entry_flipFirst_of_ne_zero σ _ (Fin.succ_ne_zero _)

theorem negativeCount_eq_sum {n : ℕ} (σ : SignedPermutation n) :
    negativeCount σ = ∑ i : Fin n, if σ.2 i = true then 1 else 0 := by
  simp [negativeCount]

@[simp] theorem even_negativeCount_flipFirst {n : ℕ} (σ : SignedPermutation (n + 1)) :
    Even (negativeCount (flipFirst σ)) ↔ ¬ Even (negativeCount σ) := by
  cases h : σ.2 0
  · have hc : negativeCount (flipFirst σ) = negativeCount σ + 1 := by
      rw [negativeCount_eq_sum, negativeCount_eq_sum,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [flipFirst, h, add_comm]
    rw [hc]
    exact Nat.even_add_one
  · have hc : negativeCount σ = negativeCount (flipFirst σ) + 1 := by
      rw [negativeCount_eq_sum, negativeCount_eq_sum,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [flipFirst, h, add_comm]
    rw [hc, Nat.even_add_one, not_not]

@[simp] theorem desD_flipFirst (r : ℕ) (σ : SignedPermutation (r + 2)) :
    desD r (flipFirst σ) = desD r σ := by
  have hentry1 : entry (flipFirst σ) 1 = entry σ 1 := by
    simpa only [Fin.succ_zero_eq_one] using
      entry_flipFirst_succ σ (0 : Fin (r + 1))
  have hsum :
      (∑ i : Fin (r + 1),
        if entry (flipFirst σ) i.castSucc > entry (flipFirst σ) i.succ then 1 else 0) =
      (if -entry σ 0 > entry σ 1 then 1 else 0) +
        ∑ i : Fin r, if entry σ i.succ.castSucc > entry σ i.succ.succ then 1 else 0 := by
    rw [Fin.sum_univ_succ]
    congr 1
    simp [hentry1]
  unfold desD
  rw [hsum, entry_flipFirst_zero, hentry1, Fin.sum_univ_succ]
  have h1 : (-entry σ 0 + entry σ 1 < 0) ↔ entry σ 0 > entry σ 1 := by omega
  have h2 : (-entry σ 0 > entry σ 1) ↔ entry σ 0 + entry σ 1 < 0 := by omega
  simp only [h1, h2, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  ac_rfl

/-- The factor two comes from an explicit statistic-preserving parity pairing. -/
theorem allSignedEulerian_eq_two_typeDEulerian (r : ℕ) :
    allSignedEulerian r = C 2 * typeDEulerian r := by
  have hodd :
      (∑ σ : SignedPermutation (r + 2),
        if ¬Even (negativeCount σ) then (X : ℝ[X]) ^ desD r σ else 0) = typeDEulerian r := by
    have h := Equiv.sum_comp (flipFirstEquiv (r + 1))
      (fun σ : SignedPermutation (r + 2) =>
        if Even (negativeCount σ) then (X : ℝ[X]) ^ desD r σ else 0)
    change (∑ σ : SignedPermutation (r + 2),
      if Even (negativeCount (flipFirst σ)) then
        (X : ℝ[X]) ^ desD r (flipFirst σ) else 0) = _ at h
    simpa only [even_negativeCount_flipFirst, desD_flipFirst, typeDEulerian] using h
  have hsplit : allSignedEulerian r = typeDEulerian r +
      (∑ σ : SignedPermutation (r + 2),
        if ¬Even (negativeCount σ) then (X : ℝ[X]) ^ desD r σ else 0) := by
    unfold allSignedEulerian typeDEulerian
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : Even (negativeCount σ) <;> simp [h]
  rw [hsplit, hodd, Polynomial.C_ofNat]
  ring

end Chow
end

-- ===== from lean/Conjectures/ChowSignedPermutations.lean =====
section
/-!
# The refined recurrence enumerates the source signed permutations

The proof deletes or appends the final signed letter and standardizes the
remaining absolute values in order. Thus the recurrence is proved from the
literal source statistic, rather than used as a definition of its enumerator.
-/


namespace Chow

open Polynomial
open scoped BigOperators

theorem liftLetter_gt_iff_cutoff {n : ℕ} (a : SignedLetter (n + 1))
    (x : SignedLetter n) :
    letterValue (liftLetter a.1 x) > letterValue a ↔
      (letterIndex x).val < cutoff n (letterIndex a).val := by
  rcases a with ⟨a, b⟩
  rcases x with ⟨x, c⟩
  have ha := a.isLt
  have hx := x.isLt
  cases b <;> cases c <;>
    simp only [letterValue, liftLetter, letterIndex, cutoff, Fin.succAbove,
      Bool.false_eq_true, ite_false, ite_true, Fin.lt_def,
      Fin.val_castSucc] <;>
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Appending a signed letter adds exactly the last comparison prescribed by
the refinement cutoff; the first-sum descent is preserved by standardization. -/
theorem desD_appendSigned (r : ℕ) (a : SignedLetter (r + 3))
    (σ : SignedPermutation (r + 2)) :
    desD (r + 1) (appendSigned a σ) = desD r σ +
      if (lastIndex σ).val < cutoff (r + 2) (letterIndex a).val then 1 else 0 := by
  have h0 : entry (appendSigned a σ) 0 =
      letterValue (liftLetter a.1 (σ.1 0, σ.2 0)) := by
    simpa using appendSigned_entry_castSucc a σ (0 : Fin (r + 2))
  have h1 : entry (appendSigned a σ) 1 =
      letterValue (liftLetter a.1 (σ.1 1, σ.2 1)) := by
    simpa using appendSigned_entry_castSucc a σ (1 : Fin (r + 2))
  have hfirst : (entry (appendSigned a σ) 0 + entry (appendSigned a σ) 1 < 0) ↔
      entry σ 0 + entry σ 1 < 0 := by
    rw [h0, h1]
    exact letterValue_lift_sum_neg_iff a.1 _ _
  have hprefix (j : Fin (r + 1)) :
      (entry (appendSigned a σ) j.castSucc.castSucc >
        entry (appendSigned a σ) j.castSucc.succ) ↔ entry σ j.castSucc > entry σ j.succ := by
    have hcast : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
    rw [hcast, appendSigned_entry_castSucc, appendSigned_entry_castSucc]
    exact letterValue_lift_lt_iff a.1 _ _
  have hlast :
      (entry (appendSigned a σ) (Fin.last (r + 1)).castSucc >
        entry (appendSigned a σ) (Fin.last (r + 1)).succ) ↔
      (lastIndex σ).val < cutoff (r + 2) (letterIndex a).val := by
    rw [appendSigned_entry_castSucc]
    change letterValue (liftLetter a.1
      (σ.1 (Fin.last (r + 1)), σ.2 (Fin.last (r + 1)))) >
      entry (appendSigned a σ) (Fin.last (r + 2)) ↔ _
    rw [appendSigned_entry_last]
    exact liftLetter_gt_iff_cutoff a _
  unfold desD
  rw [Fin.sum_univ_castSucc]
  simp only [hfirst, hprefix, hlast]
  omega

theorem weighted_literalRefinedRow (r : ℕ) (g : Fin (2 * (r + 2)) → ℝ[X]) :
    (∑ σ : SignedPermutation (r + 2), g (lastIndex σ) * X ^ desD r σ) =
      ∑ j, g j * literalRefinedRow r j := by
  unfold literalRefinedRow
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp

/-- The complete, all-rank recurrence follows from the signed-permutation
insertion bijection and the exact descent identity. -/
theorem literalRefinedRow_succ (r : ℕ) (i : Fin (2 * (r + 3))) :
    literalRefinedRow (r + 1) i = nextRow (r + 2) (literalRefinedRow r) i := by
  have hsum := Equiv.sum_comp (appendSignedEquiv (r + 2))
    (fun σ : SignedPermutation (r + 3) =>
      if lastIndex σ = i then (X : ℝ[X]) ^ desD (r + 1) σ else 0)
  unfold literalRefinedRow
  rw [← hsum, Fintype.sum_prod_type]
  change (∑ a : SignedLetter (r + 3), ∑ σ : SignedPermutation (r + 2),
    if lastIndex (appendSigned a σ) = i then X ^ desD (r + 1) (appendSigned a σ) else 0) = _
  simp only [appendSigned_lastIndex, desD_appendSigned]
  rw [Finset.sum_eq_single (indexLetter (r + 3) i)]
  · simp only [letterIndex_indexLetter, ite_true]
    change (∑ σ : SignedPermutation (r + 2),
      X ^ (desD r σ + if (lastIndex σ).val < cutoff (r + 2) i.val then 1 else 0)) =
        nextRow (r + 2) (literalRefinedRow r) i
    calc
      _ = ∑ σ : SignedPermutation (r + 2),
          (if (lastIndex σ).val < cutoff (r + 2) i.val then X else 1) * X ^ desD r σ := by
        apply Finset.sum_congr rfl
        intro σ _
        split_ifs <;> simp [pow_succ, mul_comm]
      _ = ∑ j : Fin (2 * (r + 2)),
          (if j.val < cutoff (r + 2) i.val then X else 1) * literalRefinedRow r j :=
        weighted_literalRefinedRow r
          (fun j => if j.val < cutoff (r + 2) i.val then X else 1)
      _ = nextRow (r + 2) (literalRefinedRow r) i := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
  · intro a _ ha
    have hne : letterIndex a ≠ i := by
      intro h
      apply ha
      rw [← h, indexLetter_letterIndex]
    simp [hne]
  · simp

private theorem univ_perm_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

private theorem univ_signs_two :
    (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false,false], ![false,true], ![true,false], ![true,true]} := by decide

private theorem desD_two (σ : SignedPermutation 2) :
    desD 0 σ = (if entry σ 0 + entry σ 1 < 0 then 1 else 0) +
      (if entry σ 0 > entry σ 1 then 1 else 0) := by
  unfold desD
  rw [Fin.sum_univ_one]
  rfl

/-- The initial four counts come from enumerating all eight actual signed
permutations of rank two. -/
theorem literalRefinedRow_zero (i : Fin 4) : literalRefinedRow 0 i = baseRow2 i := by
  unfold literalRefinedRow
  rw [Fintype.sum_prod_type]
  rw [univ_perm_two]
  rw [Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  rw [univ_signs_two]
  simp only [desD_two]
  fin_cases i <;>
    norm_num [lastIndex, letterIndex, entry, letterValue, baseRow2,
      Fin.last, Fin.castSucc, Fin.succ, Equiv.swap_apply_def,
      Finset.sum_insert, Finset.sum_singleton, Polynomial.C_ofNat] <;> ring

/-- The recurrence-defined refinement is exactly the literal source enumerator. -/
theorem literalRefinedRow_eq_refinedRow (r : ℕ) : literalRefinedRow r = refinedRow r := by
  induction r with
  | zero =>
    funext i
    exact literalRefinedRow_zero i
  | succ r ih =>
    funext i
    rw [literalRefinedRow_succ, refinedRow_succ, ih]

/-- Exact source bridge: the row total is twice the ordinary type-D Eulerian
polynomial of the even-signed permutations at actual rank `r+2`. -/
theorem totalRow_eq_two_typeDEulerian (r : ℕ) : totalRow r = C 2 * typeDEulerian r := by
  rw [totalRow, ← literalRefinedRow_eq_refinedRow, sum_literalRefinedRow,
    allSignedEulerian_eq_two_typeDEulerian]

end Chow
end

-- ===== from lean/Conjectures/ChowStrictInterlacing.lean =====
section
/-!
# Strict interlacing from signs at simple negative roots

The hypotheses concern complete real linear-factor products and the actual
derivative. The conclusion supplies a complete factorization of the next
polynomial, including the two outer intervals.
-/


namespace Chow

open Polynomial Filter
open scoped BigOperators Topology

theorem derivative_eval_ordered_product {d : ℕ} (p : ℝ[X]) (a : Fin d → ℝ)
    (hp : p = C p.leadingCoeff * ∏ j, (X - C (a j))) (i : Fin d) :
    p.derivative.eval (a i) =
      p.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (a i - a j) := by
  classical
  let r : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (a j))
  have hfactor : p = C p.leadingCoeff * ((X - C (a i)) * r) := by
    calc
      p = C p.leadingCoeff * ∏ j, (X - C (a j)) := hp
      _ = _ := congrArg (fun r : ℝ[X] => C p.leadingCoeff * r)
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  conv_lhs => rw [hfactor]
  simp [derivative_mul, r, eval_prod]

theorem derivative_ne_zero_of_ordered_product {d : ℕ} (p : ℝ[X])
    (a : Fin d → ℝ) (ha : StrictMono a)
    (hp : p = C p.leadingCoeff * ∏ j, (X - C (a j)))
    (hpLead : 0 < p.leadingCoeff) (i : Fin d) :
    p.derivative.eval (a i) ≠ 0 := by
  classical
  rw [derivative_eval_ordered_product p a hp i]
  apply mul_ne_zero (ne_of_gt hpLead)
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (ha.injective h).symm)

private theorem ordered_product_degree {d : ℕ} (p : ℝ[X]) (a : Fin d → ℝ)
    (hp : p = C p.leadingCoeff * ∏ j, (X - C (a j)))
    (hpLead : 0 < p.leadingCoeff) : p.natDegree = d := by
  conv_lhs => rw [hp]
  rw [natDegree_C_mul (ne_of_gt hpLead)]
  simp

private theorem derivative_last_pos {d : ℕ} (p : ℝ[X]) (a : Fin d → ℝ)
    (ha : StrictMono a) (hp : p = C p.leadingCoeff * ∏ j, (X - C (a j)))
    (hpLead : 0 < p.leadingCoeff) (i : Fin d) (hi : i.val + 1 = d) :
    0 < p.derivative.eval (a i) := by
  classical
  rw [derivative_eval_ordered_product p a hp i]
  apply mul_pos hpLead
  apply Finset.prod_pos
  intro j hj
  apply sub_pos.mpr
  apply ha
  have hji := (Finset.mem_erase.mp hj).1
  have hjlt := j.isLt
  have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
  omega

private theorem eval_mul_first_derivative_neg {d : ℕ} (p : ℝ[X])
    (a : Fin d → ℝ) (ha : StrictMono a)
    (hp : p = C p.leadingCoeff * ∏ j, (X - C (a j)))
    (hpLead : 0 < p.leadingCoeff) (i : Fin d) (hi : i.val = 0)
    (x : ℝ) (hx : x < a i) : p.eval x * p.derivative.eval (a i) < 0 := by
  classical
  have heval : p.eval x = p.leadingCoeff *
      ((x - a i) * ∏ j ∈ Finset.univ.erase i, (x - a j)) := by
    conv_lhs => rw [hp]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hprod : 0 < ∏ j ∈ Finset.univ.erase i, ((x - a j) * (a i - a j)) := by
    apply Finset.prod_pos
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hij : i < j := by omega
    have hij' := ha hij
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.trans hij')) (sub_neg.mpr hij')
  rw [heval, derivative_eval_ordered_product p a hp i]
  calc
    _ = (p.leadingCoeff * p.leadingCoeff) * (x - a i) *
        ∏ j ∈ Finset.univ.erase i, ((x - a j) * (a i - a j)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hpLead hpLead) (sub_neg.mpr hx)) hprod

private theorem adjacent_derivative_product_neg {d : ℕ} (p : ℝ[X])
    (a : Fin d → ℝ) (ha : StrictMono a)
    (hp : p = C p.leadingCoeff * ∏ k, (X - C (a k)))
    (hpLead : 0 < p.leadingCoeff) (i j : Fin d) (hij : i.val + 1 = j.val) :
    p.derivative.eval (a i) * p.derivative.eval (a j) < 0 := by
  classical
  have hijlt : i < j := by omega
  have hne : i ≠ j := ne_of_lt hijlt
  let s : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hi : p.derivative.eval (a i) = p.leadingCoeff *
      ((a i - a j) * ∏ k ∈ s, (a i - a k)) := by
    rw [derivative_eval_ordered_product p a hp i]
    congr 1
    exact (Finset.mul_prod_erase _ _ (by simp [hne.symm])).symm
  have hj : p.derivative.eval (a j) = p.leadingCoeff *
      ((a j - a i) * ∏ k ∈ s, (a j - a k)) := by
    rw [derivative_eval_ordered_product p a hp j]
    congr 1
    simpa only [s, Finset.erase_right_comm] using
      (Finset.mul_prod_erase (Finset.univ.erase j) (fun k => a j - a k)
        (a := i) (by simp [hne])).symm
  have hprod : 0 < ∏ k ∈ s, ((a i - a k) * (a j - a k)) := by
    apply Finset.prod_pos
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
    have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    have hkcase : k < i ∨ j < k := by omega
    rcases hkcase with hk | hk
    · exact mul_pos (sub_pos.mpr (ha hk)) (sub_pos.mpr (ha (hk.trans hijlt)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ha (hijlt.trans hk)))
        (sub_neg.mpr (ha hk))
  rw [hi, hj]
  calc
    _ = (p.leadingCoeff * p.leadingCoeff) * ((a i - a j) * (a j - a i)) *
        ∏ k ∈ s, ((a i - a k) * (a j - a k)) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hpLead hpLead)
        (mul_neg_of_neg_of_pos (sub_neg.mpr (ha hijlt)) (sub_pos.mpr (ha hijlt)))) hprod

private theorem positive_mul_of_negative_shared {x y c : ℝ}
    (hx : x * c < 0) (hy : y * c < 0) : 0 < x * y := by
  rcases mul_neg_iff.mp hx with hx | hx <;> rcases mul_neg_iff.mp hy with hy | hy
  · exact mul_pos hx.1 hy.1
  · exact False.elim (lt_asymm hx.2 hy.2)
  · exact False.elim (lt_asymm hy.2 hx.2)
  · exact mul_pos_of_neg_of_neg hx.1 hy.1

private theorem factorization_of_distinct_roots {d : ℕ} (q : ℝ[X])
    (b : Fin d → ℝ) (hb : Function.Injective b) (hqdeg : q.natDegree = d)
    (hq : q ≠ 0) (hroot : ∀ i, q.eval (b i) = 0) :
    q = C q.leadingCoeff * ∏ i, (X - C (b i)) := by
  classical
  let s : Finset ℝ := Finset.univ.image b
  have hcard : s.card = d := by simp [s, Finset.card_image_of_injective _ hb]
  have hroots : q.roots = s.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero
      (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hroot i)
      (by rw [hqdeg, hcard]) hq
  have hfull : q.roots.card = q.natDegree := by rw [hroots]; simpa [hqdeg] using hcard
  calc
    q = C q.leadingCoeff * (q.roots.map (fun x => X - C x)).prod :=
      (C_leadingCoeff_mul_prod_multiset_X_sub_C hfull).symm
    _ = _ := by
      rw [hroots]
      congr 1
      change (∏ x ∈ s, (X - C x)) = _
      exact Finset.prod_image hb.injOn

private theorem root_between_adjacent {d : ℕ} (p q : ℝ[X]) (a : Fin d → ℝ)
    (ha : StrictMono a) (hp : p = C p.leadingCoeff * ∏ k, (X - C (a k)))
    (hpLead : 0 < p.leadingCoeff)
    (hsign : ∀ i, q.eval (a i) * p.derivative.eval (a i) < 0)
    (i j : Fin d) (hij : i.val + 1 = j.val) :
    ∃ x, x ∈ Set.Ioo (a i) (a j) ∧ q.eval x = 0 := by
  have hd := adjacent_derivative_product_neg p a ha hp hpLead i j hij
  have hright : 0 < q.eval (a j) * p.derivative.eval (a i) :=
    positive_mul_of_negative_shared (hsign j) hd
  have hleft := hsign i
  have hab : a i < a j := ha (by omega)
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Ioo hab.le
    (q.continuous.mul_const (p.derivative.eval (a i))).continuousOn ⟨hleft, hright⟩
  exact ⟨x, hx, (mul_eq_zero.mp hzero).resolve_right
    (derivative_ne_zero_of_ordered_product p a ha hp hpLead i)⟩

private theorem root_right_of_last {d : ℕ} (p q : ℝ[X]) (a : Fin d → ℝ)
    (ha : StrictMono a) (hneg : ∀ i, a i < 0)
    (hp : p = C p.leadingCoeff * ∏ k, (X - C (a k)))
    (hpLead : 0 < p.leadingCoeff) (hq0 : 0 < q.eval 0)
    (hsign : ∀ i, q.eval (a i) * p.derivative.eval (a i) < 0)
    (i : Fin d) (hi : i.val + 1 = d) :
    ∃ x, x ∈ Set.Ioo (a i) 0 ∧ q.eval x = 0 := by
  have hd := derivative_last_pos p a ha hp hpLead i hi
  have hleft : q.eval (a i) < 0 := by
    rcases mul_neg_iff.mp (hsign i) with h | h
    · exact False.elim (lt_asymm h.2 hd)
    · exact h.1
  exact intermediate_value_Ioo (hneg i).le q.continuous.continuousOn ⟨hleft, hq0⟩

private theorem root_left_of_first {d : ℕ} (p q : ℝ[X]) (a : Fin d → ℝ)
    (ha : StrictMono a) (hp : p = C p.leadingCoeff * ∏ k, (X - C (a k)))
    (hpLead : 0 < p.leadingCoeff) (hqdeg : q.natDegree = d + 1)
    (hqLead : 0 < q.leadingCoeff)
    (hsign : ∀ i, q.eval (a i) * p.derivative.eval (a i) < 0)
    (i : Fin d) (hi : i.val = 0) :
    ∃ x, x < a i ∧ q.eval x = 0 := by
  have hpdeg := ordered_product_degree p a hp hpLead
  have hratio : Tendsto (fun x : ℝ => q.eval x / p.eval x) atBot atBot := by
    apply (q.isEquivalent_atBot_div p).symm.tendsto_atBot
    have he : ((d + 1 : ℕ) : ℤ) - (d : ℤ) = 1 := by omega
    simpa only [hqdeg, hpdeg, he, zpow_one, id] using
      (Filter.Tendsto.const_mul_atBot (div_pos hqLead hpLead)
        (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot))
  obtain ⟨y, hy, hquot⟩ :=
    ((eventually_lt_atBot (a i)).and (hratio.eventually (eventually_lt_atBot 0))).exists
  have hprod := eval_mul_first_derivative_neg p a ha hp hpLead i hi y hy
  have hpy : p.eval y ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact (lt_irrefl 0) hprod
  have hpositive : 0 < q.eval y * p.derivative.eval (a i) := by
    have h := mul_pos_of_neg_of_neg hquot hprod
    simpa only [← mul_assoc, div_mul_cancel₀ _ hpy] using h
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Ioo' hy.le
    (q.continuous.mul_const (p.derivative.eval (a i))).continuousOn
    ⟨hsign i, hpositive⟩
  exact ⟨x, hx.2, (mul_eq_zero.mp hzero).resolve_right
    (derivative_ne_zero_of_ordered_product p a ha hp hpLead i)⟩

/-- Signs against the derivative at every simple negative root force a full
strictly interlacing family of negative roots in the next degree. -/
theorem strict_interlacing_extension {d : ℕ} (hd : 0 < d) (p q : ℝ[X])
    (a : Fin d → ℝ) (ha : StrictMono a) (hneg : ∀ i, a i < 0)
    (hp : p = C p.leadingCoeff * ∏ i, (X - C (a i)))
    (hpLead : 0 < p.leadingCoeff) (hqdeg : q.natDegree = d + 1)
    (hqLead : 0 < q.leadingCoeff) (hq0 : 0 < q.eval 0)
    (hsign : ∀ i, q.eval (a i) * p.derivative.eval (a i) < 0) :
    ∃ b : Fin (d + 1) → ℝ, StrictMono b ∧ (∀ i, b i < 0) ∧
      (∀ i : Fin d, b i.castSucc < a i ∧ a i < b i.succ) ∧
      q = C q.leadingCoeff * ∏ j, (X - C (b j)) := by
  classical
  let first : Fin d := ⟨0, hd⟩
  let last : Fin d := ⟨d - 1, by omega⟩
  have hinterval (i : Fin (d + 1)) : ∃ x : ℝ, q.eval x = 0 ∧ x < 0 ∧
      (∀ j : Fin d, i.val = j.val → x < a j) ∧
      (∀ j : Fin d, i.val = j.val + 1 → a j < x) := by
    by_cases hi0 : i.val = 0
    · obtain ⟨x, hx, hroot⟩ := root_left_of_first p q a ha hp hpLead hqdeg hqLead
        hsign first rfl
      refine ⟨x, hroot, hx.trans (hneg first), ?_, ?_⟩
      · intro j hij
        have hj : j = first := Fin.ext (by dsimp [first]; omega)
        simpa only [hj] using hx
      · intro j hij
        omega
    by_cases hid : i.val = d
    · obtain ⟨x, hx, hroot⟩ := root_right_of_last p q a ha hneg hp hpLead hq0
        hsign last (by dsimp [last]; omega)
      refine ⟨x, hroot, hx.2, ?_, ?_⟩
      · intro j hij
        have := j.isLt
        omega
      · intro j hij
        have hj : j = last := Fin.ext (by dsimp [last]; omega)
        simpa only [hj] using hx.1
    · have hilt : i.val < d := by have := i.isLt; omega
      let j : Fin d := ⟨i.val, hilt⟩
      let k : Fin d := ⟨i.val - 1, by omega⟩
      obtain ⟨x, hx, hroot⟩ := root_between_adjacent p q a ha hp hpLead hsign k j
        (by dsimp [k, j]; omega)
      refine ⟨x, hroot, hx.2.trans (hneg j), ?_, ?_⟩
      · intro l hil
        have hl : l = j := Fin.ext (by dsimp [j]; omega)
        simpa only [hl] using hx.2
      · intro l hil
        have hl : l = k := Fin.ext (by dsimp [k]; omega)
        simpa only [hl] using hx.1
  choose b hroot hbneg hupper hlower using hinterval
  have hbounds (i : Fin d) : b i.castSucc < a i ∧ a i < b i.succ :=
    ⟨hupper i.castSucc i rfl, hlower i.succ i rfl⟩
  have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun i =>
    (hbounds i).1.trans (hbounds i).2
  refine ⟨b, hb, hbneg, hbounds, ?_⟩
  exact factorization_of_distinct_roots q b hb.injective hqdeg
    (leadingCoeff_ne_zero.mp (ne_of_gt hqLead)) hroot

end Chow
end

-- ===== from lean/Conjectures/Chow.lean =====
section
/-!
# Consecutive interlacing of the ordinary type-D Eulerian polynomials

`typeDEulerian r` is the sum over the actual even-signed permutations of
rank `r+2`, with the source type-D descent statistic. The root-vector
predicates below include complete linear factorizations and positive leading
coefficients, so they describe every root, with its multiplicity.
-/


namespace Chow

open Polynomial
open scoped BigOperators

def OrderedNegativeRoots {d : ℕ} (p : ℝ[X]) (a : Fin d → ℝ) : Prop :=
  0 < p.leadingCoeff ∧ Monotone a ∧ (∀ i, a i < 0) ∧
    p = C p.leadingCoeff * ∏ i, (X - C (a i))

def StrictlyOrderedNegativeRoots {d : ℕ} (p : ℝ[X]) (a : Fin d → ℝ) : Prop :=
  0 < p.leadingCoeff ∧ StrictMono a ∧ (∀ i, a i < 0) ∧
    p = C p.leadingCoeff * ∏ i, (X - C (a i))

theorem StrictlyOrderedNegativeRoots.weak {d : ℕ} {p : ℝ[X]} {a : Fin d → ℝ}
    (ha : StrictlyOrderedNegativeRoots p a) : OrderedNegativeRoots p a :=
  ⟨ha.1, ha.2.1.monotone, ha.2.2.1, ha.2.2.2⟩

def ConsecutiveInterlacing (d : ℕ) (p q : ℝ[X]) : Prop :=
  ∃ a : Fin d → ℝ, ∃ b : Fin (d + 1) → ℝ,
    OrderedNegativeRoots p a ∧ OrderedNegativeRoots q b ∧
      ∀ i : Fin d, b i.castSucc ≤ a i ∧ a i ≤ b i.succ

def StrictConsecutiveInterlacing (d : ℕ) (p q : ℝ[X]) : Prop :=
  ∃ a : Fin d → ℝ, ∃ b : Fin (d + 1) → ℝ,
    StrictlyOrderedNegativeRoots p a ∧ StrictlyOrderedNegativeRoots q b ∧
      ∀ i : Fin d, b i.castSucc < a i ∧ a i < b i.succ

theorem StrictConsecutiveInterlacing.weak {d : ℕ} {p q : ℝ[X]}
    (h : StrictConsecutiveInterlacing d p q) : ConsecutiveInterlacing d p q := by
  obtain ⟨a, b, ha, hb, hbetween⟩ := h
  exact ⟨a, b, ha.weak, hb.weak, fun i => ⟨(hbetween i).1.le, (hbetween i).2.le⟩⟩

private theorem next_total_roots (r : ℕ) (hr : 1 ≤ r) (a : Fin (r + 2) → ℝ)
    (ha : StrictlyOrderedNegativeRoots (totalRow r) a) :
    ∃ b : Fin (r + 2 + 1) → ℝ,
      StrictlyOrderedNegativeRoots (totalRow (r + 1)) b ∧
        ∀ i : Fin (r + 2), b i.castSucc < a i ∧ a i < b i.succ := by
  have hsign (i : Fin (r + 2)) :
      (totalRow (r + 1)).eval (a i) * (totalRow r).derivative.eval (a i) < 0 := by
    have hroot : (totalRow r).eval (a i) = 0 := by
      rw [ha.2.2.2, eval_mul, eval_C, eval_prod]
      have hp : (∏ j : Fin (r + 2), ((X - C (a j) : ℝ[X]).eval (a i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hp, mul_zero]
    have hder := derivative_ne_zero_of_ordered_product
      (p := totalRow r) (a := a) ha.2.1 ha.2.2.2 ha.1 i
    exact refinedRow_sign_at_total_root r hr (a i) hroot hder
  obtain ⟨b, hbmono, hbneg, hbetween, hbfactor⟩ := strict_interlacing_extension
    (p := totalRow r) (q := totalRow (r + 1)) (a := a)
    (by omega) ha.2.1 ha.2.2.1 ha.2.2.2 ha.1
    (by simpa using totalRow_natDegree (r + 1))
    (totalRow_leadingCoeff_pos (r + 1)) (totalRow_eval_zero_pos (r + 1)) hsign
  exact ⟨b, ⟨totalRow_leadingCoeff_pos (r + 1), hbmono, hbneg, hbfactor⟩, hbetween⟩

theorem totalRow_strict_roots (r : ℕ) (hr : 1 ≤ r) :
    ∃ a : Fin (r + 2) → ℝ, StrictlyOrderedNegativeRoots (totalRow r) a := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨rankThreeRoots, totalRow_leadingCoeff_pos 1, rankThreeRoots_strictMono,
      rankThreeRoots_neg, totalRow_one_roots⟩
  | succ r hr ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb, _⟩ := next_total_roots r hr a ha
    exact ⟨b, hb⟩

theorem totalRow_strict_interlacing (r : ℕ) (hr : 1 ≤ r) :
    StrictConsecutiveInterlacing (r + 2) (totalRow r) (totalRow (r + 1)) := by
  obtain ⟨a, ha⟩ := totalRow_strict_roots r hr
  obtain ⟨b, hb, hbetween⟩ := next_total_roots r hr a ha
  exact ⟨a, b, ha, hb, hbetween⟩

theorem totalRow_interlacing (r : ℕ) :
    ConsecutiveInterlacing (r + 2) (totalRow r) (totalRow (r + 1)) := by
  cases r with
  | zero =>
    refine ⟨fun _ => -1, rankThreeRoots, ?_, ?_, initial_weak_interlacing⟩
    · exact ⟨totalRow_leadingCoeff_pos 0, monotone_const, fun _ => by norm_num,
        totalRow_zero_roots⟩
    · exact ⟨totalRow_leadingCoeff_pos 1, rankThreeRoots_strictMono.monotone,
        rankThreeRoots_neg, totalRow_one_roots⟩
  | succ r => exact (totalRow_strict_interlacing (r + 1) (by omega)).weak

private theorem half_factorization {d : ℕ} (p q : ℝ[X]) (a : Fin d → ℝ)
    (hpq : p = C 2 * q) (hp : 0 < p.leadingCoeff)
    (hfactor : p = C p.leadingCoeff * ∏ i, (X - C (a i))) :
    0 < q.leadingCoeff ∧ q = C q.leadingCoeff * ∏ i, (X - C (a i)) := by
  have hl : p.leadingCoeff = 2 * q.leadingCoeff := by
    rw [hpq, leadingCoeff_mul, leadingCoeff_C]
  constructor
  · rw [hl] at hp
    linarith
  · apply mul_left_cancel₀ (show (C 2 : ℝ[X]) ≠ 0 by simp)
    calc
      C 2 * q = p := hpq.symm
      _ = C p.leadingCoeff * ∏ i, (X - C (a i)) := hfactor
      _ = C 2 * (C q.leadingCoeff * ∏ i, (X - C (a i))) := by rw [hl, map_mul, mul_assoc]

theorem typeDEulerian_ordered_roots {r : ℕ} {a : Fin (r + 2) → ℝ}
    (ha : OrderedNegativeRoots (totalRow r) a) : OrderedNegativeRoots (typeDEulerian r) a := by
  obtain ⟨hlead, hfactor⟩ := half_factorization (totalRow r) (typeDEulerian r) a
    (totalRow_eq_two_typeDEulerian r) ha.1 ha.2.2.2
  exact ⟨hlead, ha.2.1, ha.2.2.1, hfactor⟩

theorem typeDEulerian_strict_roots {r : ℕ} {a : Fin (r + 2) → ℝ}
    (ha : StrictlyOrderedNegativeRoots (totalRow r) a) :
    StrictlyOrderedNegativeRoots (typeDEulerian r) a := by
  obtain ⟨hlead, hfactor⟩ := half_factorization (totalRow r) (typeDEulerian r) a
    (totalRow_eq_two_typeDEulerian r) ha.1 ha.2.2.2
  exact ⟨hlead, ha.2.1, ha.2.2.1, hfactor⟩

/-- Chow's consecutive interlacing assertion for every actual rank `r+2 ≥ 2`. -/
theorem typeD_consecutive_interlacing (r : ℕ) :
    ConsecutiveInterlacing (r + 2) (typeDEulerian r) (typeDEulerian (r + 1)) := by
  obtain ⟨a, b, ha, hb, hbetween⟩ := totalRow_interlacing r
  exact ⟨a, b, typeDEulerian_ordered_roots ha, typeDEulerian_ordered_roots hb, hbetween⟩

/-- Strict consecutive interlacing and simple negative roots for every actual rank at least three. -/
theorem typeD_consecutive_strict_interlacing (r : ℕ) (hr : 1 ≤ r) :
    StrictConsecutiveInterlacing (r + 2) (typeDEulerian r) (typeDEulerian (r + 1)) := by
  obtain ⟨a, b, ha, hb, hbetween⟩ := totalRow_strict_interlacing r hr
  exact ⟨a, b, typeDEulerian_strict_roots ha, typeDEulerian_strict_roots hb, hbetween⟩

end Chow
end

open Prove2MeChowStrictTypeD

open scoped BigOperators

/-! Bridge (new for this port): the platform's `eulerian (r+2)` is the repository's
`Chow.typeDEulerian r`. -/
namespace ChowBridge

theorem descentNumber_eq (r : ℕ) (p : Equiv.Perm (Fin (r+2))) (s : Signs (r+2)) :
    descentNumber p s = Chow.desD r (p, s) := by
  unfold descentNumber Chow.desD
  simp only [dif_pos (show 2 ≤ r + 2 by omega)]
  rw [Finset.card_filter]
  rfl

theorem eulerian_eq (r : ℕ) : eulerian (r+2) = Chow.typeDEulerian r := by
  unfold eulerian Chow.typeDEulerian
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro s _
  rw [descentNumber_eq]
  rfl

theorem isRoot_of_factor {d : ℕ} {p : Polynomial ℝ} {a : Fin d → ℝ}
    (h : p = Polynomial.C p.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (a i))) (i : Fin d) :
    p.IsRoot (a i) := by
  rw [Polynomial.IsRoot.def, h, Polynomial.eval_mul, Polynomial.eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

end ChowBridge

theorem solution (n : ℕ) (_hn : 3 ≤ n) :
    ∃ u : Fin n → ℝ, ∃ v : Fin (n+1) → ℝ,
      StrictMono u ∧ StrictMono v ∧
      (∀ i, (eulerian n).IsRoot (u i)) ∧
      (∀ j, (eulerian (n+1)).IsRoot (v j)) ∧
      ∀ i, v i.castSucc<u i ∧ u i<v i.succ := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Chow.typeD_consecutive_strict_interlacing r (by omega)
  have e1 : eulerian (r+2) = Chow.typeDEulerian r := ChowBridge.eulerian_eq r
  have e2 : eulerian (r+2+1) = Chow.typeDEulerian (r+1) := ChowBridge.eulerian_eq (r+1)
  refine ⟨a, b, ha.2.1, hb.2.1, ?_, ?_, hab⟩
  · intro i
    rw [e1]
    exact ChowBridge.isRoot_of_factor ha.2.2.2 i
  · intro j
    rw [e2]
    exact ChowBridge.isRoot_of_factor hb.2.2.2 j
