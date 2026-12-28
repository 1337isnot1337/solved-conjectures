import Conjectures.OneCrossSetPairs.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Zero-one matrices of small rank with ones on the diagonal

Let `C` be a zero-one matrix of order `m = r * s` with ones on the diagonal and rank at most `r`.
We prove that `C` has at least `m * s` ones. When the number of ones is at most
`(1 + δ) * m * s`, the matrix is close to `s` times a projection, and the column and row sums
are close to `s` in mean square.
-/

namespace OneCrossSetPairs

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `C` has entries `0` and `1`, and every diagonal entry is `1`. -/
structure ZeroOne (C : Matrix ι ι ℝ) : Prop where
  entry : ∀ i j, C i j = 0 ∨ C i j = 1
  diag : ∀ i, C i i = 1

/-- `P` is an orthogonal projection of trace at most `r` that fixes the columns of `C`. -/
structure Proj (C P : Matrix ι ι ℝ) (r : ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  fix : P * C = C
  tr : trace P ≤ r

/-- The number of ones of a zero-one matrix. -/
def ones (C : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, C i j

/-- The sum of column `j`. -/
def col (C : Matrix ι ι ℝ) (j : ι) : ℝ := ∑ i, C i j

lemma exists_proj {C : Matrix ι ι ℝ} {r : ℝ} (h : (C.rank : ℝ) ≤ r) : ∃ P, Proj C P r := by
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_projection C
  exact ⟨P, h1, h2, h3, h4 ▸ h⟩

omit [DecidableEq ι] in
lemma sum_col (C : Matrix ι ι ℝ) : ∑ j, col C j = ones C := Finset.sum_comm

omit [DecidableEq ι] in
lemma ones_transpose (C : Matrix ι ι ℝ) : ones Cᵀ = ones C := Finset.sum_comm

variable {C P : Matrix ι ι ℝ} {r s : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma ZeroOne.transpose (h : ZeroOne C) : ZeroOne Cᵀ :=
  ⟨fun i j => h.entry j i, fun i => h.diag i⟩

omit [Fintype ι] [DecidableEq ι] in
lemma ZeroOne.mul_self (h : ZeroOne C) (i j : ι) : C i j * C i j = C i j := by
  rcases h.entry i j with h | h <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
lemma ZeroOne.nonneg (h : ZeroOne C) (i j : ι) : 0 ≤ C i j := by
  rcases h.entry i j with h | h <;> simp [h]

omit [DecidableEq ι] in
lemma ZeroOne.fr_self (h : ZeroOne C) : fr C C = ones C := by
  simp only [fr, ones, h.mul_self]

omit [DecidableEq ι] in
lemma ZeroOne.trace (h : ZeroOne C) : trace C = Fintype.card ι := by
  simp [Matrix.trace, h.diag]

omit [DecidableEq ι] in
lemma Proj.fr_self (hP : Proj C P r) : fr P P = trace P := by
  rw [fr_eq_trace, hP.symm, hP.idem]

omit [DecidableEq ι] in
lemma Proj.fr_left (h : ZeroOne C) (hP : Proj C P r) : fr C P = Fintype.card ι := by
  rw [fr_comm, fr_eq_trace, hP.symm, hP.fix, h.trace]

omit [DecidableEq ι] in
/-- Distance of `C` to `s • P`. -/
lemma error_le (h : ZeroOne C) (hP : Proj C P r) (hs : 0 ≤ s)
    (hm : (Fintype.card ι : ℝ) = r * s) :
    fr (C - s • P) (C - s • P) ≤ ones C - Fintype.card ι * s := by
  have h1 : fr (C - s • P) (C - s • P) =
      ones C - 2 * s * Fintype.card ι + s ^ 2 * trace P := by
    rw [fr_sub_left, fr_sub_right, fr_sub_right, fr_smul_left, fr_smul_left, fr_smul_right,
      fr_smul_right, h.fr_self, hP.fr_self, fr_comm P C, hP.fr_left h]
    ring
  have h2 : s ^ 2 * Matrix.trace P ≤ s ^ 2 * r := mul_le_mul_of_nonneg_left hP.tr (sq_nonneg s)
  rw [h1]
  nlinarith

omit [DecidableEq ι] in
lemma Proj.diag_eq (hP : Proj C P r) (i : ι) : P i i = ∑ k, P k i ^ 2 := by
  have h := congrFun (congrFun hP.idem i) i
  rw [mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : P i k = P k i := congrFun (congrFun hP.symm k) i
  rw [h2, sq]

omit [DecidableEq ι] in
lemma one_le_col_mul (h : ZeroOne C) (hP : Proj C P r) (i : ι) : 1 ≤ col C i * P i i := by
  have h1 : (1 : ℝ) = ∑ k, P k i * C k i := by
    have h := congrFun (congrFun hP.fix i) i
    rw [mul_apply, ‹ZeroOne C›.diag] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show P i k = P k i from congrFun (congrFun hP.symm k) i]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun k => P k i)
    (fun k => C k i)
  rw [← h1, ← hP.diag_eq] at h2
  have h3 : ∑ k, C k i ^ 2 = col C i := by
    simp only [sq, h.mul_self, col]
  rw [h3] at h2
  linarith

omit [DecidableEq ι] in
lemma ZeroOne.col_nonneg (h : ZeroOne C) (j : ι) : 0 ≤ col C j :=
  Finset.sum_nonneg fun i _ => h.nonneg i j

omit [DecidableEq ι] in
/-- The mean square deviation of the column sums and of the diagonal of the projection. -/
lemma deviation_le (h : ZeroOne C) (hP : Proj C P r) (hs : 0 < s)
    (hm : (Fintype.card ι : ℝ) = r * s) :
    ∑ i, ((√(col C i / s) - 1) ^ 2 + (√(s * P i i) - 1) ^ 2) ≤
      ones C / s - Fintype.card ι := by
  have hpt : ∀ i, (√(col C i / s) - 1) ^ 2 + (√(s * P i i) - 1) ^ 2 ≤
      col C i / s + s * P i i - 2 := by
    intro i
    have hc : 0 ≤ col C i / s := div_nonneg (h.col_nonneg i) hs.le
    have hp : 0 ≤ s * P i i := by
      rw [hP.diag_eq]
      exact mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 := one_le_col_mul h hP i
    have h2 : 1 ≤ √(col C i / s) * √(s * P i i) := by
      rw [← Real.sqrt_mul hc, Real.one_le_sqrt]
      calc (1 : ℝ) ≤ col C i * P i i := h1
        _ = col C i / s * (s * P i i) := by field_simp
    have hx := Real.sqrt_nonneg (col C i / s)
    have hy := Real.sqrt_nonneg (s * P i i)
    have hsx := Real.sq_sqrt hc
    have hsy := Real.sq_sqrt hp
    have h3 : 2 ≤ √(col C i / s) + √(s * P i i) := by
      nlinarith [sq_nonneg (√(col C i / s) - √(s * P i i))]
    nlinarith
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, sum_col]
  have h4 : ∑ i, P i i ≤ r := hP.tr
  have h5 : s * ∑ i, P i i ≤ s * r := mul_le_mul_of_nonneg_left h4 hs.le
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith

/-- A zero-one matrix of order `m = r * s` with ones on the diagonal and rank at most `r` has at
least `m * s` ones. -/
lemma le_ones (h : ZeroOne C) (hC : (C.rank : ℝ) ≤ r) (hs : 0 ≤ s)
    (hm : (Fintype.card ι : ℝ) = r * s) : Fintype.card ι * s ≤ ones C := by
  obtain ⟨P, hP⟩ := exists_proj hC
  have := error_le h hP hs hm
  have := fr_self_nonneg (C - s • P)
  linarith

end OneCrossSetPairs
