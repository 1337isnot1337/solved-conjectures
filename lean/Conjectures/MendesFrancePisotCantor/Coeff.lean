import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The past coefficients `w B^j e`

Section 1 of `STATE.md` uses the matrix `B = [[0, 1], [-r, t]]`, the column `e = (0, 1)ᵀ` and
the row `w = (2r - t, 2 - t)`.  Here `t = β + β̄` and `r = β β̄` for the two nonreal conjugates
`β, β̄` of the Pisot number `α`.  We prove the identity (4) of `STATE.md`,
`w B^j e = (1 - β) β^j + (1 - β̄) β̄^j`, in the form `w B^j e = v_j - v_{j+1}` with
`v_j = β^j + β̄^j = 2 Re β^j`, the integrality of the trace `α^j + v_j` (it equals an explicit
integer sequence `S_j`), and the exponential decay `|v_j| ≤ 2 ρ^j`, `ρ = √r < 1`.
-/

namespace MendesFrancePisotCantor

open Matrix Filter Topology

noncomputable section

/-- The matrix `B` of (1) in `STATE.md`. -/
def Bmat (t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -r, t]

/-- The column `e = (0, 1)ᵀ`. -/
def ecol : Fin 2 → ℝ := ![0, 1]

/-- The row `w = (2r - t, 2 - t)`. -/
def wrow (t r : ℝ) : Fin 2 → ℝ := ![2 * r - t, 2 - t]

/-- The past coefficient `w B^j e`. -/
def pastCoeff (t r : ℝ) (j : ℕ) : ℝ := wrow t r ⬝ᵥ ((Bmat t r) ^ j *ᵥ ecol)

/-- `v_j = β^j + β̄^j`, given by its linear recurrence. -/
def vseq (t r : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => t
  | (j + 2) => t * vseq t r (j + 1) - r * vseq t r j

/-- The integer power sums `S_j = α^j + β^j + β̄^j` of the roots of `X^3 - a X^2 + b X - p`. -/
def Sseq (a b p : ℤ) : ℕ → ℤ
  | 0 => 3
  | 1 => a
  | 2 => a ^ 2 - 2 * b
  | (j + 3) => a * Sseq a b p (j + 2) - b * Sseq a b p (j + 1) + p * Sseq a b p j

lemma Bmat_sq (t r : ℝ) : Bmat t r ^ 2 = t • Bmat t r - r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat, sq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma pastCoeff_rec (t r : ℝ) (j : ℕ) :
    pastCoeff t r (j + 2) = t * pastCoeff t r (j + 1) - r * pastCoeff t r j := by
  unfold pastCoeff
  have : Bmat t r ^ (j + 2) = t • Bmat t r ^ (j + 1) - r • Bmat t r ^ j := by
    rw [pow_add, Bmat_sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      pow_succ]
  rw [this, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

lemma pastCoeff_zero (t r : ℝ) : pastCoeff t r 0 = 2 - t := by
  simp [pastCoeff, wrow, ecol, dotProduct, Fin.sum_univ_two]

lemma pastCoeff_one (t r : ℝ) : pastCoeff t r 1 = 2 * r + t - t ^ 2 := by
  simp [pastCoeff, wrow, ecol, Bmat, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  ring

/-- Identity (4) of `STATE.md` in the form `w B^j e = v_j - v_{j+1}`. -/
lemma pastCoeff_eq (t r : ℝ) : ∀ j, pastCoeff t r j = vseq t r j - vseq t r (j + 1)
  | 0 => by rw [pastCoeff_zero]; simp [vseq]
  | 1 => by rw [pastCoeff_one]; simp [vseq]; ring
  | (j + 2) => by
    rw [pastCoeff_rec, pastCoeff_eq t r (j + 1), pastCoeff_eq t r j]
    simp only [vseq]; ring

/-- The partial sums of the past coefficients telescope. -/
lemma sum_pastCoeff (t r : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, pastCoeff t r j = 2 - vseq t r n := by
  induction n with
  | zero => simp [vseq]
  | succ n ih => rw [Finset.sum_range_succ, ih, pastCoeff_eq]; ring

/-- The trace identity: if `α + t = a`, `α r = p` and `r + α t = b`, then
`α^j + v_j = S_j` is an integer. -/
lemma trace_eq {α t r : ℝ} {a b p : ℤ} (ha : α + t = a) (hp : α * r = p) (hb : r + α * t = b) :
    ∀ j, α ^ j + vseq t r j = Sseq a b p j
  | 0 => by simp [vseq, Sseq]; norm_num
  | 1 => by simp [vseq, Sseq, ha]
  | 2 => by
    simp only [vseq, Sseq]; push_cast; rw [← ha, ← hb]; ring
  | (j + 3) => by
    have h0 := trace_eq ha hp hb j
    have h1 := trace_eq ha hp hb (j + 1)
    have h2 := trace_eq ha hp hb (j + 2)
    simp only [Sseq]; push_cast
    rw [← h0, ← h1, ← h2, ← ha, ← hb, ← hp]
    have e1 : vseq t r (j + 3) = t * vseq t r (j + 2) - r * vseq t r (j + 1) := rfl
    have e2 : vseq t r (j + 2) = t * vseq t r (j + 1) - r * vseq t r j := rfl
    rw [e1, e2]; ring

/-- `(α - 1) α^j = w B^j e + (S_{j+1} - S_j)`: modulo one the real-embedding value of
`(α - 1) α^j` is the past coefficient. -/
lemma coeff_int {α t r : ℝ} {a b p : ℤ} (ha : α + t = a) (hp : α * r = p) (hb : r + α * t = b)
    (j : ℕ) :
    (α - 1) * α ^ j = pastCoeff t r j + ((Sseq a b p (j + 1) - Sseq a b p j : ℤ) : ℝ) := by
  push_cast
  rw [← trace_eq ha hp hb, ← trace_eq ha hp hb, pastCoeff_eq]; ring

/-- The conjugate `β = t/2 + i √(r - t²/4)`. -/
def betaC (t r : ℝ) : ℂ := ⟨t / 2, Real.sqrt (r - t ^ 2 / 4)⟩

lemma betaC_sq {t r : ℝ} (hd : t ^ 2 < 4 * r) : betaC t r ^ 2 = t * betaC t r - r := by
  have hs : √(r - t * t / 4) * √(r - t * t / 4) = r - t * t / 4 :=
    Real.mul_self_sqrt (by nlinarith)
  apply Complex.ext <;> simp [betaC, sq] <;> nlinarith

lemma vseq_eq_re {t r : ℝ} (hd : t ^ 2 < 4 * r) : ∀ j, vseq t r j = 2 * (betaC t r ^ j).re
  | 0 => by simp [vseq]
  | 1 => by simp [vseq, betaC]; ring
  | (j + 2) => by
    have h := betaC_sq hd
    have : betaC t r ^ (j + 2) = t * betaC t r ^ (j + 1) - r * betaC t r ^ j := by
      rw [pow_add, h, pow_succ]; ring
    rw [this]
    simp only [vseq, vseq_eq_re hd (j + 1), vseq_eq_re hd j]
    simp [Complex.sub_re, Complex.mul_re]; ring

lemma norm_betaC_sq {t r : ℝ} (hd : t ^ 2 < 4 * r) : ‖betaC t r‖ ^ 2 = r := by
  have hs := Real.sq_sqrt (show 0 ≤ r - t ^ 2 / 4 by linarith)
  rw [Complex.sq_norm, Complex.normSq_apply]; simp only [betaC]; nlinarith

lemma norm_betaC_lt {t r : ℝ} (hd : t ^ 2 < 4 * r) (hr : r < 1) : ‖betaC t r‖ < 1 := by
  have := norm_betaC_sq hd
  nlinarith [norm_nonneg (betaC t r)]

lemma abs_vseq_le {t r : ℝ} (hd : t ^ 2 < 4 * r) (j : ℕ) :
    |vseq t r j| ≤ 2 * ‖betaC t r‖ ^ j := by
  rw [vseq_eq_re hd, abs_mul, abs_two, ← Complex.norm_pow]
  gcongr; exact Complex.abs_re_le_norm _

lemma abs_pastCoeff_le {t r : ℝ} (hd : t ^ 2 < 4 * r) (hr : r < 1) (j : ℕ) :
    |pastCoeff t r j| ≤ 4 * ‖betaC t r‖ ^ j := by
  rw [pastCoeff_eq]
  have h1 := abs_vseq_le hd j
  have h2 := abs_vseq_le hd (j + 1)
  have hn := norm_betaC_lt hd hr
  have : ‖betaC t r‖ ^ (j + 1) ≤ ‖betaC t r‖ ^ j :=
    pow_le_pow_of_le_one (norm_nonneg _) hn.le (Nat.le_succ j)
  calc |vseq t r j - vseq t r (j + 1)| ≤ |vseq t r j| + |vseq t r (j + 1)| := abs_sub _ _
    _ ≤ 4 * ‖betaC t r‖ ^ j := by linarith

lemma summable_abs_pastCoeff {t r : ℝ} (hd : t ^ 2 < 4 * r) (hr : r < 1) :
    Summable fun j => |pastCoeff t r j| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_pastCoeff_le hd hr)
    ((summable_geometric_of_lt_one (norm_nonneg _) (norm_betaC_lt hd hr)).mul_left 4)

lemma tendsto_vseq {t r : ℝ} (hd : t ^ 2 < 4 * r) (hr : r < 1) :
    Tendsto (vseq t r) atTop (𝓝 0) := by
  have hg : Tendsto (fun j => 2 * ‖betaC t r‖ ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_betaC_lt hd hr)).const_mul 2
  exact squeeze_zero_norm (abs_vseq_le hd) hg

end

end MendesFrancePisotCantor
