import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Simon's weighted Tricomi determinants

For `b, d > 0` above Simon's staircase `𝓔_n`, the weighted determinant
`D^n_{b,d}(z) = det_{0 ≤ i,j ≤ n} [(d-n+j)_i Ψ(b, b+1-d+n-i-j, z)]` is positive and has strictly
negative derivative for all `z > 0`.  Here `(x)_i` is the rising factorial and `Ψ` is Tricomi's
function, defined by its convergent Laplace integral.

The derivative identity is proved algebraically for arbitrary slots by adjugates of Hankel
matrices, and extended to the nonpositive integer values of `d - n` by continuity of polynomials.
-/

open Finset Matrix

namespace SimonTricomiWronskian

/-! ## Rising factorials -/

/-- The rising factorial `(x)_i = x (x+1) ... (x+i-1)`, with `(x)_0 = 1`. -/
noncomputable def rising (x : ℝ) (i : ℕ) : ℝ := (ascPochhammer ℝ i).eval x

@[simp] theorem rising_zero (x : ℝ) : rising x 0 = 1 := by simp [rising]

theorem rising_succ (x : ℝ) (i : ℕ) : rising x (i + 1) = rising x i * (x + i) := by
  simp [rising, ascPochhammer_succ_eval]

theorem rising_eq_prod (x : ℝ) (i : ℕ) : rising x i = ∏ k ∈ range i, (x + k) := by
  induction i with
  | zero => simp
  | succ i ih => rw [rising_succ, prod_range_succ, ih]

theorem rising_add (x : ℝ) (i j : ℕ) : rising x (i + j) = rising x i * rising (x + i) j := by
  rw [rising_eq_prod, rising_eq_prod, rising_eq_prod, prod_range_add]
  simp [add_assoc]

theorem rising_succ_left (x : ℝ) (i : ℕ) : rising x (i + 1) = x * rising (x + 1) i := by
  rw [add_comm, rising_add]; simp [rising_eq_prod x 1]

theorem rising_pos {x : ℝ} (hx : 0 < x) (i : ℕ) : 0 < rising x i := by
  rw [rising_eq_prod]; exact prod_pos fun k _ => by positivity

theorem rising_ne_zero {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (i : ℕ) : rising x i ≠ 0 := by
  rw [rising_eq_prod]; exact prod_ne_zero_iff.2 fun k _ => hx k

theorem continuous_rising (i : ℕ) : Continuous fun x => rising x i := by
  unfold rising; exact Polynomial.continuous _

/-! ## The Hankel identity -/

theorem sum_mul_adjugate_col {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1) → ℝ) :
    ∑ j, r j * A.adjugate j 0 = (A.updateRow 0 r).det := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ 0]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
  simp

/-- The pure Hankel determinant identity.  Here `N` is an arbitrary sequence, `M = zN + SN`
and `L = zM + SM`, with `S` the shift. -/
theorem hankel_quadratic {n : ℕ} (z : ℝ) (N M L : ℕ → ℝ)
    (hM : ∀ k, M k = z * N k + N (k + 1)) (hL : ∀ k, L k = z * M k + M (k + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : ∀ i j, A i j = M (i + j)) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        A.adjugate i 0 * N (i + j + 1) * A.adjugate j 0 =
      (Matrix.of fun i j : Fin n => L (i + j + 1)).det *
      (Matrix.of fun i j : Fin (n + 1) => N (i + j + 1)).det := by
  set p : Fin (n + 1) → ℝ := fun j => A.adjugate j 0 with hp
  set T : ℕ → ℝ := fun i => ∑ j : Fin (n + 1), p j * N (i + j + 1) with hT
  have horth : ∀ i, i < n → z * T i + T (i + 1) = 0 := by
    intro i hi
    have h := congrFun (congrFun (Matrix.mul_adjugate A) ⟨i + 1, by omega⟩) 0
    rw [Matrix.mul_apply] at h
    have h0 : (A.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ⟨i + 1, by omega⟩ 0 = 0 := by
      rw [Matrix.smul_apply, Matrix.one_apply_ne (by simp [Fin.ext_iff]), smul_zero]
    rw [h0] at h
    rw [← h, hT, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hA, hM]
    simp only [hp]
    rw [show i + 1 + (j : ℕ) + 1 = i + 1 + j + 1 from rfl, show i + (j : ℕ) + 1 = i + 1 + j by ring]
    ring
  have hTi : ∀ i, i ≤ n → T i = (-z) ^ i * T 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h1 := horth i (by omega)
      have h2 := ih (by omega)
      rw [pow_succ]
      linear_combination h1 - z * h2
  have hF : ∑ j : Fin (n + 1), (-z) ^ (j : ℕ) * p j =
      (Matrix.of fun i j : Fin n => L (i + j + 1)).det := by
    rw [sum_mul_adjugate_col A (fun j => (-z) ^ (j : ℕ))]
    rw [Matrix.det_eq_of_forall_col_eq_smul_add_pred (c := fun _ => -z)
      (B := Matrix.of fun i j : Fin (n + 1) =>
        Fin.cases ((A.updateRow 0 fun j => (-z) ^ (j : ℕ)) i 0)
          (fun j' : Fin n => (A.updateRow 0 fun j => (-z) ^ (j : ℕ)) i j'.succ
            + z * (A.updateRow 0 fun j => (-z) ^ (j : ℕ)) i j'.castSucc) j)
      (by intro i; simp) (by intro i j; simp)]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.updateRow_self]
    rw [sum_eq_zero]
    · simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.cases_succ]
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i), hA, hA, hL]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show (i : ℕ) + 1 + (j + 1) = i + j + 1 + 1 by ring,
        show (i : ℕ) + 1 + j = i + j + 1 by ring]
      ring
    · intro j _
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
  have hG : T 0 = (Matrix.of fun i j : Fin (n + 1) => N (i + j + 1)).det := by
    have h1 : T 0 = ∑ j : Fin (n + 1), N (j + 1) * p j := by
      simp only [hT]
      refine sum_congr rfl fun j _ => ?_
      rw [zero_add, mul_comm]
    rw [h1, sum_mul_adjugate_col A (fun j => N (j + 1))]
    symm
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => -z) ?_ ?_
    · intro j; simp
    · intro i j
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i), hA, hM]
      simp only [Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      rw [show (i : ℕ) + 1 + j = i + j + 1 by ring]
      ring
  calc _ = ∑ i : Fin (n + 1), p i * T i := by
        refine sum_congr rfl fun i _ => ?_
        simp only [hT, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin (n + 1), (-z) ^ (i : ℕ) * p i * T 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [hTi i (by omega)]; ring
    _ = _ := by rw [← sum_mul, hF, hG]

/-! ## Derivatives of determinants -/

/-- The derivative of the determinant at `A` in the direction `B`. -/
noncomputable def ddet {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) *
    ∑ i, (∏ j ∈ univ.erase i, A (σ j) j) * B (σ i) i

theorem hasDerivAt_det {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) x) :
    HasDerivAt (fun t => (A t).det) (ddet (A x) B) x := by
  simp only [Matrix.det_apply', ddet]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  refine HasDerivAt.const_mul _ ?_
  have := HasDerivAt.fun_finsetProd (u := univ) (f := fun j t => A t (σ j) j)
    (f' := fun j => B (σ j) j) (x := x) (fun j _ => h (σ j) j)
  simpa only [smul_eq_mul] using this

theorem ddet_smul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    ddet A (c • B) = c * ddet A B := by
  simp only [ddet, mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem hasDerivAt_line {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    HasDerivAt (fun t : ℝ => (A + t • B) i j) (B i j) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A i j)

theorem hasDerivAt_det_line {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • B).det) (ddet A B) 0 := by
  simpa using hasDerivAt_det (A := fun t : ℝ => A + t • B) (x := 0) (hasDerivAt_line A B)

/-- Scaling the columns by constants scales the derivative of the determinant. -/
theorem ddet_mul_col {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    ddet (Matrix.of fun i j => c j * A i j) (Matrix.of fun i j => c j * B i j) =
      (∏ j, c j) * ddet A B := by
  have h1 := hasDerivAt_det_line (Matrix.of fun i j => c j * A i j)
    (Matrix.of fun i j => c j * B i j)
  have h2 := (hasDerivAt_det_line A B).const_mul (∏ j, c j)
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  simp only
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp; ring

theorem adjugate_zero_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    A.adjugate 0 0 = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero]

/-- Derivative of the ratio of a determinant to its principal minor. -/
theorem ddet_ratio {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ddet A B * (A.submatrix Fin.succ Fin.succ).det -
      A.det * ddet (A.submatrix Fin.succ Fin.succ) (B.submatrix Fin.succ Fin.succ) =
    ∑ i, ∑ j, A.adjugate 0 i * B i j * A.adjugate j 0 := by
  have hp : ∀ j : Fin (n + 1), ∃ p', HasDerivAt (fun t : ℝ => (A + t • B).adjugate j 0) p' 0 := by
    intro j
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact ⟨_, ((hasDerivAt_det_line (A.submatrix (Fin.succAbove 0) j.succAbove)
      (B.submatrix (Fin.succAbove 0) j.succAbove)).const_mul _)⟩
  choose p' hp' using hp
  have h00 : p' 0 = ddet (A.submatrix Fin.succ Fin.succ) (B.submatrix Fin.succ Fin.succ) := by
    refine (hp' 0).unique ?_
    simp only [adjugate_zero_zero]
    exact hasDerivAt_det_line _ _
  have hrow : ∀ i, ∑ j, (B i j * A.adjugate j 0 + A i j * p' j) =
      ddet A B * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => ∑ j, (A + t • B) i j * (A + t • B).adjugate j 0)
        (∑ j, (B i j * A.adjugate j 0 + A i j * p' j)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h3 := (hasDerivAt_line A B i j).fun_mul (hp' j)
      simpa only [zero_smul, add_zero] using h3
    have h2 := (hasDerivAt_det_line A B).mul_const
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0)
    refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    have := congrFun (congrFun (Matrix.mul_adjugate (A + t • B)) i) 0
    rw [Matrix.mul_apply] at this
    simpa using this
  have hcol : ∀ j, ∑ i, A.adjugate 0 i * A i j =
      A.det * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j := by
    intro j
    have := congrFun (congrFun (Matrix.adjugate_mul A) 0) j
    rw [Matrix.mul_apply] at this
    simpa using this
  have hs : ∑ i, A.adjugate 0 i * ∑ j, (B i j * A.adjugate j 0 + A i j * p' j) =
      ddet A B * A.adjugate 0 0 := by
    simp only [hrow, Matrix.one_apply]
    simp [mul_comm]
  have hs2 : ∑ i, A.adjugate 0 i * ∑ j, A i j * p' j = A.det * p' 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, hcol, Matrix.one_apply]
    simp
  rw [← adjugate_zero_zero, ← h00, ← hs, ← hs2, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-! ## Weighted determinants on a formal lattice -/

/-- The weighted matrix with entries `(a+k+j)_i v_{k+i+j}`. -/
noncomputable def wmat (m : ℕ) (a : ℝ) (k : ℕ) (v : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => rising (a + k + j) i * v (k + i + j)

/-- Lowering operator on formal slots. -/
def lower (a z : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ := z * v k + (a + k) * v (k + 1)

theorem rising_lower (a z : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    rising a k * lower a z v k = z * (rising a k * v k) + rising a (k + 1) * v (k + 1) := by
  rw [lower, rising_succ]; ring

theorem rising_col (a : ℝ) (k i j : ℕ) :
    rising a (k + j) * rising (a + k + j) i = rising a (k + i + j) := by
  rw [show k + i + j = (k + j) + i by ring, rising_add a (k + j) i]; push_cast; rw [add_assoc]

/-- Multiplying columns by rising factorials turns a weighted matrix into a Hankel matrix. -/
theorem hankel_det_eq (m : ℕ) (a : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    (Matrix.of fun i j : Fin m => rising a (k + i + j) * v (k + i + j)).det =
      (∏ j : Fin m, rising a (k + j)) * (wmat m a k v).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply, wmat]
  rw [← mul_assoc, rising_col]

/-- The Hankel matrix attached to `wmat (n+1) a 0 u`. -/
noncomputable def hmat (m : ℕ) (a : ℝ) (u : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => rising a (i + j) * u (i + j)

theorem hmat_eq (m : ℕ) (a : ℝ) (u : ℕ → ℝ) :
    hmat m a u = wmat m a 0 u * Matrix.diagonal fun j : Fin m => rising a j := by
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [hmat, wmat, Matrix.of_apply]
  have := rising_col a 0 i j
  simp only [zero_add, Nat.cast_zero, add_zero] at this ⊢
  rw [← this]; ring

theorem hmat_transpose (m : ℕ) (a : ℝ) (u : ℕ → ℝ) : (hmat m a u)ᵀ = hmat m a u := by
  ext i j; simp [hmat, add_comm]

theorem hmat_adj_symm (m : ℕ) (a : ℝ) (u : ℕ → ℝ) (i j : Fin m) :
    (hmat m a u).adjugate i j = (hmat m a u).adjugate j i := by
  conv_rhs => rw [← hmat_transpose, ← Matrix.adjugate_transpose]
  rfl

theorem hmat_adj_col (n : ℕ) (a : ℝ) (u : ℕ → ℝ) (j : Fin (n + 1)) :
    rising a j * (hmat (n + 1) a u).adjugate j 0 =
      (∏ i : Fin (n + 1), rising a i) * (wmat (n + 1) a 0 u).adjugate j 0 := by
  rw [hmat_eq, Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal, Matrix.diagonal_mul,
    ← mul_assoc, mul_prod_erase univ (fun i : Fin (n + 1) => rising a i) (mem_univ j)]

theorem hmat_adj_row (n : ℕ) (a : ℝ) (u : ℕ → ℝ) (i : Fin (n + 1)) :
    (hmat (n + 1) a u).adjugate i 0 =
      (∏ i : Fin (n + 1), rising a i) * (wmat (n + 1) a 0 u).adjugate 0 i := by
  rw [hmat_adj_symm, hmat_eq, Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal,
    Matrix.diagonal_mul,
    ← mul_prod_erase univ (fun i : Fin (n + 1) => rising a i) (mem_univ 0)]
  simp

theorem quad_scale (n : ℕ) (a : ℝ) (u : ℕ → ℝ) (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hXY : ∀ i j, X i j * rising a j = Y i j) :
    (∏ i : Fin (n + 1), rising a i) ^ 2 *
      ∑ i, ∑ j, (wmat (n + 1) a 0 u).adjugate 0 i * X i j * (wmat (n + 1) a 0 u).adjugate j 0 =
    ∑ i, ∑ j, (hmat (n + 1) a u).adjugate i 0 * Y i j * (hmat (n + 1) a u).adjugate j 0 := by
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hXY]
  have h1 := hmat_adj_row n a u i
  have h2 := hmat_adj_col n a u j
  calc _ = ((∏ i : Fin (n + 1), rising a i) * (wmat (n + 1) a 0 u).adjugate 0 i) * X i j *
        ((∏ i : Fin (n + 1), rising a i) * (wmat (n + 1) a 0 u).adjugate j 0) := by ring
    _ = _ := by rw [← h1, ← h2]; ring

theorem wmat_minor (n : ℕ) (a : ℝ) (u : ℕ → ℝ) :
    (wmat (n + 1) a 0 u).submatrix Fin.succ Fin.succ =
      Matrix.of fun i j => (a + 1 + j) * wmat n a 2 u i j := by
  ext i j
  simp only [Matrix.submatrix_apply, wmat, Matrix.of_apply, Fin.val_succ]
  rw [rising_succ_left]
  rw [show 0 + ((i : ℕ) + 1) + (j + 1) = 2 + i + j by ring,
    show a + ((0 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = a + 1 + j by push_cast; ring,
    show a + ((2 : ℕ) : ℝ) + (j : ℝ) = a + 1 + j + 1 by push_cast; ring]
  ring

theorem prod_shift (n : ℕ) (a : ℝ) : ∏ j : Fin n, (a + 1 + j) = rising (a + 1) n := by
  rw [rising_eq_prod, ← Fin.prod_univ_eq_prod_range (fun k : ℕ => a + 1 + (k : ℝ))]

theorem wmat_minor_det (n : ℕ) (a : ℝ) (u : ℕ → ℝ) :
    ((wmat (n + 1) a 0 u).submatrix Fin.succ Fin.succ).det =
      rising (a + 1) n * (wmat n a 2 u).det := by
  rw [wmat_minor, Matrix.det_mul_row, prod_shift]

theorem ddet_ratio_wmat (n : ℕ) (a : ℝ) (u v : ℕ → ℝ) :
    rising (a + 1) n * (ddet (wmat (n + 1) a 0 u) (wmat (n + 1) a 0 v) * (wmat n a 2 u).det -
      (wmat (n + 1) a 0 u).det * ddet (wmat n a 2 u) (wmat n a 2 v)) =
    ∑ i, ∑ j, (wmat (n + 1) a 0 u).adjugate 0 i * (wmat (n + 1) a 0 v) i j *
      (wmat (n + 1) a 0 u).adjugate j 0 := by
  rw [← ddet_ratio, wmat_minor_det, wmat_minor, wmat_minor, ddet_mul_col, prod_shift]
  ring

theorem formal_identity_generic (n : ℕ) (a z : ℝ) (v : ℕ → ℝ) (ha : ∀ k : ℕ, a + k ≠ 0) :
    (wmat (n + 1) a 0 (lower a z v)).det * (wmat n a 2 (lower a z v)).det -
      z * (ddet (wmat (n + 1) a 0 (lower a z v)) (wmat (n + 1) a 0 v) *
          (wmat n a 2 (lower a z v)).det -
        (wmat (n + 1) a 0 (lower a z v)).det *
          ddet (wmat n a 2 (lower a z v)) (wmat n a 2 v)) =
    a * (wmat n a 1 (lower a z (lower a z v))).det * (wmat (n + 1) a 1 v).det := by
  set u := lower a z v with hu
  set W := wmat (n + 1) a 0 u with hW
  set P := ∏ i : Fin (n + 1), rising a i with hP
  have hP0 : P ≠ 0 := prod_ne_zero_iff.2 fun i _ => rising_ne_zero ha i
  have hr0 : rising (a + 1) n ≠ 0 := by
    refine rising_ne_zero (fun k => ?_) n
    have := ha (k + 1); push_cast at this; rwa [add_assoc, add_comm (1 : ℝ)]
  have hquadW : ∑ i, ∑ j, W.adjugate 0 i * W i j * W.adjugate j 0 =
      W.det * (rising (a + 1) n * (wmat n a 2 u).det) := by
    rw [← wmat_minor_det, ← adjugate_zero_zero, ← hW]
    have h : ∀ i, ∑ j, W i j * W.adjugate j 0 =
        W.det * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 := by
      intro i
      have := congrFun (congrFun (Matrix.mul_adjugate W) i) 0
      rw [Matrix.mul_apply] at this
      simpa using this
    simp only [mul_assoc, ← mul_sum, h, Matrix.one_apply]
    simp [mul_comm]
  have hB := ddet_ratio_wmat n a u v
  -- the combined quadratic form
  have hX := quad_scale n a u (W - z • wmat (n + 1) a 0 v)
    (Matrix.of fun i j => rising a (i + j + 1) * v (i + j + 1)) (by
      intro i j
      simp only [hW, wmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hu,
        lower]
      have h1 := rising_col a 0 i j
      simp only [zero_add, Nat.cast_zero, add_zero] at h1 ⊢
      rw [rising_succ, ← h1]
      push_cast
      ring)
  have hH := hankel_quadratic (n := n) z (fun k => rising a k * v k) (fun k => rising a k * u k)
    (fun k => rising a k * lower a z u k) (fun k => rising_lower a z v k)
    (fun k => rising_lower a z u k) (hmat (n + 1) a u) (fun i j => rfl)
  simp only [Matrix.of_apply] at hX
  rw [hH] at hX
  have hF := hankel_det_eq n a 1 (lower a z u)
  have hG := hankel_det_eq (n + 1) a 1 v
  have e1 : ∀ i j : ℕ, i + j + 1 = 1 + i + j := fun i j => by ring
  simp only [e1] at hX
  rw [hF, hG] at hX
  have hp1 : ∏ j : Fin n, rising a (1 + j) = P := by
    rw [hP, Fin.prod_univ_succ]
    simp [add_comm]
  have hp2 : ∏ j : Fin (n + 1), rising a (1 + j) = P * (a * rising (a + 1) n) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hp1, add_comm 1 n, rising_succ_left]
  rw [hp1, hp2] at hX
  have hsplit : ∑ i, ∑ j, W.adjugate 0 i * (W - z • wmat (n + 1) a 0 v) i j * W.adjugate j 0 =
      ∑ i, ∑ j, W.adjugate 0 i * W i j * W.adjugate j 0 -
        z * ∑ i, ∑ j, W.adjugate 0 i * (wmat (n + 1) a 0 v) i j * W.adjugate j 0 := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, hquadW, ← hB] at hX
  have hne : P ^ 2 * rising (a + 1) n ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP0) hr0
  refine mul_left_cancel₀ hne ?_
  linear_combination hX

theorem continuous_wmat_entry (m k : ℕ) (f : ℝ → ℕ → ℝ) (hf : ∀ l, Continuous fun a => f a l)
    (i j : Fin m) : Continuous fun a => wmat m a k (f a) i j := by
  simp only [wmat, Matrix.of_apply]
  exact ((continuous_rising i).comp (by fun_prop)).mul (hf _)

theorem continuous_det_of {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, Continuous fun a => A a i j) : Continuous fun a => (A a).det := by
  simp only [Matrix.det_apply']
  fun_prop

theorem continuous_ddet_of {m : ℕ} (A B : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, Continuous fun a => A a i j) (hB : ∀ i j, Continuous fun a => B a i j) :
    Continuous fun a => ddet (A a) (B a) := by
  simp only [ddet]
  fun_prop

/-- The determinant identity holds for arbitrary slots `v` and every real `a`, including the
nonpositive integers. -/
theorem formal_identity (n : ℕ) (a z : ℝ) (v : ℕ → ℝ) :
    (wmat (n + 1) a 0 (lower a z v)).det * (wmat n a 2 (lower a z v)).det -
      z * (ddet (wmat (n + 1) a 0 (lower a z v)) (wmat (n + 1) a 0 v) *
          (wmat n a 2 (lower a z v)).det -
        (wmat (n + 1) a 0 (lower a z v)).det *
          ddet (wmat n a 2 (lower a z v)) (wmat n a 2 v)) =
    a * (wmat n a 1 (lower a z (lower a z v))).det * (wmat (n + 1) a 1 v).det := by
  have hcv : ∀ l, Continuous fun _ : ℝ => v l := fun l => continuous_const
  have hcu : ∀ l, Continuous fun a => lower a z v l := fun l => by unfold lower; fun_prop
  have hcw : ∀ l, Continuous fun a => lower a z (lower a z v) l := fun l => by
    unfold lower; fun_prop
  have hdet : ∀ m k (f : ℝ → ℕ → ℝ), (∀ l, Continuous fun a => f a l) →
      Continuous fun a => (wmat m a k (f a)).det := fun m k f hf =>
    continuous_det_of _ (continuous_wmat_entry m k f hf)
  have hdd : ∀ m k, Continuous fun a => ddet (wmat m a k (lower a z v)) (wmat m a k v) :=
    fun m k => continuous_ddet_of _ _ (continuous_wmat_entry m k _ hcu)
      (continuous_wmat_entry m k (fun _ => v) hcv)
  have hdense : Dense {a : ℝ | ∀ k : ℕ, a + k ≠ 0} := by
    have : {a : ℝ | ∀ k : ℕ, a + k ≠ 0} = (Set.range fun k : ℕ => -(k : ℝ))ᶜ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
      exact forall_congr' fun k => by rw [ne_eq, not_iff_not]; constructor <;> intro h <;> linarith
    rw [this]
    exact (Set.countable_range _).dense_compl ℝ
  have hL : Continuous fun a => (wmat (n + 1) a 0 (lower a z v)).det *
      (wmat n a 2 (lower a z v)).det -
      z * (ddet (wmat (n + 1) a 0 (lower a z v)) (wmat (n + 1) a 0 v) *
          (wmat n a 2 (lower a z v)).det -
        (wmat (n + 1) a 0 (lower a z v)).det *
          ddet (wmat n a 2 (lower a z v)) (wmat n a 2 v)) :=
    ((hdet _ _ _ hcu).mul (hdet _ _ _ hcu)).sub (continuous_const.mul
      (((hdd _ _).mul (hdet _ _ _ hcu)).sub ((hdet _ _ _ hcu).mul (hdd _ _))))
  have hR : Continuous fun a => a * (wmat n a 1 (lower a z (lower a z v))).det *
      (wmat (n + 1) a 1 v).det :=
    (continuous_id.mul (hdet _ _ _ hcw)).mul (hdet _ _ (fun _ => v) hcv)
  exact congrFun (Continuous.ext_on hdense hL hR
    fun a ha => formal_identity_generic n a z v ha) a

/-! ## Tricomi's function -/

open MeasureTheory Set Filter Topology

/-- Tricomi's confluent hypergeometric function, defined for `a, z > 0` and arbitrary real `c` by
the Laplace integral `Γ(a)⁻¹ ∫₀^∞ e^{-zt} t^{a-1} (1+t)^{c-a-1} dt`. -/
noncomputable def tricomiPsi (a c z : ℝ) : ℝ :=
  1 / Real.Gamma a * ∫ t in Ioi (0 : ℝ), Real.exp (-(z * t)) * t ^ (a - 1) * (1 + t) ^ (c - a - 1)

/-- The Laplace integrand. -/
noncomputable def ker (b s z t : ℝ) : ℝ := Real.exp (-(z * t)) * t ^ (b - 1) * (1 + t) ^ (-s)

/-- The unnormalized Laplace integral. -/
noncomputable def lapInt (b s z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), ker b s z t

/-- The function `I_b(s)`. -/
noncomputable def lap (b s z : ℝ) : ℝ := 1 / Real.Gamma b * lapInt b s z

theorem tricomiPsi_eq_lap (b s z : ℝ) : tricomiPsi b (b + 1 - s) z = lap b s z := by
  unfold tricomiPsi lap lapInt ker
  rw [show b + 1 - s - b - 1 = -s by ring]

theorem measurable_ker (b s z : ℝ) : Measurable (ker b s z) := by
  unfold ker; fun_prop

theorem ker_pos (b s z : ℝ) {t : ℝ} (ht : 0 < t) : 0 < ker b s z t := by
  unfold ker
  have : 0 < 1 + t := by linarith
  positivity

theorem one_add_rpow_le {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (1 + t) ^ (-s) ≤ 2 ^ |s| * (1 + t ^ |s|) := by
  have h1 : (1 + t) ^ (-s) ≤ (1 + t) ^ |s| :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_abs s)
  refine h1.trans ?_
  have hp : 0 < t ^ |s| := by positivity
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ |s| ≤ 2 ^ |s| :=
          Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg s)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + t) ^ |s| ≤ (2 * t) ^ |s| :=
          Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg s)
      _ = 2 ^ |s| * t ^ |s| := Real.mul_rpow (by norm_num) ht.le
      _ ≤ _ := by gcongr; linarith

theorem integrableOn_gamma {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    IntegrableOn (fun t => Real.exp (-(z * t)) * t ^ (b - 1)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := b - 1) (by linarith)
    one_pos hz
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]
  exact mul_comm _ _

/-- The Laplace integral converges for all positive `b, z` and every real `s`. -/
theorem integrableOn_ker {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) :
    IntegrableOn (ker b s z) (Ioi 0) := by
  have h1 := ((integrableOn_gamma hb hz).add
    (integrableOn_gamma (b := b + |s|) (by positivity) hz)).const_mul (2 ^ |s|)
  refine Integrable.mono' h1 (measurable_ker b s z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : 0 < t := ht
  rw [Real.norm_of_nonneg (ker_pos b s z ht).le]
  have h2 := one_add_rpow_le ht s
  have h3 : t ^ (b + |s| - 1) = t ^ (b - 1) * t ^ |s| := by
    rw [← Real.rpow_add ht]; ring_nf
  simp only [Pi.add_apply, ker, h3]
  calc _ ≤ Real.exp (-(z * t)) * t ^ (b - 1) * (2 ^ |s| * (1 + t ^ |s|)) := by gcongr
    _ = _ := by ring

/-- Convergence of the integral defining `tricomiPsi`, for `a, z > 0` and all real `c`. -/
theorem tricomiPsi_integrable {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (c : ℝ) :
    IntegrableOn (fun t => Real.exp (-(z * t)) * t ^ (a - 1) * (1 + t) ^ (c - a - 1))
      (Ioi 0) := by
  have := integrableOn_ker ha hz (-(c - a - 1))
  unfold ker at this
  simpa using this

theorem lapInt_pos {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) : 0 < lapInt b s z := by
  rw [lapInt, setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_ker hb hz s)]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun t ht =>
      ⟨(ker_pos b s z ht).ne', ht⟩)
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (ker_pos b s z ht).le

theorem lap_pos {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) : 0 < lap b s z :=
  mul_pos (one_div_pos.2 (Real.Gamma_pos_of_pos hb)) (lapInt_pos hb hz s)

theorem ker_succ (b s z : ℝ) {t : ℝ} (ht : 0 < t) : ker (b + 1) s z t = t * ker b s z t := by
  unfold ker
  rw [show b + 1 - 1 = (b - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]; ring

theorem hasDerivAt_lapInt {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) :
    HasDerivAt (fun z => lapInt b s z) (-lapInt (b + 1) s z) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z t => ker b s z t)
    (F' := fun z t => -ker (b + 1) s z t) (x₀ := z) (s := Ioi (z / 2))
    (bound := ker (b + 1) s (z / 2)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun z => (measurable_ker b s z).aestronglyMeasurable)
    (integrableOn_ker hb hz s) (measurable_ker (b + 1) s z).neg.aestronglyMeasurable
    ?_ (integrableOn_ker (by linarith) (by linarith) s) ?_
  · have h2 := h.2
    rwa [integral_neg] at h2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have ht : 0 < t := ht
    have hx : z / 2 < x := hx
    rw [norm_neg, Real.norm_of_nonneg (ker_pos _ _ _ ht).le]
    unfold ker
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    rw [ker_succ b s x ht]
    unfold ker
    have h1 : HasDerivAt (fun x : ℝ => -(x * t)) (-t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).fun_neg
    have h2 := (h1.exp.mul_const (t ^ (b - 1))).mul_const ((1 + t) ^ (-s))
    convert h2 using 1
    ring

/-- Differentiation in `z`: `I_b(s)' = -b I_{b+1}(s)`. -/
theorem hasDerivAt_lap {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) :
    HasDerivAt (fun z => lap b s z) (-b * lap (b + 1) s z) z := by
  have h := (hasDerivAt_lapInt hb hz s).const_mul (1 / Real.Gamma b)
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have he : -b * lap (b + 1) s z = 1 / Real.Gamma b * -lapInt (b + 1) s z := by
    unfold lap
    rw [Real.Gamma_add_one hb.ne']
    field_simp
  rw [he]
  exact h

theorem integral_three {f g h : ℝ → ℝ} {S : Set ℝ} (hf : IntegrableOn f S)
    (hg : IntegrableOn g S) (hh : IntegrableOn h S) (α β γ : ℝ) :
    ∫ t in S, (α * f t - β * g t - γ * h t) =
      α * (∫ t in S, f t) - β * (∫ t in S, g t) - γ * ∫ t in S, h t := by
  have h1 : IntegrableOn (fun t => α * f t) S := hf.const_mul α
  have h2 : IntegrableOn (fun t => β * g t) S := hg.const_mul β
  have h3 : IntegrableOn (fun t => γ * h t) S := hh.const_mul γ
  have h4 : IntegrableOn (fun t => α * f t - β * g t) S := h1.sub h2
  rw [integral_sub h4 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul]

theorem hasDerivAt_primitive (b s z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.exp (-(z * t)) * t ^ b * (1 + t) ^ (-s))
      (b * ker b s z t - z * ker (b + 1) s z t - s * ker (b + 1) (s + 1) z t) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(z * t)) (-z) t := by
    simpa using ((hasDerivAt_id t).const_mul z).fun_neg
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have h3 := (h1.exp.fun_mul (Real.hasDerivAt_rpow_const (x := t) (p := b) (Or.inl ht.ne'))).fun_mul
    (h2.rpow_const (p := -s) (Or.inl (by positivity)))
  convert h3 using 1
  unfold ker
  rw [show b + 1 - 1 = b by ring, show -(s + 1) = -s - 1 by ring]
  ring

theorem integrableOn_primitive_deriv {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) :
    IntegrableOn (fun t => b * ker b s z t - z * ker (b + 1) s z t - s * ker (b + 1) (s + 1) z t)
      (Ioi 0) :=
  (((integrableOn_ker hb hz s).const_mul b).sub
    ((integrableOn_ker (by linarith) hz s).const_mul z)).sub
    ((integrableOn_ker (by linarith) hz (s + 1)).const_mul s)

/-- Integration by parts: `I_b(s) = z I_{b+1}(s) + s I_{b+1}(s+1)`. -/
theorem lap_recurrence {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (s : ℝ) :
    z * lap (b + 1) s z + s * lap (b + 1) (s + 1) z = lap b s z := by
  have hint := integrableOn_primitive_deriv hb hz s
  have hf : IntegrableOn (fun t => Real.exp (-(z * t)) * t ^ b * (1 + t) ^ (-s)) (Ioi 0) := by
    have := integrableOn_ker (b := b + 1) (by linarith) hz s
    unfold ker at this
    simpa using this
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hasDerivAt_primitive b s z ht) hint hf
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (by
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop)
        (Real.continuousAt_rpow_const _ _ (Or.inr hb.le))) ?_
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num)))
    (fun t ht => hasDerivAt_primitive b s z ht) hint hlim
  rw [integral_three (integrableOn_ker hb hz s) (integrableOn_ker (by linarith) hz s)
    (integrableOn_ker (by linarith) hz (s + 1)), Real.zero_rpow hb.ne'] at hI
  change b * lapInt b s z - z * lapInt (b + 1) s z - s * lapInt (b + 1) (s + 1) z = _ at hI
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  unfold lap
  rw [Real.Gamma_add_one hb.ne']
  field_simp
  linarith

/-- The boundary case `b = 1` of integration by parts. -/
theorem lap_one_recurrence {z : ℝ} (hz : 0 < z) (s : ℝ) :
    z * lap 1 s z + s * lap 1 (s + 1) z = 1 := by
  have hker : ∀ s t, ker 1 s z t = Real.exp (-(z * t)) * (1 + t) ^ (-s) := by
    intro s t; simp [ker]
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => ker 1 s z t)
      (0 * ker 1 s z t - z * ker 1 s z t - s * ker 1 (s + 1) z t) t := by
    intro t ht
    have ht : 0 < t := ht
    have h1 : HasDerivAt (fun t : ℝ => -(z * t)) (-z) t := by
      simpa using ((hasDerivAt_id t).const_mul z).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h3 := h1.exp.fun_mul (h2.rpow_const (p := -s) (Or.inl (by positivity)))
    simp only [hker]
    convert h3 using 1
    rw [show -(s + 1) = -s - 1 by ring]
    ring
  have i0 := integrableOn_ker one_pos hz s
  have i1 := integrableOn_ker one_pos hz (s + 1)
  have hint : IntegrableOn (fun t => 0 * ker 1 s z t - z * ker 1 s z t - s * ker 1 (s + 1) z t) (Ioi 0) :=
    ((i0.const_mul 0).sub (i0.const_mul z)).sub (i1.const_mul s)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hint i0
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (by
      refine ContinuousAt.continuousWithinAt ?_
      simp only [hker]
      refine ContinuousAt.mul (by fun_prop) ?_
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))) hd hint hlim
  rw [integral_three i0 i0 i1] at hI
  change 0 * lapInt 1 s z - z * lapInt 1 s z - s * lapInt 1 (s + 1) z = _ at hI
  simp only [hker] at hI
  simp only [lap, Real.Gamma_one]
  simp at hI
  linarith

/-! ## Kummer's transformation and Gram determinants -/

/-- Kummer's transformation, in the range where both Laplace integrals converge. -/
theorem kummer {b s z : ℝ} (hb : 0 < b) (hs : 0 < s) (hz : 0 < z) :
    Real.Gamma s * lap b s z = z ^ (s - b) * lapInt s b z := by
  set K : ℝ → ℝ → ℝ := fun t x =>
    (Real.exp (-(z * t)) * t ^ (b - 1)) * (x ^ (s - 1) * Real.exp (-((1 + t) * x))) with hK
  have hKmeas : Measurable (Function.uncurry K) := by
    simp only [hK, Function.uncurry_def]; fun_prop
  have hKnn : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ), 0 ≤ K t x := by
    intro t ht x hx
    have ht : 0 < t := ht
    have hx : 0 < x := hx
    simp only [hK]; positivity
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K t x = Real.Gamma s * ker b s z t := by
    intro t ht
    have ht : 0 < t := ht
    simp only [hK]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity), ker,
      one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    ring
  have hint : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hKmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht : 0 < t := ht
      have := (integrableOn_gamma hs (show 0 < 1 + t by linarith)).const_mul
        (Real.exp (-(z * t)) * t ^ (b - 1))
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry, hK]; ring
    · refine Integrable.congr ((integrableOn_ker hb hz s).const_mul (Real.Gamma s)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hinner t ht]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      exact (Real.norm_of_nonneg (hKnn t ht x hx)).symm
  have hswap := integral_integral_swap hint
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul] at hswap
  change Real.Gamma s * lapInt b s z = _ at hswap
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have hinner2 : ∀ x ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K t x =
      Real.Gamma b * (x ^ (s - 1) * Real.exp (-x) * (z + x) ^ (-b)) := by
    intro x hx
    have hx : 0 < x := hx
    have : ∀ t, K t x = x ^ (s - 1) * Real.exp (-x) *
        (t ^ (b - 1) * Real.exp (-((z + x) * t))) := by
      intro t
      simp only [hK]
      rw [show -((1 + t) * x) = -x + -(t * x) by ring, Real.exp_add,
        show -((z + x) * t) = -(z * t) + -(t * x) by ring, Real.exp_add]
      ring
    simp only [this]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hb (by positivity),
      one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner2, integral_const_mul] at hswap
  have hsub := integral_comp_mul_left_Ioi'
    (fun x => x ^ (s - 1) * Real.exp (-x) * (z + x) ^ (-b)) 0 hz
  rw [mul_zero] at hsub
  rw [← hsub] at hswap
  have hsc : ∀ t ∈ Ioi (0 : ℝ), (z * t) ^ (s - 1) * Real.exp (-(z * t)) * (z + z * t) ^ (-b) =
      z ^ (s - 1 - b) * ker s b z t := by
    intro t ht
    have ht : 0 < t := ht
    rw [show z + z * t = z * (1 + t) by ring, Real.mul_rpow hz.le ht.le,
      Real.mul_rpow hz.le (by positivity), ker, sub_eq_add_neg (s - 1) b, Real.rpow_add hz]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsc, integral_const_mul, smul_eq_mul] at hswap
  change _ = Real.Gamma b * (z * (z ^ (s - 1 - b) * lapInt s b z)) at hswap
  have hz1 : z ^ (s - b) = z * z ^ (s - 1 - b) := by
    rw [show s - b = 1 + (s - 1 - b) by ring, Real.rpow_add hz, Real.rpow_one]
  rw [lap, hz1]
  field_simp
  linarith

theorem ker_add_nat (c σ z : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ker (c + k) σ z t = t ^ k * ker c σ z t := by
  unfold ker
  rw [show c + k - 1 = (c - 1) + k by ring, Real.rpow_add ht, Real.rpow_natCast]; ring

/-- Positivity of the moment quadratic form of the weight `ker c σ z` on the half-line. -/
theorem moment_quad_pos {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (σ : ℝ) {m : ℕ} (x : Fin m → ℝ)
    (hx : x ≠ 0) :
    0 < ∑ i : Fin m, ∑ j : Fin m, x i * lapInt (c + (i + j : ℕ)) σ z * x j := by
  have hint : ∀ k : ℕ, IntegrableOn (ker (c + k) σ z) (Ioi 0) := fun k =>
    integrableOn_ker (by positivity) hz σ
  set P : Polynomial ℝ := ∑ i : Fin m, Polynomial.monomial i (x i) with hP
  have hPe : ∀ t, P.eval t = ∑ i : Fin m, x i * t ^ (i : ℕ) := by
    intro t; simp [hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hP0 : P ≠ 0 := by
    intro h
    apply hx
    ext i
    have h1 : P.coeff i = 0 := by rw [h]; simp
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using h1
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ∑ i : Fin m, ∑ j : Fin m,
      x i * ker (c + (i + j : ℕ)) σ z t * x j = (P.eval t) ^ 2 * ker c σ z t := by
    intro t ht
    rw [hPe, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [ker_add_nat c σ z _ ht, pow_add]; ring
  have hI : IntegrableOn (fun t => ∑ i : Fin m, ∑ j : Fin m,
      x i * ker (c + (i + j : ℕ)) σ z t * x j) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hint _).const_mul _).mul_const _
  have heq : ∑ i : Fin m, ∑ j : Fin m, x i * lapInt (c + (i + j : ℕ)) σ z * x j =
      ∫ t in Ioi (0 : ℝ), (P.eval t) ^ 2 * ker c σ z t := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hpt]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hint _).const_mul _).mul_const _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((hint _).const_mul _).mul_const _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    rfl
  rw [heq, setIntegral_pos_iff_support_of_nonneg_ae _ (hI.congr_fun hpt measurableSet_Ioi)]
  · have hsub : Ioi (0 : ℝ) \ (P.roots.toFinset : Set ℝ) ⊆
        Function.support (fun t => (P.eval t) ^ 2 * ker c σ z t) ∩ Ioi 0 := by
      rintro t ⟨ht, hr⟩
      refine ⟨mul_ne_zero (pow_ne_zero 2 fun h => hr ?_) (ker_pos c σ z ht).ne', ht⟩
      simpa [hP0] using h
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (Set.Finite.measure_zero (Finset.finite_toSet _) _)]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (sq_nonneg _) (ker_pos c σ z ht).le

theorem moment_det_pos {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (σ : ℝ) (m : ℕ) :
    0 < (Matrix.of fun i j : Fin m => lapInt (c + (i + j : ℕ)) σ z).det := by
  refine Matrix.PosDef.det_pos (Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩)
  · ext i j; simp [Matrix.conjTranspose_apply, add_comm]
  · have := moment_quad_pos hc hz σ x hx
    simpa [dotProduct, Matrix.mulVec, mul_sum, mul_assoc] using this

theorem Gamma_rising {x : ℝ} (hx : 0 < x) (i : ℕ) :
    Real.Gamma (x + i) = rising x i * Real.Gamma x := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [← add_assoc, Real.Gamma_add_one (by positivity), ih, rising_succ]; ring

/-- Positivity of weighted determinants whose slots are normalized moments. -/
theorem wmat_det_pos_of_moments {a z C σ : ℝ} {k : ℕ} (ha : 0 < a + k) (hz : 0 < z) (hC : 0 < C)
    (v : ℕ → ℝ) (hv : ∀ l : ℕ, Real.Gamma (a + k + l) * v (k + l) =
      C * z ^ l * lapInt (a + k + l) σ z) (m : ℕ) : 0 < (wmat m a k v).det := by
  have hG : ∀ j : ℕ, 0 < Real.Gamma (a + k + j) := fun j => Real.Gamma_pos_of_pos (by positivity)
  have hW : wmat m a k v = Matrix.diagonal (fun i : Fin m => z ^ (i : ℕ)) *
      (Matrix.of fun i j : Fin m => lapInt (a + k + (i + j : ℕ)) σ z) *
      Matrix.diagonal (fun j : Fin m => C * z ^ (j : ℕ) / Real.Gamma (a + k + j)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [wmat, Matrix.of_apply]
    have h1 := hv (i + j)
    have h2 := Gamma_rising (x := a + k + j) (by positivity) i
    rw [show a + k + ((i + j : ℕ) : ℝ) = a + k + j + i by push_cast; ring] at h1 ⊢
    rw [h2, pow_add, ← add_assoc] at h1
    have := (hG j).ne'
    field_simp
    linarith
  rw [hW, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h1 : 0 < ∏ i : Fin m, z ^ (i : ℕ) := prod_pos fun i _ => by positivity
  have h2 : 0 < ∏ j : Fin m, C * z ^ (j : ℕ) / Real.Gamma (a + k + j) :=
    prod_pos fun j _ => div_pos (by positivity) (hG j)
  exact mul_pos (mul_pos h1 (moment_det_pos ha hz σ m)) h2

/-! ## Behaviour as `z → ∞` -/

theorem lap_scaled {b z : ℝ} (hz : 0 < z) (s : ℝ) :
    z ^ b * lap b s z = 1 / Real.Gamma b *
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1) * (1 + u / z) ^ (-s) := by
  have hsub := integral_comp_mul_left_Ioi'
    (fun u => Real.exp (-u) * u ^ (b - 1) * (1 + u / z) ^ (-s)) 0 hz
  rw [mul_zero] at hsub
  rw [← hsub]
  have hsc : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(z * t)) * (z * t) ^ (b - 1) *
      (1 + z * t / z) ^ (-s) = z ^ (b - 1) * ker b s z t := by
    intro t ht
    have ht : 0 < t := ht
    rw [Real.mul_rpow hz.le ht.le, mul_div_cancel_left₀ _ hz.ne', ker]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsc, integral_const_mul, smul_eq_mul, lap]
  change _ = _ * (z * (z ^ (b - 1) * lapInt b s z))
  have hz1 : z ^ b = z * z ^ (b - 1) := by
    rw [show b = 1 + (b - 1) by ring, Real.rpow_add hz, Real.rpow_one]; ring_nf
  rw [hz1]; ring

/-- `z^b I_b(s) → 1` as `z → ∞`. -/
theorem tendsto_lap {b : ℝ} (hb : 0 < b) (s : ℝ) :
    Tendsto (fun z => z ^ b * lap b s z) atTop (𝓝 1) := by
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have hlim : Tendsto (fun z : ℝ =>
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1) * (1 + u / z) ^ (-s)) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (b - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (ker b (-|s|) 1) ?_ ?_
      (integrableOn_ker hb one_pos _) ?_
    · refine Eventually.of_forall fun z => Measurable.aestronglyMeasurable ?_
      fun_prop
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu : 0 < u := hu
      have hz0 : 0 < z := by linarith
      have h1 : 1 ≤ 1 + u / z := by have := div_pos hu hz0; linarith
      have h2 : u / z ≤ u := div_le_self hu.le hz
      rw [Real.norm_of_nonneg (by positivity), ker, neg_neg, one_mul]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_abs s)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg s))
    · filter_upwards with u
      have h1 : Tendsto (fun z : ℝ => 1 + u / z) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := u)).div_atTop tendsto_id)
      have h2 := (h1.rpow_const (p := -s) (Or.inl one_ne_zero)).const_mul
        (Real.exp (-u) * u ^ (b - 1))
      simpa using h2
  have h2 := hlim.const_mul (1 / Real.Gamma b)
  rw [← Real.Gamma_eq_integral hb, one_div_mul_cancel hG] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz using (lap_scaled hz s).symm

theorem wmat_shift (m : ℕ) (a : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    wmat m a k v = wmat m (a + k) 0 (fun l => v (k + l)) := by
  ext i j; simp [wmat, add_assoc]

theorem vandermonde_eq (m : ℕ) (a : ℝ) :
    (wmat m a 0 (fun _ => 1)).det = (Matrix.vandermonde fun i : Fin m => ((i : ℕ) : ℝ)).det := by
  rw [← Matrix.det_vandermonde_add _ a, ← Matrix.det_transpose,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun i : Fin m => ascPochhammer ℝ i)
      (fun i => ascPochhammer_natDegree _ _) (fun i => monic_ascPochhammer _ _)]
  congr 1
  ext i j
  simp [wmat, rising, add_comm]

theorem vandermonde_pos (m : ℕ) (a : ℝ) : 0 < (wmat m a 0 (fun _ => 1)).det := by
  rw [vandermonde_eq, Matrix.det_vandermonde]
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have : i < j := Finset.mem_Ioi.1 hj
  have : (i : ℕ) < j := this
  have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast this
  linarith

/-! ## The determinants as functions of `z` -/

/-- The order-`m` determinant with entries `(a+j)_i I_b(a+i+j)`. -/
noncomputable def W (m : ℕ) (a b z : ℝ) : ℝ := (wmat m a 0 fun l => lap b (a + l) z).det

/-- The derivative of `W` in `z`. -/
noncomputable def dW (m : ℕ) (a b z : ℝ) : ℝ :=
  -b * ddet (wmat m a 0 fun l => lap b (a + l) z) (wmat m a 0 fun l => lap (b + 1) (a + l) z)

theorem hasDerivAt_W (m : ℕ) (a : ℝ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    HasDerivAt (W m a b) (dW m a b z) z := by
  unfold W dW
  rw [← ddet_smul]
  refine hasDerivAt_det (A := fun z => wmat m a 0 fun l => lap b (a + l) z) fun i j => ?_
  simp only [wmat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  convert (hasDerivAt_lap hb hz _).const_mul (rising (a + (0 : ℕ) + j) i) using 1
  ring

theorem tendsto_W (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z => z ^ ((n : ℝ) * b) * W n a b z) atTop (𝓝 (wmat n a 0 fun _ => 1).det) := by
  have h : Tendsto (fun z : ℝ => (z ^ b • wmat n a 0 fun l => lap b (a + l) z)) atTop
      (𝓝 (wmat n a 0 fun _ => 1)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := (tendsto_lap hb (a + (0 + i + j : ℕ))).const_mul (rising (a + (0 : ℕ) + j) i)
    refine this.congr fun z => ?_
    simp only [wmat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h2 := ((continuous_id.matrix_det).tendsto (wmat n a 0 fun _ => 1)).comp h
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  simp only [Function.comp, id, Matrix.det_smul, Fintype.card_fin, W]
  rw [mul_comm (n : ℝ) b, Real.rpow_mul hz.le, Real.rpow_natCast]

theorem W_eventually_pos (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ z in atTop, 0 < W n a b z := by
  filter_upwards [(tendsto_W n a hb).eventually_const_lt (vandermonde_pos n a),
    eventually_gt_atTop (0 : ℝ)] with z h hz
  exact pos_of_mul_pos_right h (by positivity)

/-- `J_b(s) = z I_b(s) + s I_b(s+1)`. -/
noncomputable def lapJ (b s z : ℝ) : ℝ := z * lap b s z + s * lap b (s + 1) z

/-- The determinant `F` of the written proof. -/
noncomputable def FJ (n : ℕ) (c b z : ℝ) : ℝ := (wmat n c 0 fun l => lapJ b (c + l) z).det

theorem lower_lap (a : ℝ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    lower a z (fun l => lap (b + 1) (a + l) z) = fun l : ℕ => lap b (a + l) z := by
  ext l
  rw [lower, ← lap_recurrence hb hz]
  push_cast; rw [add_assoc]

/-- The boxed identity, for every real starting parameter `a = d - n`. -/
theorem W_identity (n : ℕ) (a : ℝ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    z * (dW (n + 1) a b z * W n (a + 2) b z - W (n + 1) a b z * dW n (a + 2) b z) +
      b * W (n + 1) a b z * W n (a + 2) b z =
    b * a * FJ n (a + 1) b z * W (n + 1) (a + 1) (b + 1) z := by
  have h := formal_identity n a z (fun l => lap (b + 1) (a + l) z)
  have e2 : ∀ b, wmat n a 2 (fun l => lap b (a + l) z) =
      wmat n (a + 2) 0 (fun l => lap b (a + 2 + l) z) := by
    intro b; rw [wmat_shift]; push_cast; simp only [add_assoc]
  have e1 : wmat (n + 1) a 1 (fun l => lap (b + 1) (a + l) z) =
      wmat (n + 1) (a + 1) 0 (fun l => lap (b + 1) (a + 1 + l) z) := by
    rw [wmat_shift]; push_cast; simp only [add_assoc]
  have e3 : wmat n a 1 (lower a z fun l => lap b (a + l) z) =
      wmat n (a + 1) 0 (fun l => lapJ b (a + 1 + l) z) := by
    rw [wmat_shift]
    push_cast
    congr 1
    ext l
    simp only [lower, lapJ]
    push_cast
    rw [show a + (1 + (l : ℝ)) = a + 1 + l by ring,
      show a + (1 + (l : ℝ) + 1) = a + 1 + l + 1 by ring]
  rw [lower_lap a hb hz, e1, e2, e2, e3] at h
  unfold dW W FJ
  linear_combination b * h

/-! ## The classical range `a > 0` -/

theorem lap_moment {b c z : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : 0 < z) (l : ℕ) :
    Real.Gamma (c + l) * lap b (c + l) z = z ^ (c - b) * z ^ l * lapInt (c + l) b z := by
  rw [kummer hb (by positivity) hz, show c + l - b = (c - b) + l by ring, Real.rpow_add hz,
    Real.rpow_natCast]

theorem W_pos_of_pos (m : ℕ) {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    0 < W m a b z := by
  refine wmat_det_pos_of_moments (C := z ^ (a - b)) (σ := b) (by simpa using ha) hz
    (by positivity) _ (fun l => ?_) m
  simpa using lap_moment hb ha hz l

theorem lapJ_moment {b c z : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : 0 < z) (l : ℕ) :
    Real.Gamma (c + l) * lapJ b (c + l) z =
      z ^ (c - b + 1) * z ^ l * lapInt (c + l) (b - 1) z := by
  have hs : 0 < c + l := by positivity
  have h1 := kummer hb hs hz
  have h2 := kummer hb (show 0 < c + l + 1 by linarith) hz
  rw [Real.Gamma_add_one hs.ne'] at h2
  have h3 : lapInt (c + l) (b - 1) z = lapInt (c + l) b z + lapInt (c + l + 1) b z := by
    unfold lapInt
    rw [← integral_add (integrableOn_ker hs hz b) (integrableOn_ker (by linarith) hz b)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [ker_succ _ _ _ ht]
    unfold ker
    rw [show -(b - 1) = -b + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    ring
  have h4 : z ^ (c + l + 1 - b) = z ^ (c - b + 1) * z ^ l := by
    rw [show c + l + 1 - b = (c - b + 1) + l by ring, Real.rpow_add hz, Real.rpow_natCast]
  have h5 : z * z ^ (c + l - b) = z ^ (c - b + 1) * z ^ l := by
    rw [← h4, show c + l + 1 - b = 1 + (c + l - b) by ring, Real.rpow_add hz, Real.rpow_one]
  rw [h3, lapJ]
  rw [h4] at h2
  linear_combination z * h1 + h2 + lapInt (c + l) b z * h5

theorem FJ_pos_of_pos (m : ℕ) {c b z : ℝ} (hc : 0 < c) (hb : 0 < b) (hz : 0 < z) :
    0 < FJ m c b z := by
  refine wmat_det_pos_of_moments (C := z ^ (c - b + 1)) (σ := b - 1) (by simpa using hc) hz
    (by positivity) _ (fun l => ?_) m
  simpa using lapJ_moment hb hc hz l

/-- The edge `d = n - 1` when `0 < b < 1`. -/
theorem FJ_pos_zero (m : ℕ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) : 0 < FJ (m + 1) 0 b z := by
  unfold FJ
  set v : ℕ → ℝ := fun l => lapJ b (0 + l) z with hv
  have hv0 : 0 < v 0 := by
    simp only [hv, lapJ]; simpa using mul_pos hz (lap_pos hb hz 0)
  have hminor : 0 < (wmat m 0 2 v).det := by
    refine wmat_det_pos_of_moments (C := z ^ (2 - b + 1)) (σ := b - 1) (by norm_num) hz
      (by positivity) _ (fun l => ?_) m
    have := lapJ_moment hb (show (0 : ℝ) < 2 by norm_num) hz l
    simpa [hv] using this
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero]
  · have h0 : wmat (m + 1) 0 0 v 0 0 = v 0 := by simp [wmat]
    have hs : (wmat (m + 1) 0 0 v).submatrix (Fin.succAbove 0) Fin.succ =
        (wmat (m + 1) 0 0 v).submatrix Fin.succ Fin.succ := by
      ext i j; simp [Fin.succAbove_zero]
    rw [h0, hs, wmat_minor_det]
    have := rising_pos (show (0 : ℝ) < 0 + 1 by norm_num) m
    simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
    positivity
  · intro i _
    have : wmat (m + 1) 0 0 v i.succ 0 = 0 := by
      simp [wmat, rising_succ_left]
    rw [this]; simp

theorem dW_zero (a b z : ℝ) : dW 0 a b z = 0 := by simp [dW, ddet]

theorem W_zero (a b z : ℝ) : W 0 a b z = 1 := by simp [W]

theorem ratio_neg (n : ℕ) {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    dW (n + 1) a b z * W n (a + 2) b z - W (n + 1) a b z * dW n (a + 2) b z < 0 := by
  set u : ℕ → ℝ := fun l => lap b (a + l) z with hu
  set v : ℕ → ℝ := fun l => lap (b + 1) (a + l) z with hv
  have e2 : ∀ b, wmat n (a + 2) 0 (fun l => lap b (a + 2 + l) z) =
      wmat n a 2 (fun l => lap b (a + l) z) := by
    intro b; rw [wmat_shift n a 2]; push_cast; simp only [add_assoc]
  have hE : 0 < (wmat n a 2 u).det := by
    have := W_pos_of_pos n (show 0 < a + 2 by linarith) hb hz
    rwa [W, e2] at this
  have hr : 0 < rising (a + 1) n := rising_pos (by linarith) n
  have hP : 0 < ∏ i : Fin (n + 1), rising a i := prod_pos fun i _ => rising_pos ha i
  have hquad := ddet_ratio_wmat n a u v
  have hsc := quad_scale n a u (wmat (n + 1) a 0 v)
    (Matrix.of fun i j => rising a (i + j) * v (i + j)) (by
      intro i j
      simp only [wmat, Matrix.of_apply]
      have h1 := rising_col a 0 i j
      simp only [zero_add, Nat.cast_zero, add_zero] at h1 ⊢
      rw [← h1]; ring)
  have hx0 : (hmat (n + 1) a u).adjugate 0 0 ≠ 0 := by
    rw [hmat_adj_row n a u 0, adjugate_zero_zero, wmat_minor_det]
    positivity
  have hq := moment_quad_pos ha hz (b + 1) (m := n + 1)
    (fun i => z ^ (i : ℕ) * (hmat (n + 1) a u).adjugate i 0) (by
      intro h
      have := congrFun h 0
      simp at this
      exact hx0 this)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hq2 : ∑ i, ∑ j, (hmat (n + 1) a u).adjugate i 0 *
      (Matrix.of fun i j : Fin (n + 1) => rising a (i + j) * v (i + j)) i j *
        (hmat (n + 1) a u).adjugate j 0 =
      z ^ (a - (b + 1)) / Real.Gamma a * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (z ^ (i : ℕ) * (hmat (n + 1) a u).adjugate i 0) *
          lapInt (a + (i + j : ℕ)) (b + 1) z * (z ^ (j : ℕ) * (hmat (n + 1) a u).adjugate j 0) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply]
    have h1 := lap_moment (show 0 < b + 1 by linarith) ha hz (i + j)
    rw [Gamma_rising ha, pow_add] at h1
    have h2 : rising a (i + j) * v (i + j) = z ^ (a - (b + 1)) / Real.Gamma a *
        (z ^ (i : ℕ) * z ^ (j : ℕ)) * lapInt (a + (i + j : ℕ)) (b + 1) z := by
      simp only [hv]
      field_simp
      linarith
    rw [h2]; ring
  have hpos : 0 < rising (a + 1) n * (ddet (wmat (n + 1) a 0 u) (wmat (n + 1) a 0 v) *
      (wmat n a 2 u).det - (wmat (n + 1) a 0 u).det * ddet (wmat n a 2 u) (wmat n a 2 v)) := by
    rw [hquad]
    refine pos_of_mul_pos_right (a := (∏ i : Fin (n + 1), rising a i) ^ 2) ?_ (by positivity)
    rw [hsc, hq2]
    exact mul_pos (by positivity) hq
  have h3 := pos_of_mul_pos_right hpos hr.le
  unfold dW W
  rw [e2, e2]
  have := mul_pos hb h3
  linarith

theorem dW_neg_of_pos (n : ℕ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    ∀ a, 0 < a → dW (n + 1) a b z < 0 := by
  induction n with
  | zero =>
    intro a ha
    have := ratio_neg 0 ha hb hz
    simpa [dW_zero, W_zero] using this
  | succ n ih =>
    intro a ha
    have h1 := ratio_neg (n + 1) ha hb hz
    have h2 := ih (a + 2) (by linarith)
    have h3 := W_pos_of_pos (n + 1 + 1) ha hb hz
    have h4 := W_pos_of_pos (n + 1) (show 0 < a + 2 by linarith) hb hz
    have h5 := mul_neg_of_pos_of_neg h3 h2
    by_contra h
    have := mul_nonneg (not_lt.1 h) h4.le
    linarith

/-! ## The sign argument -/

/-- The sign conclusion at one parameter point. -/
def Good (n : ℕ) (a b : ℝ) : Prop :=
  ∀ z, 0 < z → 0 < W (n + 1) a b z ∧ dW (n + 1) a b z < 0

theorem good_of_pos (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Good n a b :=
  fun _ hz => ⟨W_pos_of_pos _ ha hb hz, dW_neg_of_pos n hb hz a ha⟩

theorem FJ_pos (m : ℕ)
    (ih : ∀ a b : ℝ, 0 < b → 0 < a + m → (m : ℤ) - 1 ≤ ⌊b⌋ + ⌊a + m⌋ → Good m a b)
    {c b z : ℝ} (hb : 0 < b) (hd : 0 < c + m) (h : (m : ℤ) ≤ ⌊b⌋ + ⌊c + m⌋) (hz : 0 < z) :
    0 < FJ (m + 1) c b z := by
  rcases lt_trichotomy b 1 with hb1 | hb1 | hb1
  · have h0 : ⌊b⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hb.le, hb1⟩
    rw [h0, zero_add, Int.le_floor] at h
    have hc : 0 ≤ c := by push_cast at h; linarith
    rcases hc.eq_or_lt with hc | hc
    · rw [← hc]; exact FJ_pos_zero m hb hz
    · exact FJ_pos_of_pos _ hc hb hz
  · subst hb1
    have : FJ (m + 1) c 1 z = (wmat (m + 1) c 0 fun _ => 1).det := by
      unfold FJ lapJ; simp only [lap_one_recurrence hz]
    rw [this]; exact vandermonde_pos _ _
  · have h1 : FJ (m + 1) c b z = W (m + 1) c (b - 1) z := by
      unfold FJ lapJ W
      have := fun s => lap_recurrence (b := b - 1) (by linarith) hz s
      simp only [sub_add_cancel] at this
      simp only [this]
    rw [h1]
    refine (ih c (b - 1) (by linarith) hd ?_ z hz).1
    rw [Int.floor_sub_one]; linarith

theorem hasDerivAt_ratio (n : ℕ) (a : ℝ) {b z : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hE : 0 < W n (a + 2) b z) :
    HasDerivAt (fun z => z ^ b * W (n + 1) a b z / W n (a + 2) b z)
      (b * a * z ^ (b - 1) * FJ n (a + 1) b z * W (n + 1) (a + 1) (b + 1) z /
        W n (a + 2) b z ^ 2) z := by
  have h1 := (((hasDerivAt_id z).rpow_const (p := b) (Or.inl hz.ne')).fun_mul
    (hasDerivAt_W (n + 1) a hb hz)).fun_div (hasDerivAt_W n (a + 2) hb hz) hE.ne'
  have hid := W_identity n a hb hz
  have hzb : z ^ b = z * z ^ (b - 1) := by
    rw [show b = 1 + (b - 1) by ring, Real.rpow_add hz, Real.rpow_one]; ring_nf
  simp only [id] at h1
  have he : b * a * z ^ (b - 1) * FJ n (a + 1) b z * W (n + 1) (a + 1) (b + 1) z =
      (1 * b * z ^ (b - 1) * W (n + 1) a b z + z ^ b * dW (n + 1) a b z) * W n (a + 2) b z -
        z ^ b * W (n + 1) a b z * dW n (a + 2) b z := by
    rw [hzb]
    linear_combination (-z ^ (b - 1)) * hid
  rw [he]
  exact h1

theorem pos_of_ratio (n : ℕ) {a b : ℝ} (hb : 0 < b) (ha : a ≤ 0)
    (hE : ∀ z, 0 < z → 0 < W n (a + 2) b z) (hF : ∀ z, 0 < z → 0 < FJ n (a + 1) b z)
    (hG : ∀ z, 0 < z → 0 < W (n + 1) (a + 1) (b + 1) z) {z : ℝ} (hz : 0 < z) :
    0 < W (n + 1) a b z := by
  have hd := fun x (hx : x ∈ Ioi (0 : ℝ)) => hasDerivAt_ratio n a hb hx (hE x hx)
  have hanti : AntitoneOn (fun z => z ^ b * W (n + 1) a b z / W n (a + 2) b z) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hd x hx).deriv]
      have hx : 0 < x := hx
      have h1 := hF x hx
      have h2 := hG x hx
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have : 0 ≤ b * x ^ (b - 1) * FJ n (a + 1) b x * W (n + 1) (a + 1) (b + 1) x := by positivity
      nlinarith [mul_nonneg (neg_nonneg.2 ha) this]
  by_contra hneg
  obtain ⟨y, hy, hyz⟩ := ((W_eventually_pos (n + 1) a hb).and (eventually_ge_atTop z)).exists
  have hy0 : 0 < y := by linarith
  have h1 := hanti (Set.mem_Ioi.2 hz) (Set.mem_Ioi.2 hy0) hyz
  have h2 : z ^ b * W (n + 1) a b z / W n (a + 2) b z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hneg)) (hE z hz).le
  have h3 : 0 < y ^ b * W (n + 1) a b y / W n (a + 2) b y :=
    div_pos (by positivity) (hE y hy0)
  simp only at h1
  linarith

/-- The full sign package at order `n`, together with the auxiliary signs when `a ≤ 0`. -/
theorem good_all : ∀ n : ℕ, ∀ a b : ℝ, 0 < b → 0 < a + n → (n : ℤ) - 1 ≤ ⌊b⌋ + ⌊a + n⌋ →
    Good n a b ∧ (a ≤ 0 → ∀ z, 0 < z → 0 < W n (a + 2) b z ∧ dW n (a + 2) b z < 0 ∧
      0 < FJ n (a + 1) b z ∧ 0 < W (n + 1) (a + 1) (b + 1) z) := by
  intro n
  induction n with
  | zero =>
    intro a b hb hd _
    have ha : 0 < a := by simpa using hd
    exact ⟨good_of_pos 0 ha hb, fun h => absurd h (not_le.2 ha)⟩
  | succ m ih =>
    have key : ∀ k : ℕ, ∀ a b : ℝ, 0 < b → -a < k → 0 < a + (m + 1 : ℕ) →
        ((m + 1 : ℕ) : ℤ) - 1 ≤ ⌊b⌋ + ⌊a + (m + 1 : ℕ)⌋ → Good (m + 1) a b ∧
        (a ≤ 0 → ∀ z, 0 < z → 0 < W (m + 1) (a + 2) b z ∧ dW (m + 1) (a + 2) b z < 0 ∧
          0 < FJ (m + 1) (a + 1) b z ∧ 0 < W (m + 1 + 1) (a + 1) (b + 1) z) := by
      intro k
      induction k with
      | zero =>
        intro a b hb hk _ _
        have ha : 0 < a := by simp at hk; exact hk
        exact ⟨good_of_pos _ ha hb, fun h => absurd h (not_le.2 ha)⟩
      | succ k ihk =>
        intro a b hb hk hd hfl
        have hGood : Good (m + 1) (a + 1) (b + 1) := by
          refine (ihk (a + 1) (b + 1) (by linarith) (by push_cast at hk; linarith)
            (by linarith) ?_).1
          rw [Int.floor_add_one, show a + 1 + ((m + 1 : ℕ) : ℝ) = a + ((m + 1 : ℕ) : ℝ) + 1 by ring,
            Int.floor_add_one]
          linarith
        have hEgood : Good m (a + 2) b := by
          have e : a + 2 + (m : ℝ) = a + ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          refine (ih (a + 2) b hb (by rw [e]; linarith) ?_).1
          rw [e, Int.floor_add_one]
          push_cast at hfl ⊢
          linarith
        have hFpos : ∀ z, 0 < z → 0 < FJ (m + 1) (a + 1) b z := by
          intro z hz
          have e : a + 1 + (m : ℝ) = a + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          refine FJ_pos m (fun a b hb hd h => (ih a b hb hd h).1) hb (by rw [e]; exact hd) ?_ hz
          rw [e]; push_cast at hfl ⊢; linarith
        have haux : ∀ z, 0 < z → 0 < W (m + 1) (a + 2) b z ∧ dW (m + 1) (a + 2) b z < 0 ∧
            0 < FJ (m + 1) (a + 1) b z ∧ 0 < W (m + 1 + 1) (a + 1) (b + 1) z :=
          fun z hz => ⟨(hEgood z hz).1, (hEgood z hz).2, hFpos z hz, (hGood z hz).1⟩
        refine ⟨?_, fun _ => haux⟩
        rcases lt_or_ge 0 a with ha | ha
        · exact good_of_pos _ ha hb
        · intro z hz
          have hD := pos_of_ratio (m + 1) hb ha (fun z hz => (haux z hz).1)
            (fun z hz => (haux z hz).2.2.1) (fun z hz => (haux z hz).2.2.2) hz
          refine ⟨hD, ?_⟩
          obtain ⟨hE, hE', hF, hG⟩ := haux z hz
          have hid := W_identity (m + 1) a hb hz
          have h1 : b * a * FJ (m + 1) (a + 1) b z * W (m + 1 + 1) (a + 1) (b + 1) z ≤ 0 := by
            have : 0 ≤ b * FJ (m + 1) (a + 1) b z * W (m + 1 + 1) (a + 1) (b + 1) z := by
              positivity
            nlinarith [mul_nonneg (neg_nonneg.2 ha) this]
          have h2 := mul_neg_of_pos_of_neg (mul_pos hz hD) hE'
          have h3 := mul_pos (mul_pos hb hD) hE
          by_contra hneg
          have h4 := mul_nonneg (mul_nonneg hz.le (not_lt.1 hneg)) hE.le
          nlinarith
    intro a b hb hd hfl
    obtain ⟨k, hk⟩ := exists_nat_gt (-a)
    exact key k a b hb hk hd hfl

/-! ## Simon's determinant -/

/-- Simon's weighted determinant
`D^n_{b,d}(z) = det_{0 ≤ i,j ≤ n} [(d-n+j)_i Ψ(b, b+1-d+n-i-j, z)]`. -/
noncomputable def simonDet (n : ℕ) (b d z : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin (n + 1) =>
    rising (d - n + (j : ℕ)) i * tricomiPsi b (b + 1 - d + n - (i : ℕ) - (j : ℕ)) z).det

/-- The auxiliary determinant `F` of the written proof, of size `n × n`, whose entries are
`(d-n+1+j)_i J(d-n+1+i+j)` with `J(s) = z Ψ(b, b+1-s, z) + s Ψ(b, b-s, z)`. -/
noncomputable def simonAuxDet (n : ℕ) (b d z : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n =>
    rising (d - n + 1 + (j : ℕ)) i *
      (z * tricomiPsi b (b + 1 - (d - n + 1 + (i : ℕ) + (j : ℕ))) z +
        (d - n + 1 + (i : ℕ) + (j : ℕ)) *
          tricomiPsi b (b - (d - n + 1 + (i : ℕ) + (j : ℕ))) z)).det

theorem simonDet_eq_W (n : ℕ) (b d z : ℝ) : simonDet n b d z = W (n + 1) (d - n) b z := by
  unfold simonDet W
  congr 1
  ext i j
  simp only [wmat, Matrix.of_apply]
  rw [← tricomiPsi_eq_lap]
  push_cast
  ring_nf

theorem simonAuxDet_eq_FJ (n : ℕ) (b d z : ℝ) :
    simonAuxDet n b d z = FJ n (d - n + 1) b z := by
  unfold simonAuxDet FJ
  congr 1
  ext i j
  simp only [wmat, Matrix.of_apply, lapJ]
  rw [← tricomiPsi_eq_lap, ← tricomiPsi_eq_lap]
  push_cast
  ring_nf

theorem simonDet_minor (m : ℕ) (b d z : ℝ) :
    simonDet m b (d + 1) z = W (m + 1) (d - (m + 1 : ℕ) + 2) b z := by
  rw [simonDet_eq_W]; push_cast; ring_nf

theorem simonDet_up (n : ℕ) (b d z : ℝ) :
    simonDet n (b + 1) (d + 1) z = W (n + 1) (d - n + 1) (b + 1) z := by
  rw [simonDet_eq_W]; ring_nf

theorem deriv_simonDet (n : ℕ) {b z : ℝ} (d : ℝ) (hb : 0 < b) (hz : 0 < z) :
    HasDerivAt (simonDet n b d) (dW (n + 1) (d - n) b z) z := by
  have h : simonDet n b d = W (n + 1) (d - n) b := funext fun z => simonDet_eq_W n b d z
  rw [h]; exact hasDerivAt_W _ _ hb hz

/-- The determinant is differentiable in `z > 0`, for every real `d`. -/
theorem simonDet_differentiableAt (n : ℕ) {b z : ℝ} (d : ℝ) (hb : 0 < b) (hz : 0 < z) :
    DifferentiableAt ℝ (simonDet n b d) z := (deriv_simonDet n d hb hz).differentiableAt

/-- **The derivative identity** (2) of the written proof, for every order `m + 1 ≥ 1`, all
`b, z > 0` and every real `d`. -/
theorem simonDet_derivative_identity (m : ℕ) {b z : ℝ} (d : ℝ) (hb : 0 < b) (hz : 0 < z) :
    z * (deriv (simonDet (m + 1) b d) z * simonDet m b (d + 1) z -
        simonDet (m + 1) b d z * deriv (simonDet m b (d + 1)) z) +
      b * simonDet (m + 1) b d z * simonDet m b (d + 1) z =
    b * (d - (m + 1 : ℕ)) * simonAuxDet (m + 1) b d z * simonDet (m + 1) (b + 1) (d + 1) z := by
  have h1 : simonDet m b (d + 1) = W (m + 1) (d - (m + 1 : ℕ) + 2) b :=
    funext fun z => simonDet_minor m b d z
  rw [(deriv_simonDet (m + 1) d hb hz).deriv, h1, (hasDerivAt_W _ _ hb hz).deriv,
    simonDet_eq_W, simonAuxDet_eq_FJ, simonDet_up]
  exact W_identity (m + 1) _ hb hz

/-- For `b > 1` the auxiliary determinant is a determinant of the same family. -/
theorem simonAuxDet_eq_simonDet (m : ℕ) {b z : ℝ} (d : ℝ) (hb : 1 < b) (hz : 0 < z) :
    simonAuxDet (m + 1) b d z = simonDet m (b - 1) d z := by
  rw [simonAuxDet_eq_FJ, simonDet_eq_W]
  have := fun s => lap_recurrence (b := b - 1) (by linarith) hz s
  simp only [sub_add_cancel] at this
  unfold FJ lapJ W
  simp only [this]
  push_cast
  ring_nf

/-- The large-`z` limit (6): `z^{(n+1)b} D^n_{b,d}(z) → ∏_{j ≤ n} j!`. -/
theorem simonDet_tendsto (n : ℕ) {b : ℝ} (d : ℝ) (hb : 0 < b) :
    Tendsto (fun z => z ^ (((n : ℝ) + 1) * b) * simonDet n b d z) atTop
      (𝓝 (∏ j ∈ range (n + 1), (j.factorial : ℝ))) := by
  have h := tendsto_W (n + 1) (d - n) hb
  rw [vandermonde_eq, Matrix.det_vandermonde_id_eq_superFactorial] at h
  have hs : ∀ n : ℕ, (n.superFactorial : ℝ) = ∏ j ∈ range (n + 1), (j.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, ← ih, Nat.superFactorial_succ]; push_cast; ring
  rw [hs] at h
  simp only [simonDet_eq_W]
  exact_mod_cast h

/-- **Simon's conjecture.**  For every `n ≥ 1` and all `b, d > 0` with
`⌊b⌋ + ⌊d⌋ ≥ n - 1`, the determinant `D^n_{b,d}` is differentiable, positive and has strictly
negative derivative at every `z > 0`. -/
theorem simon_tricomi_determinant (n : ℕ) (_hn : 1 ≤ n) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : (n : ℤ) - 1 ≤ ⌊b⌋ + ⌊d⌋) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (simonDet n b d) z ∧ 0 < simonDet n b d z ∧
      deriv (simonDet n b d) z < 0 := by
  have h := (good_all n (d - n) b hb (by simpa using hd) (by simpa using hstair)).1 z hz
  refine ⟨simonDet_differentiableAt n d hb hz, ?_, ?_⟩
  · rw [simonDet_eq_W]; exact h.1
  · rw [(deriv_simonDet n d hb hz).deriv]; exact h.2

/-- The determinant is strictly decreasing on the positive half-line. -/
theorem simon_tricomi_strictAntiOn (n : ℕ) (hn : 1 ≤ n) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : (n : ℤ) - 1 ≤ ⌊b⌋ + ⌊d⌋) : StrictAntiOn (simonDet n b d) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx =>
    (simonDet_differentiableAt n d hb hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  exact (simon_tricomi_determinant n hn hb hd hstair hx).2.2

/-- The auxiliary signs in the nonclassical range `d ≤ n`. -/
theorem simon_aux (m : ℕ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : ((m + 1 : ℕ) : ℤ) - 1 ≤ ⌊b⌋ + ⌊d⌋) (hdn : d ≤ (m + 1 : ℕ)) {z : ℝ} (hz : 0 < z) :
    0 < simonDet m b (d + 1) z ∧ deriv (simonDet m b (d + 1)) z < 0 ∧
      0 < simonAuxDet (m + 1) b d z ∧ 0 < simonDet (m + 1) (b + 1) (d + 1) z := by
  have h := (good_all (m + 1) (d - (m + 1 : ℕ)) b hb (by simpa using hd)
    (by simpa using hstair)).2 (by linarith) z hz
  have h1 : simonDet m b (d + 1) = W (m + 1) (d - (m + 1 : ℕ) + 2) b :=
    funext fun z => simonDet_minor m b d z
  rw [h1, (hasDerivAt_W _ _ hb hz).deriv, simonAuxDet_eq_FJ, simonDet_up]
  exact h

/-- **Logarithmic derivative bound.**  In the range `d ≤ n`, the logarithmic derivative of
`D^n_{b,d}` is strictly less than `-b/z`. -/
theorem simon_tricomi_logDeriv_lt (n : ℕ) (hn : 1 ≤ n) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : (n : ℤ) - 1 ≤ ⌊b⌋ + ⌊d⌋) (hdn : d ≤ n) {z : ℝ} (hz : 0 < z) :
    deriv (simonDet n b d) z / simonDet n b d z < -b / z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, hD, -⟩ := simon_tricomi_determinant (m + 1) hn hb hd hstair hz
  obtain ⟨hE, hE', hF, hG⟩ := simon_aux m hb hd hstair hdn hz
  have hid := simonDet_derivative_identity m d hb hz
  have h1 : b * (d - (m + 1 : ℕ)) * simonAuxDet (m + 1) b d z *
      simonDet (m + 1) (b + 1) (d + 1) z ≤ 0 := by
    have : 0 ≤ b * simonAuxDet (m + 1) b d z * simonDet (m + 1) (b + 1) (d + 1) z := by
      positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hdn) this]
  have h2 := mul_neg_of_pos_of_neg (mul_pos hz hD) hE'
  rw [div_lt_div_iff₀ hD hz]
  have h3 : (deriv (simonDet (m + 1) b d) z * z - -b * simonDet (m + 1) b d z) *
      simonDet m b (d + 1) z < 0 := by nlinarith
  have := neg_of_mul_neg_left h3 hE.le
  linarith

/-- The normalized ratio `z^b D^n_{b,d}(z) / D^{n-1}_{b,d+1}(z)`, for `n = m + 1`. -/
noncomputable def simonRatio (m : ℕ) (b d z : ℝ) : ℝ :=
  z ^ b * simonDet (m + 1) b d z / simonDet m b (d + 1) z

theorem simonRatio_hasDerivAt (m : ℕ) {b d : ℝ} (hb : 0 < b) {z : ℝ} (hz : 0 < z)
    (hE : 0 < simonDet m b (d + 1) z) :
    HasDerivAt (simonRatio m b d) (b * (d - (m + 1 : ℕ)) * z ^ (b - 1) *
      simonAuxDet (m + 1) b d z * simonDet (m + 1) (b + 1) (d + 1) z /
        simonDet m b (d + 1) z ^ 2) z := by
  have h : simonRatio m b d = fun z => z ^ b * W (m + 1 + 1) (d - (m + 1 : ℕ)) b z /
      W (m + 1) (d - (m + 1 : ℕ) + 2) b z := by
    funext z; rw [simonRatio, simonDet_eq_W, simonDet_minor]
  rw [h, simonAuxDet_eq_FJ, simonDet_up, simonDet_minor]
  rw [simonDet_minor] at hE
  exact hasDerivAt_ratio (m + 1) _ hb hz hE

/-- For `d < n` the normalized ratio is strictly decreasing on the positive half-line. -/
theorem simonRatio_strictAntiOn (m : ℕ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : ((m + 1 : ℕ) : ℤ) - 1 ≤ ⌊b⌋ + ⌊d⌋) (hdn : d < (m + 1 : ℕ)) :
    StrictAntiOn (simonRatio m b d) (Ioi 0) := by
  have hder := fun x (hx : x ∈ Ioi (0 : ℝ)) =>
    simonRatio_hasDerivAt m hb hx (simon_aux m hb hd hstair hdn.le hx).1
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx =>
    (hder x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hder x hx).deriv]
  obtain ⟨hE, -, hF, hG⟩ := simon_aux m hb hd hstair hdn.le hx
  have hx : 0 < x := hx
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have : 0 < b * x ^ (b - 1) * simonAuxDet (m + 1) b d x *
      simonDet (m + 1) (b + 1) (d + 1) x := by positivity
  nlinarith [mul_pos (sub_pos.2 hdn) this]

/-- The normalized ratio tends to `n!`. -/
theorem simonRatio_tendsto (m : ℕ) {b : ℝ} (d : ℝ) (hb : 0 < b) :
    Tendsto (simonRatio m b d) atTop (𝓝 ((m + 1).factorial : ℝ)) := by
  have h1 := simonDet_tendsto (m + 1) d hb
  have h2 := simonDet_tendsto m (d + 1) hb
  have hne : ∏ j ∈ range (m + 1), (j.factorial : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => by exact_mod_cast j.factorial_ne_zero
  have h3 := h1.div h2 hne
  rw [prod_range_succ, mul_div_cancel_left₀ _ hne] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have e : z ^ ((((m + 1 : ℕ) : ℝ) + 1) * b) = z ^ (((m : ℝ) + 1) * b) * z ^ b := by
    rw [← Real.rpow_add hz]; push_cast; ring_nf
  have hzp : z ^ (((m : ℝ) + 1) * b) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  simp only [Pi.div_apply, simonRatio]
  rw [e, mul_assoc, mul_div_mul_left _ _ hzp]

/-- For `d = n` the normalized ratio is constant, equal to `n!`. -/
theorem simonRatio_eq_factorial (m : ℕ) {b : ℝ} (hb : 0 < b) {z : ℝ} (hz : 0 < z) :
    simonRatio m b (m + 1 : ℕ) z = ((m + 1).factorial : ℝ) := by
  have hd : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hstair : ((m + 1 : ℕ) : ℤ) - 1 ≤ ⌊b⌋ + ⌊((m + 1 : ℕ) : ℝ)⌋ := by
    rw [Int.floor_natCast]; have := Int.floor_nonneg.2 hb.le; linarith
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (simonRatio m b (m + 1 : ℕ)) 0 x := by
    intro x hx
    have := simonRatio_hasDerivAt m hb hx (simon_aux m hb hd hstair le_rfl hx).1
    simpa using this
  have hconst : ∀ x ∈ Ioi (0 : ℝ), simonRatio m b (m + 1 : ℕ) x =
      simonRatio m b (m + 1 : ℕ) z := by
    intro x hx
    refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hx hz
    have h := (hder y hy).hasDerivWithinAt (s := Ioi 0)
    rw [h.hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
    ext; simp
  have hc : Tendsto (simonRatio m b (m + 1 : ℕ)) atTop (𝓝 (simonRatio m b (m + 1 : ℕ) z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (hconst x hx).symm
  exact tendsto_nhds_unique hc (simonRatio_tendsto m _ hb)

/-! ## Simon's staircase -/

/-- Simon's staircase `𝓔_n` in the upper half-plane: `n - 1` horizontal steps, `n` vertical
risers and two infinite horizontal steps.  Points are written `(x, y)`. -/
def staircase (n : ℕ) : Set (ℝ × ℝ) :=
  {p | (∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ (n : ℝ) - k - 1 ≤ p.1 ∧ p.1 ≤ n - k ∧ p.2 = k) ∨
    (∃ k : ℕ, k ≤ n - 1 ∧ p.1 = k ∧ (n : ℝ) - k - 1 ≤ p.2 ∧ p.2 ≤ n - k) ∨
    (p.1 ≤ 0 ∧ p.2 = n) ∨ ((n : ℝ) - 1 ≤ p.1 ∧ p.2 = 0)}

/-- Simon's relation `(x, y) ≻ 𝓔_n`: every `(z, t)` on the staircase has `x ≥ z` or `y ≥ t`. -/
def AboveStaircase (n : ℕ) (x y : ℝ) : Prop := ∀ p ∈ staircase n, p.1 ≤ x ∨ p.2 ≤ y

/-- In the open positive quadrant the staircase condition is `⌊b⌋ + ⌊d⌋ ≥ n - 1`. -/
theorem aboveStaircase_iff (n : ℕ) (hn : 1 ≤ n) {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    AboveStaircase n d b ↔ (n : ℤ) - 1 ≤ ⌊b⌋ + ⌊d⌋ := by
  have hB : 0 ≤ ⌊b⌋ := Int.floor_nonneg.2 hb.le
  have hD : 0 ≤ ⌊d⌋ := Int.floor_nonneg.2 hd.le
  constructor
  · intro h
    by_contra hlt
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hD
    have hkn : k + 1 ≤ n - 1 := by omega
    have h1 := h (((k + 1 : ℕ) : ℝ), (n : ℝ) - (k + 1 : ℕ))
      (Or.inr (Or.inl ⟨k + 1, hkn, rfl, by simp, le_rfl⟩))
    rcases h1 with h1 | h1
    · have : ((k + 1 : ℕ) : ℤ) ≤ ⌊d⌋ := Int.le_floor.2 (by exact_mod_cast h1)
      omega
    · have : (n : ℤ) - (k + 1 : ℕ) ≤ ⌊b⌋ := Int.le_floor.2 (by push_cast at h1 ⊢; exact h1)
      omega
  · rintro h p (⟨k, -, -, -, h2, h3⟩ | ⟨k, -, h1, -, h3⟩ | ⟨h1, -⟩ | ⟨-, h2⟩)
    · by_contra hc
      push Not at hc
      have e1 : ⌊b⌋ < (k : ℤ) := Int.floor_lt.2 (by rw [h3] at hc; exact_mod_cast hc.2)
      have e2 : ⌊d⌋ < (n : ℤ) - k := Int.floor_lt.2 (by push_cast; linarith [hc.1])
      omega
    · by_contra hc
      push Not at hc
      have e1 : ⌊d⌋ < (k : ℤ) := Int.floor_lt.2 (by rw [h1] at hc; exact_mod_cast hc.1)
      have e2 : ⌊b⌋ < (n : ℤ) - k := Int.floor_lt.2 (by push_cast; linarith [hc.2])
      omega
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- **Simon's conjecture, in his own notation.**  Above the staircase `𝓔_n`, in the positive
quadrant, `D^n_{b,d}` is positive with strictly negative derivative on `(0, ∞)`, it is strictly
decreasing there, and for `d ≤ n` its logarithmic derivative is strictly below `-b/z`. -/
theorem simon_tricomi_conjecture (n : ℕ) (hn : 1 ≤ n) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : AboveStaircase n d b) :
    (∀ z : ℝ, 0 < z → DifferentiableAt ℝ (simonDet n b d) z ∧ 0 < simonDet n b d z ∧
      deriv (simonDet n b d) z < 0) ∧
    StrictAntiOn (simonDet n b d) (Ioi 0) ∧
    (d ≤ n → ∀ z : ℝ, 0 < z → deriv (simonDet n b d) z / simonDet n b d z < -b / z) := by
  have h := (aboveStaircase_iff n hn hb hd).1 hstair
  exact ⟨fun z hz => simon_tricomi_determinant n hn hb hd h hz,
    simon_tricomi_strictAntiOn n hn hb hd h,
    fun hdn z hz => simon_tricomi_logDeriv_lt n hn hb hd h hdn hz⟩

end SimonTricomiWronskian
