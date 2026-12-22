import Conjectures.PermExpandersAccounting
import Conjectures.PermExpandersSpectral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Rounding and Small-Group Symmetric Expanders (`rounding.md` §§1–2)

Formalizes the matrix-exponential rounding method and small-group construction of
`results/permutation-group-expanders/rounding.md`:
1. Real symmetric matrix exponential `symmExp A hA` via `Matrix.IsHermitian.eigenvectorUnitary`,
   with exact trace `∑ k, Real.exp (hA.eigenvalues k)`, quadratic Loewner bound
   `symmExp (θ • A) ⪯ 1 + θ • A + θ² • A²` from `exp_le_one_add_add_sq`, and trace monotonicity.
2. Explicit statement of the published Golden–Thompson inequality (`GoldenThompsonIneq`,
   `sources.md` / Vershynin).
3. `matrix_rounding_estimate` (`rounding.md` §1): for `q` independent mean-zero symmetric real
   matrices `X_i` of dimension `d ≥ 1` with norm `≤ 1` and variance sum `≤ V`, and `0 < θ ≤ 1`,
   deterministic potential selection achieves `‖∑ X_i‖_op ≤ θ * V + Real.log (2 * d) / θ`.
4. `small_group_order_symmetric_expander` (`rounding.md` §2): for any finite group `G` and
   `0 < η ≤ 1 / 8`, choosing inversion orbits via `matrix_rounding_estimate` produces a nonempty
   inverse-closed set `S : Finset G` with `S.card ≤ 2 * m` (`m ≥ 2^10 * η⁻² * log (8 |G|)`)
   and `FinsetHasBias S (2 * η / (1 - 2 * η))`.
-/

namespace PermExpanders

open scoped BigOperators Matrix

section MatrixRounding

/-- Spectral matrix exponential of a real symmetric (`IsHermitian`) matrix `A : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def symmExp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  U * Matrix.diagonal (fun k => Real.exp (hA.eigenvalues k)) * star U

/-- Published external input (`rounding.md` §1, `sources.md`):
The Golden–Thompson inequality for real symmetric matrices `A, B`:
`tr(exp(A + B)) ≤ tr(exp(A) * exp(B))`. -/
def GoldenThompsonIneq : Prop :=
  ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
    (symmExp (A + B) (hA.add hB)).trace ≤ (symmExp A hA * symmExp B hB).trace

lemma isHermitian_zero {d : ℕ} : (0 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose]

lemma isHermitian_smul {d : ℕ} (c : ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose] using congrArg (c * ·) h

lemma isHermitian_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (-A).IsHermitian := by
  simpa using isHermitian_smul (-1) hA

lemma isHermitian_sum {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma star_eq_transpose_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    star A = Aᵀ := by
  ext i j
  simp

lemma symmExp_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    symmExp A hA = symmExp B hB := by
  subst h; rfl

lemma symmExp_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (symmExp A hA).trace = ∑ k : Fin d, Real.exp (hA.eigenvalues k) := by
  unfold symmExp
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  rw [Matrix.trace_mul_cycle, hU, one_mul, Matrix.trace_diagonal]

lemma symmExp_zero_trace {d : ℕ} :
    (symmExp (0 : Matrix (Fin d) (Fin d) ℝ) isHermitian_zero).trace = (d : ℝ) := by
  rw [symmExp_trace]
  have h0 : ∀ k : Fin d, isHermitian_zero.eigenvalues k = 0 := by
    intro k
    have hmul := isHermitian_zero.mulVec_eigenvectorBasis k
    have hne : (isHermitian_zero.eigenvectorBasis k : Fin d → ℝ) ≠ 0 := by
      have hn := isHermitian_zero.eigenvectorBasis.orthonormal.ne_zero k
      intro hz; apply hn; ext i; exact congrFun hz i
    simp only [Matrix.zero_mulVec] at hmul
    by_contra hlam
    apply hne
    ext i
    have hi := congrFun hmul i
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hlam
  simp [h0]

/-- Spectral decomposition identity on real matrices:
`A = U * diagonal (hA.eigenvalues) * star U` where `U = hA.eigenvectorUnitary`. -/
lemma isHermitian_eq_conj_diagonal {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
    A = U * Matrix.diagonal hA.eigenvalues * star U := by
  intro U
  have hAU : A * U = U * Matrix.diagonal hA.eigenvalues := by
    ext v i
    rw [Matrix.mul_diagonal, mul_comm (U v i)]
    exact congrFun (hA.mulVec_eigenvectorBasis i) v
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [← hAU, Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- Real quadratic-form identity for `U * diagonal c * star U`. -/
lemma dotProduct_conj_diagonal_mulVec {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin d → ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ ((U * Matrix.diagonal c * star U) *ᵥ v) =
      ∑ k : Fin d, c k * ((star U *ᵥ v) k) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← star_eq_transpose_real]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_; ring

/-- For a real symmetric matrix `A`, `‖A *ᵥ v‖² = ∑ k, (λ_k)^2 * ((star U *ᵥ v) k)^2`. -/
lemma dotProduct_self_mulVec_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (v : Fin d → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) =
      ∑ k : Fin d, (hA.eigenvalues k) ^ 2 * (((star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) k) ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  have hAeq := isHermitian_eq_conj_diagonal hA
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hA2 : A * A = U * Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * star U := by
    calc
      A * A = (U * Matrix.diagonal hA.eigenvalues * star U) *
              (U * Matrix.diagonal hA.eigenvalues * star U) := by rw [← hAeq]
      _ = U * Matrix.diagonal hA.eigenvalues * (star U * U) *
            Matrix.diagonal hA.eigenvalues * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * star U := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun k => hA.eigenvalues k * hA.eigenvalues k) =
                (fun k => (hA.eigenvalues k) ^ 2) := funext fun k => (sq (hA.eigenvalues k)).symm
            rw [hdiag]
  have hsym : Aᵀ = A := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  have h1 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((A * A) *ᵥ v) := by
    calc
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = (v ᵥ* A) ⬝ᵥ (A *ᵥ v) := by rw [hsym]
      _ = v ⬝ᵥ (A *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec v A (A *ᵥ v)).symm
      _ = v ⬝ᵥ ((A * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
  rw [h1, hA2]
  exact dotProduct_conj_diagonal_mulVec U (fun k => (hA.eigenvalues k) ^ 2) v

/-- Unitary invariance of `v ⬝ᵥ v` under `star U`. -/
lemma dotProduct_star_unitary_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (v : Fin d → ℝ) :
    let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
    ∑ k : Fin d, ((star U *ᵥ v) k) ^ 2 = v ⬝ᵥ v := by
  intro U
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have h1 : (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v) = v ⬝ᵥ v := by
    calc
      (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v)
          = (Uᵀ *ᵥ v) ⬝ᵥ (star U *ᵥ v) := by rw [star_eq_transpose_real]
      _ = (v ᵥ* U) ⬝ᵥ (star U *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (U *ᵥ (star U *ᵥ v)) := (Matrix.dotProduct_mulVec v U (star U *ᵥ v)).symm
      _ = v ⬝ᵥ ((U * star U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hU, Matrix.one_mulVec]
  rw [← h1]
  simp only [dotProduct, sq]

/-- Operator-norm bound `‖A *ᵥ v‖² ≤ M² ‖v‖²` ↔ every eigenvalue satisfies `|λ_k| ≤ M`. -/
lemma abs_eigenvalues_le_of_mulVec_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v : Fin d → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ M ^ 2 * (v ⬝ᵥ v)) :
    ∀ k : Fin d, |hA.eigenvalues k| ≤ M := by
  intro k
  let v : Fin d → ℝ := fun i => (hA.eigenvectorBasis k) i
  have hv_eig : A *ᵥ v = hA.eigenvalues k • v := hA.mulVec_eigenvectorBasis k
  have hv_pos : 0 < v ⬝ᵥ v := by
    have hne : v ≠ 0 := by
      have hn := hA.eigenvectorBasis.orthonormal.ne_zero k
      intro hz; apply hn; ext i; exact congrFun hz i
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hle : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    have hpos : 0 < v i * v i := mul_self_pos.mpr hi
    linarith
  have hb := hbound v
  rw [hv_eig] at hb
  have hscale : (hA.eigenvalues k • v) ⬝ᵥ (hA.eigenvalues k • v) =
      (hA.eigenvalues k) ^ 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hscale] at hb
  have hsq : (hA.eigenvalues k) ^ 2 ≤ M ^ 2 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

lemma mulVec_bound_of_abs_eigenvalues_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (_hM : 0 ≤ M)
    (heig : ∀ k : Fin d, |hA.eigenvalues k| ≤ M) :
    ∀ v : Fin d → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ M ^ 2 * (v ⬝ᵥ v) := by
  intro v
  rw [dotProduct_self_mulVec_eq hA v, ← dotProduct_star_unitary_mulVec hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hsq : (hA.eigenvalues k) ^ 2 ≤ M ^ 2 := by
    have h1 := abs_le.mp (heig k)
    nlinarith
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Trace monotonicity for `symmExp`: if `Q` is symmetric and `v ⬝ᵥ (Q *ᵥ v) ≤ c * (v ⬝ᵥ v)`
for all `v`, then `trace (symmExp A hA * Q) ≤ c * trace (symmExp A hA)`! -/
lemma trace_symmExp_mul_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (Q : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}
    (hQ : ∀ v : Fin d → ℝ, v ⬝ᵥ (Q *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    (symmExp A hA * Q).trace ≤ c * (symmExp A hA).trace := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  have hU_col : ∀ k : Fin d, (fun i => U i k) ⬝ᵥ (fun i => U i k) = 1 := by
    intro k
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hkk := congrFun (congrFun hUU k) k
    simpa [Matrix.mul_apply, star_eq_transpose_real, dotProduct] using hkk
  have htr : (symmExp A hA * Q).trace =
      ∑ k : Fin d, Real.exp (hA.eigenvalues k) * ((fun i => U i k) ⬝ᵥ (Q *ᵥ (fun i => U i k))) := by
    unfold symmExp
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun k => Real.exp (hA.eigenvalues k))
    have hcyc : (U * D * star U * Q).trace = (D * (star U * (Q * U))).trace := by
      rw [Matrix.mul_assoc U D (star U), Matrix.mul_assoc U (D * star U) Q,
        Matrix.trace_mul_comm U ((D * star U) * Q)]
      simp only [Matrix.mul_assoc]
    change (U * D * star U * Q).trace = _
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
  rw [htr, symmExp_trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hle := hQ (fun i => U i k)
  rw [hU_col k, mul_one] at hle
  have hexp : 0 ≤ Real.exp (hA.eigenvalues k) := (Real.exp_pos _).le
  nlinarith

/-- Quadratic Loewner upper bound for `symmExp (c • X)` when `|c| ≤ 1` and `‖X‖_op ≤ 1` (`rounding.md` §1):
for every `v : Fin d → ℝ`, `v ⬝ᵥ (symmExp (c • X) *ᵥ v) ≤ v ⬝ᵥ v + c * (v ⬝ᵥ (X *ᵥ v)) + c² * ‖X *ᵥ v‖²`! -/
lemma dotProduct_symmExp_smul_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.IsHermitian)
    {c : ℝ} (hc : |c| ≤ 1)
    (hnorm : ∀ v : Fin d → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ v ⬝ᵥ v)
    (v : Fin d → ℝ) :
    v ⬝ᵥ (symmExp (c • X) (isHermitian_smul c hX) *ᵥ v) ≤
      v ⬝ᵥ v + c * (v ⬝ᵥ (X *ᵥ v)) + c ^ 2 * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) := by
  have hCX := isHermitian_smul c hX
  let Uc : Matrix (Fin d) (Fin d) ℝ := hCX.eigenvectorUnitary
  -- Every eigenvalue `μ_k` of `c • X` satisfies `|μ_k| ≤ 1`!
  have hμ_le : ∀ k : Fin d, |hCX.eigenvalues k| ≤ 1 := by
    refine abs_eigenvalues_le_of_mulVec_bound hCX (by norm_num) fun w => ?_
    rw [Matrix.smul_mulVec]
    have hsc : (c • (X *ᵥ w)) ⬝ᵥ (c • (X *ᵥ w)) = c ^ 2 * ((X *ᵥ w) ⬝ᵥ (X *ᵥ w)) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hsc, one_pow, one_mul]
    have hc2 : c ^ 2 ≤ 1 := by
      have h1 := abs_le.mp hc; nlinarith
    have hnn : 0 ≤ (X *ᵥ w) ⬝ᵥ (X *ᵥ w) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith [hnorm w]
  -- Expand LHS, `v ⬝ᵥ (c • X *ᵥ v)`, and `‖c • X *ᵥ v‖²` in the eigenbasis `Uc` of `c • X`!
  have hLHS : v ⬝ᵥ (symmExp (c • X) hCX *ᵥ v) =
      ∑ k : Fin d, Real.exp (hCX.eigenvalues k) * ((star Uc *ᵥ v) k) ^ 2 :=
    dotProduct_conj_diagonal_mulVec Uc (fun k => Real.exp (hCX.eigenvalues k)) v
  have h1 : v ⬝ᵥ v = ∑ k : Fin d, ((star Uc *ᵥ v) k) ^ 2 :=
    (dotProduct_star_unitary_mulVec hCX v).symm
  have hlin : c * (v ⬝ᵥ (X *ᵥ v)) = ∑ k : Fin d, hCX.eigenvalues k * ((star Uc *ᵥ v) k) ^ 2 := by
    have hmul : c * (v ⬝ᵥ (X *ᵥ v)) = v ⬝ᵥ ((c • X) *ᵥ v) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hdiag : v ⬝ᵥ ((c • X) *ᵥ v) =
        v ⬝ᵥ ((Uc * Matrix.diagonal hCX.eigenvalues * star Uc) *ᵥ v) :=
      congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) (isHermitian_eq_conj_diagonal hCX)
    rw [hmul, hdiag]
    exact dotProduct_conj_diagonal_mulVec Uc hCX.eigenvalues v
  have hquad : c ^ 2 * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) =
      ∑ k : Fin d, (hCX.eigenvalues k) ^ 2 * ((star Uc *ᵥ v) k) ^ 2 := by
    have hmul : c ^ 2 * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) = ((c • X) *ᵥ v) ⬝ᵥ ((c • X) *ᵥ v) := by
      rw [Matrix.smul_mulVec]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hmul]
    exact dotProduct_self_mulVec_eq hCX v
  rw [hLHS, h1, hlin, hquad, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hexp := exp_le_one_add_add_sq (hμ_le k)
  have hsq : 0 ≤ ((star Uc *ᵥ v) k) ^ 2 := sq_nonneg _
  nlinarith

/-- **Matrix Rounding Estimate (`rounding.md` §1):**
Given `q` independent binary choices of mean-zero real symmetric `d × d` matrices (`d ≥ 1`)
with operator norm `≤ 1` and variance sum `≤ V`, and `0 < θ ≤ 1`, under `GoldenThompsonIneq`
there exists a choice `σ : Fin q → Bool` whose sum `S = ∑ i, X i (σ i)` has operator norm
at most `θ * V + Real.log (2 * d) / θ`! -/
theorem matrix_rounding_estimate (hGT : GoldenThompsonIneq)
    {d q : ℕ} (hd : 1 ≤ d) {θ V : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (X : Fin q → Bool → Matrix (Fin d) (Fin d) ℝ)
    (p : Fin q → ℝ) (vVar : Fin q → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hHerm : ∀ i b, (X i b).IsHermitian)
    (hmean : ∀ i, p i • X i true + (1 - p i) • X i false = 0)
    (hnorm : ∀ i b (w : Fin d → ℝ), (X i b *ᵥ w) ⬝ᵥ (X i b *ᵥ w) ≤ w ⬝ᵥ w)
    (hvar : ∀ i (w : Fin d → ℝ),
      p i * ((X i true *ᵥ w) ⬝ᵥ (X i true *ᵥ w)) +
        (1 - p i) * ((X i false *ᵥ w) ⬝ᵥ (X i false *ᵥ w)) ≤ vVar i * (w ⬝ᵥ w))
    (hVsum : ∑ i : Fin q, vVar i ≤ V) :
    ∃ σ : Fin q → Bool,
      let S := ∑ i : Fin q, X i (σ i)
      ∀ w : Fin d → ℝ,
        (S *ᵥ w) ⬝ᵥ (S *ᵥ w) ≤ (θ * V + Real.log (2 * (d : ℝ)) / θ) ^ 2 * (w ⬝ᵥ w) := by
  -- Potential `Φ(B) = tr(exp(θ B)) + tr(exp(-θ B))`!
  let pot : ∀ (B : Matrix (Fin d) (Fin d) ℝ), B.IsHermitian → ℝ := fun B hB =>
    (symmExp (θ • B) (isHermitian_smul θ hB)).trace +
    (symmExp ((-θ) • B) (isHermitian_smul (-θ) hB)).trace
  -- Single-step potential drop: for any symmetric `B` and step `i`, some `b : Bool` gives
  -- `pot (B + X i b) ≤ Real.exp (θ^2 * vVar i) * pot B`!
  have hstep : ∀ (i : Fin q) (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsHermitian),
      ∃ b : Bool,
        pot (B + X i b) (hB.add (hHerm i b)) ≤ Real.exp (θ ^ 2 * vVar i) * pot B hB := by
    intro i B hB
    -- For either sign `c ∈ {θ, -θ}`, `p_i tr(exp(c(B + X_true))) + (1 - p_i) tr(exp(c(B + X_false)))
    -- ≤ (1 + θ^2 vVar i) tr(exp(c B))`!
    have hsign : ∀ (c : ℝ), |c| ≤ 1 → c ^ 2 = θ ^ 2 →
        p i * (symmExp (c • (B + X i true)) (isHermitian_smul c (hB.add (hHerm i true)))).trace +
        (1 - p i) * (symmExp (c • (B + X i false)) (isHermitian_smul c (hB.add (hHerm i false)))).trace ≤
        (1 + θ ^ 2 * vVar i) * (symmExp (c • B) (isHermitian_smul c hB)).trace := by
      intro c hc hc2
      have hGT_b : ∀ b : Bool,
          (symmExp (c • (B + X i b)) (isHermitian_smul c (hB.add (hHerm i b)))).trace ≤
            (symmExp (c • B) (isHermitian_smul c hB) *
              symmExp (c • X i b) (isHermitian_smul c (hHerm i b))).trace := by
        intro b
        rw [symmExp_congr _ ((isHermitian_smul c hB).add (isHermitian_smul c (hHerm i b)))
          (smul_add c B (X i b))]
        exact hGT (c • B) (c • X i b) (isHermitian_smul c hB) (isHermitian_smul c (hHerm i b))
      let Q : Matrix (Fin d) (Fin d) ℝ :=
        p i • symmExp (c • X i true) (isHermitian_smul c (hHerm i true)) +
        (1 - p i) • symmExp (c • X i false) (isHermitian_smul c (hHerm i false))
      have hQ_bound : ∀ w : Fin d → ℝ, w ⬝ᵥ (Q *ᵥ w) ≤ (1 + θ ^ 2 * vVar i) * (w ⬝ᵥ w) := by
        intro w
        have hqt := dotProduct_symmExp_smul_le (hHerm i true) hc (hnorm i true) w
        have hqf := dotProduct_symmExp_smul_le (hHerm i false) hc (hnorm i false) w
        have hmean_w : p i * (w ⬝ᵥ (X i true *ᵥ w)) + (1 - p i) * (w ⬝ᵥ (X i false *ᵥ w)) = 0 := by
          have h0 := congrArg (fun M => w ⬝ᵥ (M *ᵥ w)) (hmean i)
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
            smul_eq_mul, Matrix.zero_mulVec, dotProduct_zero] at h0
          exact h0
        have hQw : w ⬝ᵥ (Q *ᵥ w) =
            p i * (w ⬝ᵥ (symmExp (c • X i true) (isHermitian_smul c (hHerm i true)) *ᵥ w)) +
            (1 - p i) * (w ⬝ᵥ (symmExp (c • X i false) (isHermitian_smul c (hHerm i false)) *ᵥ w)) := by
          simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
            smul_eq_mul]
        rw [hQw]
        have hp_nn : 0 ≤ p i := hp0 i
        have h1p_nn : 0 ≤ 1 - p i := by linarith [hp1 i]
        have hlin_comb :
            p i * (w ⬝ᵥ (symmExp (c • X i true) (isHermitian_smul c (hHerm i true)) *ᵥ w)) +
            (1 - p i) * (w ⬝ᵥ (symmExp (c • X i false) (isHermitian_smul c (hHerm i false)) *ᵥ w)) ≤
            w ⬝ᵥ w + c * (p i * (w ⬝ᵥ (X i true *ᵥ w)) + (1 - p i) * (w ⬝ᵥ (X i false *ᵥ w))) +
            c ^ 2 * (p i * ((X i true *ᵥ w) ⬝ᵥ (X i true *ᵥ w)) +
              (1 - p i) * ((X i false *ᵥ w) ⬝ᵥ (X i false *ᵥ w))) := by
          nlinarith [mul_le_mul_of_nonneg_left hqt hp_nn, mul_le_mul_of_nonneg_left hqf h1p_nn]
        rw [hmean_w, mul_zero, add_zero, hc2] at hlin_comb
        have hv := mul_le_mul_of_nonneg_left (hvar i w) (sq_nonneg θ)
        linarith
      have htr_lin :
          p i * (symmExp (c • B) (isHermitian_smul c hB) *
              symmExp (c • X i true) (isHermitian_smul c (hHerm i true))).trace +
          (1 - p i) * (symmExp (c • B) (isHermitian_smul c hB) *
              symmExp (c • X i false) (isHermitian_smul c (hHerm i false))).trace =
          (symmExp (c • B) (isHermitian_smul c hB) * Q).trace := by
        simp only [Q, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      calc
        p i * (symmExp (c • (B + X i true)) _).trace +
            (1 - p i) * (symmExp (c • (B + X i false)) _).trace
            ≤ p i * (symmExp (c • B) _ * symmExp (c • X i true) _).trace +
              (1 - p i) * (symmExp (c • B) _ * symmExp (c • X i false) _).trace := by
              nlinarith [hp0 i, hp1 i, hGT_b true, hGT_b false]
        _ = (symmExp (c • B) _ * Q).trace := htr_lin
        _ ≤ (1 + θ ^ 2 * vVar i) * (symmExp (c • B) _).trace :=
              trace_symmExp_mul_le (c • B) (isHermitian_smul c hB) Q hQ_bound
    have hpos_sign := hsign θ (by rw [abs_of_pos hθ0]; exact hθ1) rfl
    have hneg_sign := hsign (-θ) (by rw [abs_neg, abs_of_pos hθ0]; exact hθ1) (by ring)
    have hpot_nn : 0 ≤ pot B hB := by
      dsimp only [pot]; rw [symmExp_trace, symmExp_trace]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    have h1_le_exp : 1 + θ ^ 2 * vVar i ≤ Real.exp (θ ^ 2 * vVar i) := by
      linarith [Real.add_one_le_exp (θ ^ 2 * vVar i)]
    have hexp_bound : p i * pot (B + X i true) (hB.add (hHerm i true)) +
        (1 - p i) * pot (B + X i false) (hB.add (hHerm i false)) ≤
        Real.exp (θ ^ 2 * vVar i) * pot B hB := by
      have h1 : p i * pot (B + X i true) (hB.add (hHerm i true)) +
          (1 - p i) * pot (B + X i false) (hB.add (hHerm i false)) ≤
          (1 + θ ^ 2 * vVar i) * pot B hB := by
        dsimp only [pot]
        linarith [hpos_sign, hneg_sign]
      nlinarith
    by_contra hnone
    push Not at hnone
    have ht := hnone true
    have hf := hnone false
    have hp_nn : 0 ≤ p i := hp0 i
    have h1p_nn : 0 ≤ 1 - p i := by linarith [hp1 i]
    have h1 : p i * (Real.exp (θ ^ 2 * vVar i) * pot B hB) ≤
        p i * pot (B + X i true) (hB.add (hHerm i true)) :=
      mul_le_mul_of_nonneg_left ht.le hp_nn
    have h2 : (1 - p i) * (Real.exp (θ ^ 2 * vVar i) * pot B hB) ≤
        (1 - p i) * pot (B + X i false) (hB.add (hHerm i false)) :=
      mul_le_mul_of_nonneg_left hf.le h1p_nn
    by_cases hp_pos : 0 < p i
    · have h1' := mul_lt_mul_of_pos_left ht hp_pos; linarith
    · have h1p_pos : 0 < 1 - p i := by linarith
      have h2' := mul_lt_mul_of_pos_left hf h1p_pos; linarith
  -- Inductively select `σ : Fin k → Bool` for `k ≤ q` maintaining
  -- `pot (∑_{j < k} X j (σ j)) ≤ 2 * d * Real.exp (θ^2 * ∑_{j < k} vVar j)`!
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ q),
      ∃ σ : Fin k → Bool,
        let B := ∑ j : Fin k, X ⟨j.1, by omega⟩ (σ j)
        have hB : B.IsHermitian := isHermitian_sum _ _ fun j _ => hHerm _ _
        pot B hB ≤ (2 * (d : ℝ)) * Real.exp (θ ^ 2 * ∑ j : Fin k, vVar ⟨j.1, by omega⟩) by
    obtain ⟨σ, hσ⟩ := hrec q le_rfl
    refine ⟨σ, fun w => ?_⟩
    let S := ∑ i : Fin q, X i (σ i)
    have hS : S.IsHermitian := isHermitian_sum _ _ fun i _ => hHerm i (σ i)
    have hpot_le : pot S hS ≤ (2 * (d : ℝ)) * Real.exp (θ ^ 2 * V) := by
      have h1 : Real.exp (θ ^ 2 * ∑ i : Fin q, vVar i) ≤ Real.exp (θ ^ 2 * V) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVsum (sq_nonneg θ))
      have hd_nn : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
      exact hσ.trans (mul_le_mul_of_nonneg_left h1 hd_nn)
    -- Extract eigenvalue bound `|λ_k(S)| ≤ θ * V + log(2 d) / θ` from `pot S ≤ 2 d * exp(θ^2 V)`!
    have hM_nn : 0 ≤ θ * V + Real.log (2 * (d : ℝ)) / θ := by
      -- Since `2 * d ≥ 2 > 1`, `log(2 d) > 0`, and note `V` might be ≥ 0 from `hvar` on `e_0`!
      have hV_nn : 0 ≤ V := by
        let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
        have he0 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
        have hvi_nn : ∀ i : Fin q, 0 ≤ vVar i := fun i => by
          have hv := hvar i e0
          rw [he0, mul_one] at hv
          have hnn1 : 0 ≤ (X i true *ᵥ e0) ⬝ᵥ (X i true *ᵥ e0) :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          have hnn2 : 0 ≤ (X i false *ᵥ e0) ⬝ᵥ (X i false *ᵥ e0) :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          nlinarith [hp0 i, hp1 i]
        exact (Finset.sum_nonneg fun i _ => hvi_nn i).trans hVsum
      have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ)) :=
        Real.log_nonneg (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith)
      positivity
    refine mulVec_bound_of_abs_eigenvalues_le hS hM_nn (fun k => ?_) w
    -- Show `Real.exp (θ * |λ_k(S)|) ≤ pot S hS`!
    have hexp_le_pot : Real.exp (θ * |hS.eigenvalues k|) ≤ pot S hS := by
      -- For either `c = θ` or `c = -θ`, `c * hS.eigenvalues k` is an eigenvalue of `c • S`
      -- (or simply evaluate `v_k ⬝ᵥ (symmExp (c • S) *ᵥ v_k)`? Even easier: `tr(symmExp (c • S))`
      -- = `∑_j exp(λ_j(c • S))`, and `v_k` is an eigenvector of `c • S` with eigenvalue `c * λ_k` →
      -- wait: `v_k ⬝ᵥ (symmExp (c • S) *ᵥ v_k) = exp(c * λ_k)`? Wait: let's prove `exp(c * λ_k) ≤ tr(symmExp (c • S))`
      -- directly via `v_k ⬝ᵥ ((c • S) *ᵥ v_k) = c * λ_k` + Jensen on `exp`!!)
      have hjensen : ∀ (c : ℝ),
          Real.exp (c * hS.eigenvalues k) ≤ (symmExp (c • S) (isHermitian_smul c hS)).trace := by
        intro c
        let hCS := isHermitian_smul c hS
        let v : Fin d → ℝ := fun i => (hS.eigenvectorBasis k) i
        have hv_norm : v ⬝ᵥ v = 1 := by
          let U : Matrix (Fin d) (Fin d) ℝ := hS.eigenvectorUnitary
          have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
          have hkk := congrFun (congrFun hUU k) k
          simpa [U, v, Matrix.mul_apply, star_eq_transpose_real, dotProduct] using hkk
        have hv_eig : (c • S) *ᵥ v = (c * hS.eigenvalues k) • v := by
          rw [Matrix.smul_mulVec, hS.mulVec_eigenvectorBasis k, smul_smul]
        let Uc : Matrix (Fin d) (Fin d) ℝ := hCS.eigenvectorUnitary
        let w : Fin d → ℝ := fun j => ((star Uc *ᵥ v) j) ^ 2
        have hw_nn : ∀ j, 0 ≤ w j := fun j => sq_nonneg _
        have hw_sum : ∑ j : Fin d, w j = 1 := by
          rw [dotProduct_star_unitary_mulVec hCS v, hv_norm]
        have hmean_eig : ∑ j : Fin d, w j * hCS.eigenvalues j = c * hS.eigenvalues k := by
          have h1 : v ⬝ᵥ ((c • S) *ᵥ v) = c * hS.eigenvalues k := by
            rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
          have h2 : v ⬝ᵥ ((c • S) *ᵥ v) =
              v ⬝ᵥ ((Uc * Matrix.diagonal hCS.eigenvalues * star Uc) *ᵥ v) :=
            congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) (isHermitian_eq_conj_diagonal hCS)
          rw [← h1, h2, dotProduct_conj_diagonal_mulVec]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [w]; ring
        -- Since `w j ≥ 0`, `∑ w j = 1`, `max_j (hCS.eigenvalues j) ≥ c * hS.eigenvalues k`!
        obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
          hCS.eigenvalues ⟨k, Finset.mem_univ k⟩
        have hle_max : c * hS.eigenvalues k ≤ hCS.eigenvalues jmax := by
          rw [← hmean_eig]
          calc
            ∑ j : Fin d, w j * hCS.eigenvalues j
                ≤ ∑ j : Fin d, w j * hCS.eigenvalues jmax :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjmax j (Finset.mem_univ j)) (hw_nn j)
            _ = (∑ j : Fin d, w j) * hCS.eigenvalues jmax := (Finset.sum_mul _ _ _).symm
            _ = hCS.eigenvalues jmax := by rw [hw_sum, one_mul]
        rw [symmExp_trace]
        exact (Real.exp_le_exp.mpr hle_max).trans
          (Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ jmax))
      dsimp only [pot]
      have htr_pos1 : 0 ≤ (symmExp (θ • S) (isHermitian_smul θ hS)).trace := by
        rw [symmExp_trace]; exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      have htr_pos2 : 0 ≤ (symmExp ((-θ) • S) (isHermitian_smul (-θ) hS)).trace := by
        rw [symmExp_trace]; exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      rcases le_or_gt 0 (hS.eigenvalues k) with hge | hlt
      · rw [abs_of_nonneg hge]; linarith [hjensen θ]
      · rw [abs_of_neg hlt, mul_neg, ← neg_mul]; linarith [hjensen (-θ)]
    have hexp_le : Real.exp (θ * |hS.eigenvalues k|) ≤ (2 * (d : ℝ)) * Real.exp (θ ^ 2 * V) :=
      hexp_le_pot.trans hpot_le
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_mul (ne_of_gt h2d_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    have h1 : θ * |hS.eigenvalues k| ≤ θ * (θ * V + Real.log (2 * (d : ℝ)) / θ) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hθ0)]
      linarith
    exact le_of_mul_le_mul_left h1 hθ0
  -- Prove `hrec` by induction on `k`!
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    have hB0 : (∑ j : Fin 0, X ⟨j.1, by omega⟩ (Fin.elim0 j)) = 0 := by simp
    have hsum0 : (∑ j : Fin 0, vVar ⟨j.1, by omega⟩) = 0 := by simp
    dsimp only [pot]
    have h1 : symmExp (θ • ∑ j : Fin 0, X ⟨j.1, by omega⟩ (Fin.elim0 j))
        (isHermitian_smul θ (isHermitian_sum _ _ fun j _ => hHerm _ _)) =
        symmExp 0 isHermitian_zero := symmExp_congr _ _ (by rw [hB0, smul_zero])
    have h2 : symmExp ((-θ) • ∑ j : Fin 0, X ⟨j.1, by omega⟩ (Fin.elim0 j))
        (isHermitian_smul (-θ) (isHermitian_sum _ _ fun j _ => hHerm _ _)) =
        symmExp 0 isHermitian_zero := symmExp_congr _ _ (by rw [hB0, smul_zero])
    rw [h1, h2, symmExp_zero_trace, hsum0, mul_zero, Real.exp_zero, mul_one]
    linarith
  | succ k ih =>
    intro hk
    obtain ⟨σ, hσ⟩ := ih (by omega)
    let B := ∑ j : Fin k, X ⟨j.1, by omega⟩ (σ j)
    have hB : B.IsHermitian := isHermitian_sum _ _ fun j _ => hHerm _ _
    obtain ⟨b, hb⟩ := hstep ⟨k, by omega⟩ B hB
    let σ' : Fin (k + 1) → Bool := fun j => if hj : j.1 < k then σ ⟨j.1, hj⟩ else b
    have hB' : ∑ j : Fin (k + 1), X ⟨j.1, by omega⟩ (σ' j) = B + X ⟨k, by omega⟩ b := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [σ', j.isLt]
      · simp [σ']
    have hv' : ∑ j : Fin (k + 1), vVar ⟨j.1, by omega⟩ =
        (∑ j : Fin k, vVar ⟨j.1, by omega⟩) + vVar ⟨k, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    refine ⟨σ', ?_⟩
    dsimp only
    have hpot_eq : ∀ (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
        (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian), M₁ = M₂ → pot M₁ h1 = pot M₂ h2 := by
      rintro _ _ _ _ rfl; rfl
    rw [hpot_eq _ _ (isHermitian_sum _ _ fun j _ => hHerm _ _)
      (hB.add (hHerm ⟨k, by omega⟩ b)) hB', hv', mul_add, Real.exp_add]
    calc
      pot (B + X ⟨k, by omega⟩ b) (hB.add (hHerm ⟨k, by omega⟩ b))
          ≤ Real.exp (θ ^ 2 * vVar ⟨k, by omega⟩) * pot B hB := hb
      _ ≤ Real.exp (θ ^ 2 * vVar ⟨k, by omega⟩) *
            ((2 * (d : ℝ)) * Real.exp (θ ^ 2 * ∑ j : Fin k, vVar ⟨j.1, by omega⟩)) :=
          mul_le_mul_of_nonneg_left hσ (Real.exp_pos _).le
      _ = (2 * (d : ℝ)) * (Real.exp (θ ^ 2 * ∑ j : Fin k, vVar ⟨j.1, by omega⟩) *
            Real.exp (θ ^ 2 * vVar ⟨k, by omega⟩)) := by ring

end MatrixRounding

section SmallGroupOrder

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Small-Group Symmetric Expander (`rounding.md` §2):**
Under `GoldenThompsonIneq`, for ANY finite group `G` (`N = |G|`) and `0 < η ≤ 1 / 8`,
for any real threshold `m` satisfying `8 * Real.log (2 * (N + 1)) / η ^ 2 ≤ m`,
there exists a nonempty inverse-closed set `S : Finset G` with
`(S.card : ℝ) ≤ (1 + 2 * η) * m` (and `S.card ≤ N`) and `FinsetHasBias S (2 * η / (1 - 2 * η))`! -/
theorem small_group_order_symmetric_expander (hGT : GoldenThompsonIneq)
    {η m : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hm_ge : 8 * Real.log (2 * ((Fintype.card G : ℝ) + 1)) / η ^ 2 ≤ m) :
    ∃ S : Finset G,
      S.Nonempty ∧
      (∀ g : G, g ∈ S ↔ g⁻¹ ∈ S) ∧
      (S.card : ℝ) ≤ (1 + 2 * η) * m ∧
      FinsetHasBias S (2 * η / (1 - 2 * η)) := by
  classical
  let N := Fintype.card G
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hbias_nn : 0 ≤ 2 * η / (1 - 2 * η) := div_nonneg (by linarith) (by linarith)
  by_cases hN_le : (N : ℝ) ≤ m
  · -- Take `S = Finset.univ` (`bias = 0`, `|S| = N ≤ m ≤ (1 + 2 η) m`).
    refine ⟨Finset.univ, Finset.univ_nonempty, fun _ => by simp, ?_,
      Finset.univ_nonempty, hbias_nn, fun f hf => ?_⟩
    · rw [Finset.card_univ]
      have hm_nn : 0 ≤ m := le_trans hNpos.le hN_le
      nlinarith
    · have hzero : cayleyAvgFinset (Finset.univ : Finset G) f = 0 := by
        ext x
        unfold cayleyAvgFinset regAction
        have hsum : ∑ s : G, f (s⁻¹ * x) = 0 := by
          have h := Fintype.sum_equiv
            { toFun := fun s => s⁻¹ * x
              invFun := fun y => x * y⁻¹
              left_inv := fun s => by simp
              right_inv := fun y => by simp }
            (fun s : G => f (s⁻¹ * x)) f (fun _ => rfl)
          rw [h]; exact hf
        simp [hsum]
      rw [hzero]
      have : normSq (0 : G → ℝ) = 0 := by simp [normSq, innerProd]
      rw [this]
      exact mul_nonneg (sq_nonneg _) (normSq_nonneg f)
  · push Not at hN_le
    have hm_pos : 0 < m := by
      have hlog_pos : 0 < Real.log (2 * ((N : ℝ) + 1)) :=
        Real.log_pos (by have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith)
      have hdiv_pos : 0 < 8 * Real.log (2 * ((N : ℝ) + 1)) / η ^ 2 := by positivity
      linarith
    let p : ℝ := m / (N : ℝ)
    have hp0 : 0 ≤ p := div_nonneg hm_pos.le hNpos.le
    have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hN_le.le
    -- Partition `G` into inversion orbits `O = {g, g⁻¹}`!
    let orbFinset : Finset (Finset G) := Finset.univ.image fun g : G => ({g, g⁻¹} : Finset G)
    let q := orbFinset.card
    let eOrb : Fin q ≃ orbFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe orbFinset)).symm
    have hq_le : q ≤ N := by
      simpa [q, orbFinset, N] using Finset.card_image_le (s := (Finset.univ : Finset G))
        (f := fun g : G => ({g, g⁻¹} : Finset G))
    have horb_inv : ∀ (i : Fin q) (g : G), g ∈ (eOrb i).1 ↔ g⁻¹ ∈ (eOrb i).1 := by
      intro i g
      rcases Finset.mem_image.mp (eOrb i).2 with ⟨a, _, ha⟩
      rw [← ha]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (inv_inv a)
      · rintro (h | h)
        · exact Or.inr (by simpa using congrArg Inv.inv h)
        · exact Or.inl (by simpa using congrArg Inv.inv h)
    have horb_card : ∀ i : Fin q, (eOrb i).1.card ≤ 2 := by
      intro i
      rcases Finset.mem_image.mp (eOrb i).2 with ⟨a, _, ha⟩
      rw [← ha]; exact Finset.card_le_two
    have horb_disj : ∀ i j : Fin q, i ≠ j → Disjoint (eOrb i).1 (eOrb j).1 := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp (eOrb i).2 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp (eOrb j).2 with ⟨b, _, hb⟩
      have hsame : ({a, a⁻¹} : Finset G) = {b, b⁻¹} := by
        rw [← ha] at hx1; rw [← hb] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | h
        · rfl
        · rw [h, inv_inv]; ext y; simp; tauto
        · rw [inv_inv]; ext y; simp; tauto
        · have hab : a = b := inv_inj.mp h
          rw [hab]
      exact hij (eOrb.injective (Subtype.ext (ha.symm.trans (hsame.trans hb))))
    have horb_cover : ∀ g : G, ∃ i : Fin q, g ∈ (eOrb i).1 := by
      intro g
      have hmem : ({g, g⁻¹} : Finset G) ∈ orbFinset :=
        Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
      exact ⟨eOrb.symm ⟨{g, g⁻¹}, hmem⟩, by simp⟩
    -- Build the `(N + 1) × (N + 1)` real symmetric orbit matrices `M_i`:
    -- top-left `N × N` block = `(1/2) ∑_{g ∈ O_i} (P_g - J)`, bottom-right `1 × 1` = `|O_i| / 2`!
    let eG : Fin N ≃ G := (Fintype.equivFin G).symm
    let M : Fin q → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i =>
      Matrix.of fun r c =>
        if hr : r.1 < N then
          if hc : c.1 < N then
            (∑ g ∈ (eOrb i).1, ((if g⁻¹ * eG ⟨r.1, hr⟩ = eG ⟨c.1, hc⟩ then (1 : ℝ) else 0) -
              1 / (N : ℝ))) / 2
          else 0
        else
          if hc : c.1 < N then 0 else ((eOrb i).1.card : ℝ) / 2
    have hM_herm : ∀ i : Fin q, (M i).IsHermitian := by
      intro i
      ext r c
      simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
      by_cases hr : r.1 < N <;> by_cases hc : c.1 < N
      · simp only [hr, hc, ↓reduceDIte]
        congr 1
        refine Finset.sum_bij (fun g _ => g⁻¹) (fun g hg => (horb_inv i g).mp hg)
          (fun _ _ _ _ h => inv_inj.mp h)
          (fun g hg => ⟨g⁻¹, (horb_inv i g⁻¹).mpr (by simpa using hg), inv_inv g⟩) fun g _ => ?_
        have hiff : (g⁻¹ * eG ⟨c.1, hc⟩ = eG ⟨r.1, hr⟩) ↔ (g⁻¹⁻¹ * eG ⟨r.1, hr⟩ = eG ⟨c.1, hc⟩) := by
          rw [inv_inv]
          exact ⟨fun h => by rw [← h, mul_inv_cancel_left], fun h => by rw [← h, inv_mul_cancel_left]⟩
        simp [hiff]
      · simp [hr, hc]
      · simp [hr, hc]
      · simp [hr, hc]
    -- Show `‖M i *ᵥ w‖² ≤ w ⬝ᵥ w` for every `i` and `w : Fin (N + 1) → ℝ`!
    have hM_norm : ∀ (i : Fin q) (w : Fin (N + 1) → ℝ),
        (M i *ᵥ w) ⬝ᵥ (M i *ᵥ w) ≤ w ⬝ᵥ w := by
      intro i w
      let f : G → ℝ := fun x => w (eG.symm x).castSucc
      let avg : ℝ := (∑ x : G, f x) / (N : ℝ)
      let f0 : G → ℝ := fun x => f x - avg
      have hf0_le : normSq f0 ≤ normSq f := by
        have hdecomp : normSq f = normSq f0 + (N : ℝ) * avg ^ 2 := by
          simp only [normSq_eq_sum_sq, f0]
          have h1 : ∑ x : G, (f x - avg) ^ 2 =
              (∑ x : G, (f x) ^ 2) - 2 * avg * (∑ x : G, f x) + (N : ℝ) * avg ^ 2 := by
            calc
              ∑ x : G, (f x - avg) ^ 2 = ∑ x : G, ((f x) ^ 2 - 2 * avg * f x + avg ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
              _ = (∑ x : G, (f x) ^ 2) - 2 * avg * (∑ x : G, f x) + (N : ℝ) * avg ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
          have hsumf : ∑ x : G, f x = (N : ℝ) * avg := by
            dsimp only [avg]; field_simp [ne_of_gt hNpos]
          rw [h1, hsumf]; ring
        have hnn : 0 ≤ (N : ℝ) * avg ^ 2 := by positivity
        linarith
      have hMw_top : ∀ r : Fin N,
          (M i *ᵥ w) r.castSucc =
            (∑ g ∈ (eOrb i).1, regAction g f0 (eG r)) / 2 := by
        intro r
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hlast : M i r.castSucc (Fin.last N) * w (Fin.last N) = 0 := by
          simp [M, r.isLt]
        rw [hlast, add_zero]
        have hsum_eq : ∑ c : Fin N, M i r.castSucc c.castSucc * w c.castSucc =
            (∑ g ∈ (eOrb i).1, ∑ c : Fin N,
              ((if g⁻¹ * eG r = eG c then (1 : ℝ) else 0) - 1 / (N : ℝ)) * w c.castSucc) / 2 := by
          simp only [M, Matrix.of_apply, Fin.val_castSucc, r.isLt, Fin.isLt, ↓reduceDIte,
            div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum_eq]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ c : Fin N, (if g⁻¹ * eG r = eG c then (1 : ℝ) else 0) * w c.castSucc =
            f (g⁻¹ * eG r) := by
          rw [Finset.sum_eq_single (eG.symm (g⁻¹ * eG r))]
          · simp [f]
          · intro c _ hne
            have hne' : g⁻¹ * eG r ≠ eG c := fun h => hne (by rw [h, eG.symm_apply_apply])
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ c : Fin N, (1 / (N : ℝ)) * w c.castSucc = avg := by
          rw [← Finset.mul_sum, one_div_mul_eq_div]
          congr 1
          exact Fintype.sum_equiv eG (fun c => w c.castSucc) f (fun c => by simp [f])
        rw [h1, h2]; rfl
      have hMw_bot : (M i *ᵥ w) (Fin.last N) = (((eOrb i).1.card : ℝ) / 2) * w (Fin.last N) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have htop0 : ∑ c : Fin N, M i (Fin.last N) c.castSucc * w c.castSucc = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [M, c.isLt]
        rw [htop0, zero_add]
        simp [M]
      rw [dotProduct, Fin.sum_univ_castSucc, dotProduct, Fin.sum_univ_castSucc]
      have hbot_le : (M i *ᵥ w) (Fin.last N) * (M i *ᵥ w) (Fin.last N) ≤
          w (Fin.last N) * w (Fin.last N) := by
        rw [hMw_bot]
        have hc_le : ((eOrb i).1.card : ℝ) / 2 ≤ 1 := by
          have : ((eOrb i).1.card : ℝ) ≤ 2 := by
            have := Nat.cast_le (α := ℝ).mpr (horb_card i)
            simpa using this
          linarith
        have hc_nn : 0 ≤ ((eOrb i).1.card : ℝ) / 2 :=
          div_nonneg (Nat.cast_nonneg _) (by norm_num)
        have hc2 : (((eOrb i).1.card : ℝ) / 2) ^ 2 ≤ 1 := by nlinarith
        calc
          (((eOrb i).1.card : ℝ) / 2 * w (Fin.last N)) *
              (((eOrb i).1.card : ℝ) / 2 * w (Fin.last N))
              = (((eOrb i).1.card : ℝ) / 2) ^ 2 * (w (Fin.last N) * w (Fin.last N)) := by ring
          _ ≤ 1 * (w (Fin.last N) * w (Fin.last N)) :=
              mul_le_mul_of_nonneg_right hc2 (mul_self_nonneg _)
          _ = w (Fin.last N) * w (Fin.last N) := one_mul _
      have htop_le : ∑ r : Fin N, (M i *ᵥ w) r.castSucc * (M i *ᵥ w) r.castSucc ≤
          ∑ r : Fin N, w r.castSucc * w r.castSucc := by
        have hLHS : ∑ r : Fin N, (M i *ᵥ w) r.castSucc * (M i *ᵥ w) r.castSucc =
            normSq (fun x => (∑ g ∈ (eOrb i).1, regAction g f0 x) / 2) := by
          simp_rw [hMw_top]
          exact Fintype.sum_equiv eG _ _ (fun _ => rfl)
        have hRHS : ∑ r : Fin N, w r.castSucc * w r.castSucc = normSq f :=
          Fintype.sum_equiv eG (fun r => w r.castSucc * w r.castSucc) (fun x => f x * f x)
            (fun r => by simp [f])
        rw [hLHS, hRHS]
        -- Since `|O_i| ≤ 2`, `‖(1/2) ∑_{g ∈ O_i} L_g f0‖² ≤ (|O_i| / 2)² ‖f0‖² ≤ ‖f0‖² ≤ ‖f‖²`!
        have hpt : ∀ x : G, ((∑ g ∈ (eOrb i).1, regAction g f0 x) / 2) ^ 2 ≤
            (∑ g ∈ (eOrb i).1, (regAction g f0 x) ^ 2) / 2 := by
          intro x
          have hcs : (∑ g ∈ (eOrb i).1, regAction g f0 x) ^ 2 ≤
              ((eOrb i).1.card : ℝ) * ∑ g ∈ (eOrb i).1, (regAction g f0 x) ^ 2 := by
            have hnn : 0 ≤ ∑ g₁ ∈ (eOrb i).1, ∑ g₂ ∈ (eOrb i).1,
                (regAction g₁ f0 x - regAction g₂ f0 x) ^ 2 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hexp : ∑ g₁ ∈ (eOrb i).1, ∑ g₂ ∈ (eOrb i).1,
                (regAction g₁ f0 x - regAction g₂ f0 x) ^ 2 =
                2 * (((eOrb i).1.card : ℝ) * ∑ g ∈ (eOrb i).1, (regAction g f0 x) ^ 2 -
                  (∑ g ∈ (eOrb i).1, regAction g f0 x) ^ 2) := by
              calc
                _ = ∑ g₁ ∈ (eOrb i).1, ∑ g₂ ∈ (eOrb i).1,
                      ((regAction g₁ f0 x) ^ 2 - 2 * (regAction g₁ f0 x * regAction g₂ f0 x) +
                       (regAction g₂ f0 x) ^ 2) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                _ = _ := by
                      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
                      ring
            linarith
          have hc2 : ((eOrb i).1.card : ℝ) ≤ 2 := by
            have := Nat.cast_le (α := ℝ).mpr (horb_card i)
            simpa using this
          have hsum_nn : 0 ≤ ∑ g ∈ (eOrb i).1, (regAction g f0 x) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
        have hnorm_le : normSq (fun x => (∑ g ∈ (eOrb i).1, regAction g f0 x) / 2) ≤ normSq f0 := by
          rw [normSq_eq_sum_sq]
          calc
            ∑ x : G, ((∑ g ∈ (eOrb i).1, regAction g f0 x) / 2) ^ 2
                ≤ ∑ x : G, (∑ g ∈ (eOrb i).1, (regAction g f0 x) ^ 2) / 2 :=
                  Finset.sum_le_sum fun x _ => hpt x
            _ = (∑ g ∈ (eOrb i).1, normSq (regAction g f0)) / 2 := by
                  rw [← Finset.sum_div, Finset.sum_comm]
                  simp only [normSq_eq_sum_sq]
            _ = (((eOrb i).1.card : ℝ) / 2) * normSq f0 := by
                  simp [regAction_normSq, Finset.sum_const, nsmul_eq_mul]
                  ring
            _ ≤ 1 * normSq f0 := by
                  have hc2 : ((eOrb i).1.card : ℝ) ≤ 2 := by
                    have := Nat.cast_le (α := ℝ).mpr (horb_card i)
                    simpa using this
                  exact mul_le_mul_of_nonneg_right (by linarith) (normSq_nonneg f0)
            _ = normSq f0 := one_mul _
        exact hnorm_le.trans hf0_le
      linarith
    -- Define centered random matrices `X i true = (1 - p) • M i`, `X i false = (-p) • M i`!
    let X : Fin q → Bool → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i b =>
      if b then (1 - p) • M i else (-p) • M i
    have hX_herm : ∀ i b, (X i b).IsHermitian := fun i b => by
      cases b
      · exact isHermitian_smul (-p) (hM_herm i)
      · exact isHermitian_smul (1 - p) (hM_herm i)
    have hX_mean : ∀ i, p • X i true + (1 - p) • X i false = 0 := fun i => by
      ext r c; simp [X]; ring
    have hX_norm : ∀ i b (w : Fin (N + 1) → ℝ), (X i b *ᵥ w) ⬝ᵥ (X i b *ᵥ w) ≤ w ⬝ᵥ w := by
      intro i b w
      have hsc : ∀ c : ℝ, |c| ≤ 1 → ((c • M i) *ᵥ w) ⬝ᵥ ((c • M i) *ᵥ w) ≤ w ⬝ᵥ w := fun c hc => by
        rw [Matrix.smul_mulVec]
        have h1 : (c • (M i *ᵥ w)) ⬝ᵥ (c • (M i *ᵥ w)) = c ^ 2 * ((M i *ᵥ w) ⬝ᵥ (M i *ᵥ w)) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
        rw [h1]
        have hc2 : c ^ 2 ≤ 1 := by have := abs_le.mp hc; nlinarith
        have hnn : 0 ≤ (M i *ᵥ w) ⬝ᵥ (M i *ᵥ w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        nlinarith [hM_norm i w]
      cases b
      · exact hsc (-p) (by rw [abs_neg, abs_of_nonneg hp0]; exact hp1)
      · exact hsc (1 - p) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hX_var : ∀ i (w : Fin (N + 1) → ℝ),
        p * ((X i true *ᵥ w) ⬝ᵥ (X i true *ᵥ w)) +
          (1 - p) * ((X i false *ᵥ w) ⬝ᵥ (X i false *ᵥ w)) ≤ p * (w ⬝ᵥ w) := by
      intro i w
      have h1 : ∀ c : ℝ, ((c • M i) *ᵥ w) ⬝ᵥ ((c • M i) *ᵥ w) = c ^ 2 * ((M i *ᵥ w) ⬝ᵥ (M i *ᵥ w)) := fun c => by
        rw [Matrix.smul_mulVec]
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      simp only [X, ↓reduceIte, Bool.false_eq_true, h1]
      have hcomb : p * ((1 - p) ^ 2 * ((M i *ᵥ w) ⬝ᵥ (M i *ᵥ w))) +
          (1 - p) * ((-p) ^ 2 * ((M i *ᵥ w) ⬝ᵥ (M i *ᵥ w))) =
          p * (1 - p) * ((M i *ᵥ w) ⬝ᵥ (M i *ᵥ w)) := by ring
      rw [hcomb]
      have hnn : 0 ≤ (M i *ᵥ w) ⬝ᵥ (M i *ᵥ w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hwnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hp1p : p * (1 - p) ≤ p := by nlinarith
      nlinarith [hM_norm i w]
    have hVsum : ∑ _i : Fin q, p ≤ m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hqR : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq_le
      calc
        (q : ℝ) * p ≤ (N : ℝ) * p := mul_le_mul_of_nonneg_right hqR hp0
        _ = m := by dsimp only [p]; field_simp [ne_of_gt hNpos]
    -- Apply `matrix_rounding_estimate` with `θ = η / 2`!
    obtain ⟨σ, hσ⟩ := matrix_rounding_estimate hGT (d := N + 1) (by omega)
      (θ := η / 2) (V := m) (by linarith) (by linarith)
      X (fun _ => p) (fun _ => p) (fun _ => hp0) (fun _ => hp1)
      hX_herm hX_mean hX_norm hX_var hVsum
    have hB_le : (η / 2) * m + Real.log (2 * ((N + 1 : ℕ) : ℝ)) / (η / 2) ≤ η * m := by
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : Real.log (2 * ((N : ℝ) + 1)) / (η / 2) =
          (2 * Real.log (2 * ((N : ℝ) + 1)) / η ^ 2) * η := by
        field_simp [ne_of_gt hη0]
      rw [h1]
      have h2 : 2 * Real.log (2 * ((N : ℝ) + 1)) / η ^ 2 ≤ m / 2 := by
        have hdiv : 2 * Real.log (2 * ((N : ℝ) + 1)) / η ^ 2 =
            (8 * Real.log (2 * ((N : ℝ) + 1)) / η ^ 2) / 4 := by ring
        linarith
      nlinarith
    -- Build the chosen union of orbits `S : Finset G`!
    let S : Finset G := (Finset.univ.filter fun i : Fin q => σ i = true).biUnion fun i => (eOrb i).1
    have hS_inv : ∀ g : G, g ∈ S ↔ g⁻¹ ∈ S := by
      intro g
      simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hg⟩ => ⟨i, hi, (horb_inv i g).mp hg⟩,
        fun ⟨i, hi, hg⟩ => ⟨i, hi, (horb_inv i g).mpr hg⟩⟩
    have hS_card_eq : (S.card : ℝ) = ∑ i : Fin q, if σ i then ((eOrb i).1.card : ℝ) else 0 := by
      have hnat : S.card = ∑ i ∈ Finset.univ.filter (fun i : Fin q => σ i = true), (eOrb i).1.card :=
        Finset.card_biUnion fun i _ j _ hij => horb_disj i j hij
      rw [hnat, Finset.sum_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by cases σ i <;> simp
    have hsum_all_card : (∑ i : Fin q, ((eOrb i).1.card : ℝ)) = (N : ℝ) := by
      have hunion : (Finset.univ : Finset (Fin q)).biUnion (fun i => (eOrb i).1) = Finset.univ := by
        ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact horb_cover g
      have hnat : N = ∑ i : Fin q, (eOrb i).1.card := by
        change (Finset.univ : Finset G).card = _
        rw [← hunion, Finset.card_biUnion fun i _ j _ hij => horb_disj i j hij]
      exact_mod_cast hnat.symm
    -- Test the matrix sum `∑ X i (σ i)` on the scalar basis vector `e_{N}` to bound `||S| - m| ≤ 2 η m`!
    let eLast : Fin (N + 1) → ℝ := Pi.single (Fin.last N) 1
    have heLast_norm : eLast ⬝ᵥ eLast = 1 := by simp [eLast, dotProduct, Pi.single_apply]
    have hbot_eval : ((∑ i : Fin q, X i (σ i)) *ᵥ eLast) (Fin.last N) = ((S.card : ℝ) - m) / 2 := by
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      have hterm : ∀ i : Fin q, (X i (σ i) *ᵥ eLast) (Fin.last N) =
          ((if σ i then ((eOrb i).1.card : ℝ) else 0) - p * ((eOrb i).1.card : ℝ)) / 2 := by
        intro i
        have hMe : (M i *ᵥ eLast) (Fin.last N) = ((eOrb i).1.card : ℝ) / 2 := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
          have h0 : ∑ c : Fin N, M i (Fin.last N) c.castSucc * eLast c.castSucc = 0 :=
            Finset.sum_eq_zero fun c _ => by simp [M, c.isLt]
          rw [h0, zero_add]; simp [M, eLast]
        cases hσi : σ i
        · simp only [X, Bool.false_eq_true, ↓reduceIte, Matrix.smul_mulVec, Pi.smul_apply,
            smul_eq_mul, hMe]; ring
        · simp only [X, ↓reduceIte, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hMe]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← hS_card_eq, hsum_all_card]
      have hpm : p * (N : ℝ) = m := by dsimp only [p]; field_simp [ne_of_gt hNpos]
      rw [hpm]
    have hS_diff : |(S.card : ℝ) - m| ≤ 2 * η * m := by
      have hb := hσ eLast
      rw [heLast_norm, mul_one] at hb
      have hsingle : (((∑ i : Fin q, X i (σ i)) *ᵥ eLast) (Fin.last N)) ^ 2 ≤
          ((∑ i : Fin q, X i (σ i)) *ᵥ eLast) ⬝ᵥ ((∑ i : Fin q, X i (σ i)) *ᵥ eLast) := by
        rw [sq]
        exact Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ (Fin.last N))
      rw [hbot_eval] at hsingle
      have hB_nn : 0 ≤ (η / 2) * m + Real.log (2 * ((N + 1 : ℕ) : ℝ)) / (η / 2) := by
        have hlog_nn : 0 ≤ Real.log (2 * ((N + 1 : ℕ) : ℝ)) :=
          Real.log_nonneg (by
            have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
            linarith)
        positivity
      have hsq : (((S.card : ℝ) - m) / 2) ^ 2 ≤ (η * m) ^ 2 :=
        hsingle.trans (hb.trans (pow_le_pow_left₀ hB_nn hB_le 2))
      have habs : |((S.card : ℝ) - m) / 2| ≤ η * m := by
        rw [← abs_of_nonneg (mul_nonneg hη0.le hm_pos.le)]
        exact sq_le_sq.mp hsq
      rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at habs
      linarith
    have hS_lo : (1 - 2 * η) * m ≤ (S.card : ℝ) := by linarith [(abs_le.mp hS_diff).1]
    have hS_hi : (S.card : ℝ) ≤ (1 + 2 * η) * m := by linarith [(abs_le.mp hS_diff).2]
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by nlinarith
    have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
    refine ⟨S, hSne, hS_inv, hS_hi, hSne, hbias_nn, fun f hf => ?_⟩
    -- Test `∑ X i (σ i)` on `w := (f ∘ eG, 0)` to bound `‖(1/2) ∑_{g ∈ S} L_g f‖² ≤ (η m)² ‖f‖²`!
    let w : Fin (N + 1) → ℝ := fun r => if hr : r.1 < N then f (eG ⟨r.1, hr⟩) else 0
    have hw_norm : w ⬝ᵥ w = normSq f := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      have hlast : w (Fin.last N) = 0 := by simp [w]
      rw [hlast, mul_zero, add_zero]
      have hcast : ∀ r : Fin N, w r.castSucc = f (eG r) := fun r => by simp [w, r.isLt]
      simp_rw [hcast]
      exact Fintype.sum_equiv eG (fun r => f (eG r) * f (eG r)) (fun x => f x * f x) (fun _ => rfl)
    -- Compute top block `((∑ X i (σ i)) *ᵥ w) r = (1/2) ∑_{g ∈ S} regAction g f (eG r)`!
    have htop_eval : ∀ r : Fin N,
        ((∑ i : Fin q, X i (σ i)) *ᵥ w) r.castSucc =
          (∑ g ∈ S, regAction g f (eG r)) / 2 := by
      intro r
      have hMiw : ∀ i : Fin q, (M i *ᵥ w) r.castSucc =
          (∑ g ∈ (eOrb i).1, regAction g f (eG r)) / 2 := by
        intro i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hlast : M i r.castSucc (Fin.last N) * w (Fin.last N) = 0 := by simp [w]
        rw [hlast, add_zero]
        have hsum_eq : ∑ c : Fin N, M i r.castSucc c.castSucc * w c.castSucc =
            (∑ g ∈ (eOrb i).1, ∑ c : Fin N,
              ((if g⁻¹ * eG r = eG c then (1 : ℝ) else 0) - 1 / (N : ℝ)) * f (eG c)) / 2 := by
          simp only [M, Matrix.of_apply, Fin.val_castSucc, r.isLt, Fin.isLt, ↓reduceDIte, w,
            div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hsum_eq]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ c : Fin N, (if g⁻¹ * eG r = eG c then (1 : ℝ) else 0) * f (eG c) =
            f (g⁻¹ * eG r) := by
          rw [Finset.sum_eq_single (eG.symm (g⁻¹ * eG r))]
          · simp
          · intro c _ hne
            have hne' : g⁻¹ * eG r ≠ eG c := fun h => hne (by rw [h, eG.symm_apply_apply])
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ c : Fin N, (1 / (N : ℝ)) * f (eG c) = 0 := by
          rw [← Finset.mul_sum]
          have hfsum : ∑ c : Fin N, f (eG c) = 0 := by
            rw [Fintype.sum_equiv eG (fun c => f (eG c)) f (fun _ => rfl)]; exact hf
          rw [hfsum, mul_zero]
        rw [h1, h2, sub_zero]; rfl
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      have hterm : ∀ i : Fin q, (X i (σ i) *ᵥ w) r.castSucc =
          ((if σ i then ∑ g ∈ (eOrb i).1, regAction g f (eG r) else 0) -
            p * ∑ g ∈ (eOrb i).1, regAction g f (eG r)) / 2 := by
        intro i
        cases hσi : σ i
        · simp only [X, Bool.false_eq_true, ↓reduceIte, Matrix.smul_mulVec, Pi.smul_apply,
            smul_eq_mul, hMiw i]; ring
        · simp only [X, ↓reduceIte, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hMiw i]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_all_zero : ∑ i : Fin q, ∑ g ∈ (eOrb i).1, regAction g f (eG r) = 0 := by
        rw [← Finset.sum_biUnion fun i _ j _ hij => horb_disj i j hij]
        have hunion : (Finset.univ : Finset (Fin q)).biUnion (fun i => (eOrb i).1) = Finset.univ := by
          ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact horb_cover g
        rw [hunion]
        have h := Fintype.sum_equiv
          { toFun := fun s => s⁻¹ * eG r
            invFun := fun y => eG r * y⁻¹
            left_inv := fun s => by simp
            right_inv := fun y => by simp }
          (fun s : G => f (s⁻¹ * eG r)) f (fun _ => rfl)
        rw [show (∑ g : G, regAction g f (eG r)) = ∑ g : G, f (g⁻¹ * eG r) from rfl, h]
        exact hf
      have hsum_S : ∑ i : Fin q, (if σ i then ∑ g ∈ (eOrb i).1, regAction g f (eG r) else 0) =
          ∑ g ∈ S, regAction g f (eG r) := by
        rw [← Finset.sum_filter, show S = _ from rfl,
          Finset.sum_biUnion fun i _ j _ hij => horb_disj i j hij]
      rw [hsum_all_zero, mul_zero, sub_zero, hsum_S]
    have hbound := hσ w
    rw [hw_norm] at hbound
    have hB_nn : 0 ≤ (η / 2) * m + Real.log (2 * ((N + 1 : ℕ) : ℝ)) / (η / 2) := by
      have hlog_nn : 0 ≤ Real.log (2 * ((N + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
          linarith)
      positivity
    have hnorm_half : normSq (fun x => (∑ g ∈ S, regAction g f x) / 2) ≤ (η * m) ^ 2 * normSq f := by
      have hle_dot : normSq (fun x => (∑ g ∈ S, regAction g f x) / 2) ≤
          ((∑ i : Fin q, X i (σ i)) *ᵥ w) ⬝ᵥ ((∑ i : Fin q, X i (σ i)) *ᵥ w) := by
        rw [dotProduct, Fin.sum_univ_castSucc]
        have hlast_nn : 0 ≤ ((∑ i : Fin q, X i (σ i)) *ᵥ w) (Fin.last N) *
            ((∑ i : Fin q, X i (σ i)) *ᵥ w) (Fin.last N) := mul_self_nonneg _
        have htop_eq : ∑ r : Fin N,
            ((∑ i : Fin q, X i (σ i)) *ᵥ w) r.castSucc *
            ((∑ i : Fin q, X i (σ i)) *ᵥ w) r.castSucc =
            normSq (fun x => (∑ g ∈ S, regAction g f x) / 2) := by
          simp_rw [htop_eval]
          exact Fintype.sum_equiv eG _ _ (fun _ => rfl)
        linarith
      have hsq : ((η / 2) * m + Real.log (2 * ((N + 1 : ℕ) : ℝ)) / (η / 2)) ^ 2 ≤ (η * m) ^ 2 :=
        pow_le_pow_left₀ hB_nn hB_le 2
      exact hle_dot.trans (hbound.trans (mul_le_mul_of_nonneg_right hsq (normSq_nonneg f)))
    have hnorm_sum : normSq (fun x => ∑ g ∈ S, regAction g f x) ≤ (2 * η * m) ^ 2 * normSq f := by
      have hscale : normSq (fun x => (∑ g ∈ S, regAction g f x) / 2) =
          normSq (fun x => ∑ g ∈ S, regAction g f x) / 4 := by
        simp only [normSq_eq_sum_sq, div_pow, ← Finset.sum_div]; norm_num
      rw [hscale] at hnorm_half
      linarith
    have havg_scale : normSq (cayleyAvgFinset S f) =
        normSq (fun x => ∑ g ∈ S, regAction g f x) / (S.card : ℝ) ^ 2 := by
      simp only [normSq_eq_sum_sq, cayleyAvgFinset, div_pow, ← Finset.sum_div]
    rw [havg_scale, div_le_iff₀ (sq_pos_of_pos hS_pos)]
    have hcoeff : (2 * η * m) ^ 2 ≤ (2 * η / (1 - 2 * η)) ^ 2 * (S.card : ℝ) ^ 2 := by
      have h1 : 2 * η * m ≤ (2 * η / (1 - 2 * η)) * (S.card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * η)]
        calc
          2 * η * m * (1 - 2 * η) = (2 * η) * ((1 - 2 * η) * m) := by ring
          _ ≤ (2 * η) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_lo (by linarith)
      have hnn : 0 ≤ 2 * η * m := by positivity
      calc
        (2 * η * m) ^ 2 ≤ ((2 * η / (1 - 2 * η)) * (S.card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnn h1 2
        _ = (2 * η / (1 - 2 * η)) ^ 2 * (S.card : ℝ) ^ 2 := mul_pow _ _ 2
    calc
      normSq (fun x => ∑ g ∈ S, regAction g f x)
          ≤ (2 * η * m) ^ 2 * normSq f := hnorm_sum
      _ ≤ ((2 * η / (1 - 2 * η)) ^ 2 * (S.card : ℝ) ^ 2) * normSq f :=
          mul_le_mul_of_nonneg_right hcoeff (normSq_nonneg f)
      _ = (2 * η / (1 - 2 * η)) ^ 2 * normSq f * (S.card : ℝ) ^ 2 := by ring

end SmallGroupOrder

end PermExpanders
