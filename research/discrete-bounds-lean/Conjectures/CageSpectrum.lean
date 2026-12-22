import Conjectures.BermondBollobasAllGirthsPolys
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Spectral estimates for girth and diameter problems

The walk polynomials give paired eigenvalues for the four error matrices of
`results/bermond-bollobas-cages/all-girths/PROOF.md`. The trigonometric identity
and outside-band estimates concern the polynomials. The last section proves
the density identities, the product bound under an explicit lower bound on
the product, and the collision bound for a map with equal fibers. Applying
these results to graph sequences requires further arguments.
-/

namespace CageSpectrum

open Finset Polynomial Matrix SimpleGraph
open scoped Classical

noncomputable section

/-! ## Section 1: Moore Bounds and Walk Polynomials `P_j`, `W_j` -/

/-- The tree-shell partial sum `T_h = 1 + (d-1) + ... + (d-1)^(h-1)`. -/
def mooreT (d h : ℕ) : ℕ :=
  ∑ j ∈ range h, (d - 1) ^ j

/-- The odd-girth / ordinary-diameter Moore bound `M_h = 1 + d * T_h`. -/
def mooreM (d h : ℕ) : ℕ :=
  1 + d * mooreT d h

/-- Walk-sum polynomials `P_0 = 1`, `P_1 = X`, `P_{j+2} = X P_{j+1} - z P_j`. -/
def walkP (z : ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | j + 2 => X * walkP z (j + 1) - C z * walkP z j

/-- Nonbacktracking walk polynomials `W_0 = 1`, `W_1 = X`, `W_2 = X^2 - d`,
`W_{j+3} = X W_{j+2} - (d-1) W_{j+1}`. -/
def walkW := BermondBollobasAllGirthsPolys.walkPoly

theorem walkP_sub_eq_walkW (d : ℕ) :
    ∀ j : ℕ, walkP ((d : ℤ) - 1) (j + 2) - walkP ((d : ℤ) - 1) j = walkW d (j + 2)
  | 0 => by
    simp only [walkP, walkW, BermondBollobasAllGirthsPolys.walkPoly, mul_one, map_sub, map_one]
    ring
  | 1 => by
    simp only [walkP, walkW, BermondBollobasAllGirthsPolys.walkPoly, mul_one, map_sub, map_one]
    ring
  | j + 2 => by
    have ih1 := walkP_sub_eq_walkW d (j + 1)
    have ih0 := walkP_sub_eq_walkW d j
    simp only [walkP, walkW, BermondBollobasAllGirthsPolys.walkPoly] at ih1 ih0 ⊢
    linear_combination X * ih1 - C ((d : ℤ) - 1) * ih0

theorem mooreT_succ (d h : ℕ) : mooreT d (h + 1) = mooreT d h + (d - 1) ^ h := by
  simp [mooreT, sum_range_succ]

theorem mooreT_succ_mul (d h : ℕ) :
    mooreT d (h + 1) = 1 + (d - 1) * mooreT d h := by
  induction h with
  | zero => simp [mooreT]
  | succ k ih =>
    rw [mooreT_succ]
    nth_rw 1 [ih]
    rw [mooreT_succ]
    ring

theorem walkP_eval_deg (d : ℕ) (hd : 1 ≤ d) :
    ∀ j : ℕ, (walkP ((d : ℤ) - 1) j).eval (d : ℤ) = (mooreT d (j + 1) : ℤ)
  | 0 => by simp [walkP, mooreT]
  | 1 => by
    simp only [walkP, eval_X, mooreT, sum_range_succ, range_one, sum_singleton, pow_zero, pow_one,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hd]
    ring
  | j + 2 => by
    have ih1 := walkP_eval_deg d hd (j + 1)
    have ih0 := walkP_eval_deg d hd j
    simp only [walkP, eval_sub, eval_mul, eval_X, eval_C, ih1, ih0]
    rw [mooreT_succ d (j + 2), mooreT_succ d (j + 1)]
    have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd
    push_cast
    rw [hsub]
    ring

theorem walkP_eval_odd_moore (d : ℕ) (hd : 1 ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    (walkP ((d : ℤ) - 1) h + walkP ((d : ℤ) - 1) (h - 1)).eval (d : ℤ) =
      (mooreM d h : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp only [eval_add, Nat.add_sub_cancel, walkP_eval_deg d hd, mooreM]
  rw [mooreT_succ_mul d (k + 1)]
  have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd
  push_cast
  rw [hsub]
  ring

theorem walkP_aeval_neg (z : ℤ) :
    ∀ (j : ℕ) (x : ℝ), (walkP z j).aeval (-x) = (-1 : ℝ) ^ j * (walkP z j).aeval x
  | 0, x => by simp [walkP]
  | 1, x => by simp [walkP]
  | j + 2, x => by
    have ih1 := walkP_aeval_neg z (j + 1) x
    have ih0 := walkP_aeval_neg z j x
    have step (y : ℝ) : aeval y (walkP z (j + 2)) =
        y * aeval y (walkP z (j + 1)) - (z : ℝ) * aeval y (walkP z j) := by
      rw [walkP, map_sub, map_mul, map_mul, aeval_X, aeval_C, eq_intCast]
    rw [step, step, ih1, ih0]
    ring

theorem walkP_coeff_top (z : ℤ) :
    ∀ j : ℕ, (walkP z j).coeff j = 1 ∧ ∀ k, j < k → (walkP z j).coeff k = 0
  | 0 => by
    refine ⟨by simp [walkP], fun k hk => ?_⟩
    simp [walkP, Polynomial.coeff_one, Nat.ne_of_gt hk]
  | 1 => by
    refine ⟨by simp [walkP], fun k hk => ?_⟩
    simp [walkP, Polynomial.coeff_X, Nat.ne_of_lt hk]
  | j + 2 => by
    obtain ⟨h1_top, h1_hi⟩ := walkP_coeff_top z (j + 1)
    obtain ⟨_, h0_hi⟩ := walkP_coeff_top z j
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [walkP, coeff_sub, coeff_X_mul, coeff_C_mul]
      rw [h1_top, h0_hi (j + 2) (by omega), mul_zero, sub_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      simp only [walkP, coeff_sub, coeff_X_mul, coeff_C_mul]
      rw [h1_hi m (by omega), h0_hi (m + 1) (by omega), mul_zero, sub_zero]

/-! ## Section 2: All Four Error Matrices, Symmetry, Commutation, and Eigenvalue Pairing -/

section ErrorMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All-ones matrix `J`. -/
def allOnes : Matrix V V ℝ :=
  Matrix.of fun _ _ => 1

/-- Parity-bipartition indicator matrix `J_*` for a 2-coloring `c` and parity parameter `m`. -/
def bipJ {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (m : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v => if Even m ↔ c u = c v then 1 else 0

/-- Odd-girth error matrix `E = J - P_h(A) - P_{h-1}(A)`. -/
def errOddGirth (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) : Matrix V V ℝ :=
  allOnes - aeval (G.adjMatrix ℝ) (walkP ((d : ℤ) - 1) h + walkP ((d : ℤ) - 1) (h - 1))

/-- Even-girth error matrix `E = d J - (d I + A) P_{h-1}(A)`. -/
def errEvenGirth (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) : Matrix V V ℝ :=
  (d : ℝ) • allOnes -
    ((d : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ) *
      aeval (G.adjMatrix ℝ) (walkP ((d : ℤ) - 1) (h - 1))

/-- Ordinary-diameter error matrix `E = P_h(A) + P_{h-1}(A) - J`. -/
def errDiam (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) : Matrix V V ℝ :=
  aeval (G.adjMatrix ℝ) (walkP ((d : ℤ) - 1) h + walkP ((d : ℤ) - 1) (h - 1)) - allOnes

/-- Bipartite-diameter error matrix `E = P_{h-1}(A) - J_*`. -/
def errBipDiam (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ)
    (c : G.Coloring (Fin 2)) : Matrix V V ℝ :=
  aeval (G.adjMatrix ℝ) (walkP ((d : ℤ) - 1) (h - 1)) - bipJ c (h - 1)

omit [Fintype V] in
private theorem castIntMatrix (a : ℤ) : (a : Matrix V V ℝ) = (a : ℝ) • (1 : Matrix V V ℝ) := by
  rw [Int.cast_smul_eq_zsmul, zsmul_one]

theorem aeval_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm) (p : Polynomial ℤ) :
    (aeval A p).IsSymm := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial, eq_intCast]
    rw [castIntMatrix a]
    rw [Matrix.smul_mul, one_mul]
    exact (hA.pow n).smul _

theorem aeval_comm_self (A : Matrix V V ℝ) (p : Polynomial ℤ) :
    A * aeval A p = aeval A p * A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, add_mul, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, eq_intCast]
    rw [castIntMatrix a]
    rw [Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]

theorem aeval_mulVec_of_eigen {A : Matrix V V ℝ} {v : V → ℝ} {x : ℝ}
    (hv : A *ᵥ v = x • v) (p : Polynomial ℤ) :
    aeval A p *ᵥ v = (aeval x p) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_mulVec, add_smul, hp, hq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, A ^ k *ᵥ v = x ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]
    rw [aeval_monomial, aeval_monomial, eq_intCast, eq_intCast]
    rw [castIntMatrix a]
    rw [Matrix.smul_mul, one_mul, smul_mulVec, hpow n, smul_smul]

omit [Fintype V] [DecidableEq V] in
theorem allOnes_isSymm : (allOnes (V := V)).IsSymm := by
  ext u v
  simp [allOnes]

omit [Fintype V] [DecidableEq V] in
theorem bipJ_isSymm {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (m : ℕ) :
    (bipJ c m).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, bipJ, Matrix.of_apply, eq_comm]

omit [DecidableEq V] in
theorem adjMatrix_mul_allOnes {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ * allOnes = (d : ℝ) • allOnes := by
  ext u v
  rw [G.adjMatrix_mul_apply]
  simp [allOnes, reg u]

omit [DecidableEq V] in
theorem allOnes_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    allOnes * G.adjMatrix ℝ = (d : ℝ) • allOnes := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_allOnes reg)
  rw [Matrix.transpose_mul, G.isSymm_adjMatrix.eq, allOnes_isSymm.eq,
    Matrix.transpose_smul, allOnes_isSymm.eq] at h
  exact h

omit [DecidableEq V] in
theorem adjMatrix_comm_allOnes {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ * allOnes = allOnes * G.adjMatrix ℝ := by
  rw [adjMatrix_mul_allOnes reg, allOnes_mul_adjMatrix reg]

private lemma fin2_ne_iff {a b c : Fin 2} (h : a ≠ b) : b = c ↔ a ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

omit [DecidableEq V] in
theorem adjMatrix_mul_bipJ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2)) (m : ℕ) :
    G.adjMatrix ℝ * bipJ c m =
      Matrix.of fun u v => if Even m ↔ c u ≠ c v then (d : ℝ) else 0 := by
  ext u v
  rw [G.adjMatrix_mul_apply, Matrix.of_apply]
  have hconst : ∀ w ∈ G.neighborFinset u,
      bipJ c m w v = if Even m ↔ c u ≠ c v then (1 : ℝ) else 0 := by
    intro w hw
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hne : c u ≠ c w := c.valid hadj
    simp only [bipJ, Matrix.of_apply, fin2_ne_iff hne]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree,
    reg u, nsmul_eq_mul]
  split_ifs <;> ring

omit [DecidableEq V] in
theorem adjMatrix_comm_bipJ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2)) (m : ℕ) :
    G.adjMatrix ℝ * bipJ c m = bipJ c m * G.adjMatrix ℝ := by
  have h := congrArg Matrix.transpose (adjMatrix_mul_bipJ reg c m)
  rw [Matrix.transpose_mul, G.isSymm_adjMatrix.eq, (bipJ_isSymm c m).eq] at h
  rw [adjMatrix_mul_bipJ reg c m, h]
  ext u v
  simp only [Matrix.transpose_apply, Matrix.of_apply, ne_comm]

theorem errMatrices_comm_and_symm {G : SimpleGraph V} [DecidableRel G.Adj] {d h : ℕ}
    (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2)) :
    let A := G.adjMatrix ℝ
    ((errOddGirth G d h).IsSymm ∧ A * errOddGirth G d h = errOddGirth G d h * A) ∧
    ((errEvenGirth G d h).IsSymm ∧ A * errEvenGirth G d h = errEvenGirth G d h * A) ∧
    ((errDiam G d h).IsSymm ∧ A * errDiam G d h = errDiam G d h * A) ∧
    ((errBipDiam G d h c).IsSymm ∧ A * errBipDiam G d h c = errBipDiam G d h c * A) := by
  intro A
  have hAsym : A.IsSymm := G.isSymm_adjMatrix
  have hJ := adjMatrix_comm_allOnes reg
  have hB := adjMatrix_comm_bipJ reg c (h - 1)
  have hP1 := aeval_comm_self A (walkP ((d : ℤ) - 1) h + walkP ((d : ℤ) - 1) (h - 1))
  have hP2 := aeval_comm_self A (walkP ((d : ℤ) - 1) (h - 1))
  dsimp only [A] at hP1 hP2 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact allOnes_isSymm.sub (aeval_isSymm hAsym _)
  · simp only [errOddGirth, mul_sub, sub_mul, hJ, hP1]
  · refine (allOnes_isSymm.smul _).sub ?_
    have hD : (((d : ℝ) • (1 : Matrix V V ℝ) + A) *
        aeval A (walkP ((d : ℤ) - 1) (h - 1))).transpose =
        ((d : ℝ) • (1 : Matrix V V ℝ) + A) * aeval A (walkP ((d : ℤ) - 1) (h - 1)) := by
      change A * aeval A _ = aeval A _ * A at hP2
      rw [Matrix.transpose_mul, (aeval_isSymm hAsym _).eq, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one, hAsym.eq, mul_add, add_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hP2]
    exact hD
  · simp only [errEvenGirth, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hJ]
    congr 1
    have hc : Commute A ((d : ℝ) • (1 : Matrix V V ℝ) + A) := by
      show A * _ = _ * A
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    exact hc.mul_right hP2
  · exact (aeval_isSymm hAsym _).sub allOnes_isSymm
  · simp only [errDiam, mul_sub, sub_mul, hJ, hP1]
  · exact (aeval_isSymm hAsym _).sub (bipJ_isSymm c (h - 1))
  · simp only [errBipDiam, mul_sub, sub_mul, hB, hP2]

omit [DecidableEq V] in
theorem allOnes_mulVec_zero {v : V → ℝ} (hv : ∑ u, v u = 0) :
    allOnes *ᵥ v = 0 := by
  ext u
  simp [allOnes, Matrix.mulVec, dotProduct, hv]

omit [DecidableEq V] in
theorem bipJ_mulVec_zero {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (m : ℕ)
    {v : V → ℝ}
    (h0 : ∑ u ∈ univ.filter (fun w => c w = 0), v u = 0)
    (h1 : ∑ u ∈ univ.filter (fun w => c w = 1), v u = 0) :
    bipJ c m *ᵥ v = 0 := by
  ext u
  simp only [bipJ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, ite_mul,
    one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have opposite : ∀ a : Fin 2, ∃ b : Fin 2, ∀ t : Fin 2, (Even m ↔ a = t) ↔ t = b := by
    intro a
    by_cases hm : Even m
    · exact ⟨a, fun t => by simp [hm, eq_comm]⟩
    · fin_cases a
      · exact ⟨1, fun t => by fin_cases t <;> simp [hm]⟩
      · exact ⟨0, fun t => by fin_cases t <;> simp [hm]⟩
  obtain ⟨b, hb⟩ := opposite (c u)
  simp_rw [hb]
  fin_cases b
  · exact h0
  · exact h1

/-- Exact paired error eigenvalues `y = q_h(x) = a(x) (P_s(x) + b P_{s-1}(x))` for all
four problems on nontrivial adjacency eigenvectors (`all-girths/PROOF.md` §1). -/
theorem errMatrices_eigen_pairing {G : SimpleGraph V} [DecidableRel G.Adj] {d h : ℕ}
    {v : V → ℝ} {x : ℝ}
    (hv : G.adjMatrix ℝ *ᵥ v = x • v) (horth : ∑ u, v u = 0) :
    errOddGirth G d h *ᵥ v =
      (-((walkP ((d : ℤ) - 1) h).aeval x + (walkP ((d : ℤ) - 1) (h - 1)).aeval x)) • v ∧
    errEvenGirth G d h *ᵥ v =
      (-((d : ℝ) + x) * (walkP ((d : ℤ) - 1) (h - 1)).aeval x) • v ∧
    errDiam G d h *ᵥ v =
      ((walkP ((d : ℤ) - 1) h).aeval x + (walkP ((d : ℤ) - 1) (h - 1)).aeval x) • v := by
  have hJ : allOnes *ᵥ v = 0 := allOnes_mulVec_zero horth
  have hPsum := aeval_mulVec_of_eigen hv (walkP ((d : ℤ) - 1) h + walkP ((d : ℤ) - 1) (h - 1))
  have hP := aeval_mulVec_of_eigen hv (walkP ((d : ℤ) - 1) (h - 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [errOddGirth, sub_mulVec, hJ, hPsum, zero_sub, map_add, neg_smul]
  · rw [errEvenGirth, sub_mulVec, smul_mulVec, hJ, smul_zero, zero_sub,
      ← mulVec_mulVec, hP, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec, hv,
      ← add_smul, smul_smul, neg_mul, neg_smul, mul_comm]
  · rw [errDiam, sub_mulVec, hJ, hPsum, sub_zero, map_add]

theorem errBipDiam_eigen_pairing {G : SimpleGraph V} [DecidableRel G.Adj] {d h : ℕ}
    (c : G.Coloring (Fin 2)) {v : V → ℝ} {x : ℝ}
    (hv : G.adjMatrix ℝ *ᵥ v = x • v)
    (h0 : ∑ u ∈ univ.filter (fun w => c w = 0), v u = 0)
    (h1 : ∑ u ∈ univ.filter (fun w => c w = 1), v u = 0) :
    errBipDiam G d h c *ᵥ v = ((walkP ((d : ℤ) - 1) (h - 1)).aeval x) • v := by
  rw [errBipDiam, sub_mulVec, aeval_mulVec_of_eigen hv, bipJ_mulVec_zero c (h - 1) h0 h1, sub_zero]

end ErrorMatrices

/-! ## Section 3: Trigonometric Formula and Outside-Interval Exclusion -/

theorem walkP_trig (z : ℕ) :
    ∀ (j : ℕ) (θ : ℝ),
      (walkP (z : ℤ) j).aeval (2 * Real.sqrt z * Real.cos θ) * Real.sin θ =
        (Real.sqrt z) ^ j * Real.sin ((j + 1 : ℕ) * θ)
  | 0, θ => by simp [walkP]
  | 1, θ => by
    simp only [walkP, aeval_X, pow_one]
    have h2 : Real.sin ((2 : ℕ) * θ) = 2 * Real.sin θ * Real.cos θ := by
      push_cast
      rw [two_mul, Real.sin_add]
      ring
    rw [h2]
    ring
  | j + 2, θ => by
    have ih1 := walkP_trig z (j + 1) θ
    have ih0 := walkP_trig z j θ
    rw [walkP, map_sub, map_mul, map_mul, aeval_X, aeval_C, eq_intCast, Int.cast_natCast]
    have hsq : (z : ℝ) = Real.sqrt z ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg z)).symm
    have htrig : 2 * Real.cos θ * Real.sin ((j + 2 : ℕ) * θ) - Real.sin ((j + 1 : ℕ) * θ) =
        Real.sin ((j + 3 : ℕ) * θ) := by
      have ha : ((j + 3 : ℕ) : ℝ) * θ = ((j + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have hb : ((j + 1 : ℕ) : ℝ) * θ = ((j + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    calc
      (2 * Real.sqrt z * Real.cos θ * (walkP (z : ℤ) (j + 1)).aeval (2 * Real.sqrt z * Real.cos θ) -
          (z : ℝ) * (walkP (z : ℤ) j).aeval (2 * Real.sqrt z * Real.cos θ)) * Real.sin θ
          = 2 * Real.sqrt z * Real.cos θ *
              ((walkP (z : ℤ) (j + 1)).aeval (2 * Real.sqrt z * Real.cos θ) * Real.sin θ) -
            (z : ℝ) * ((walkP (z : ℤ) j).aeval (2 * Real.sqrt z * Real.cos θ) * Real.sin θ) := by
              ring
      _ = 2 * Real.sqrt z * Real.cos θ * ((Real.sqrt z) ^ (j + 1) * Real.sin ((j + 2 : ℕ) * θ)) -
            (Real.sqrt z) ^ 2 * ((Real.sqrt z) ^ j * Real.sin ((j + 1 : ℕ) * θ)) := by
              rw [ih1, ih0, ← hsq]
      _ = (Real.sqrt z) ^ (j + 2) *
            (2 * Real.cos θ * Real.sin ((j + 2 : ℕ) * θ) - Real.sin ((j + 1 : ℕ) * θ)) := by
              ring
      _ = (Real.sqrt z) ^ (j + 2) * Real.sin ((j + 3 : ℕ) * θ) := by
              rw [htrig]

private theorem walkP_outside_aux (z : ℕ) {x : ℝ} (hx : 2 * Real.sqrt z ≤ x) :
    ∀ j : ℕ,
      Real.sqrt z * (walkP (z : ℤ) j).aeval x + (Real.sqrt z) ^ (j + 1) ≤
        (walkP (z : ℤ) (j + 1)).aeval x ∧
      ((j : ℝ) + 1) * (Real.sqrt z) ^ j ≤ (walkP (z : ℤ) j).aeval x
  | 0 => by
    simp only [walkP, map_one, aeval_X, mul_one, pow_one, pow_zero, Nat.cast_zero, zero_add]
    exact ⟨by linarith, le_rfl⟩
  | j + 1 => by
    obtain ⟨hstep, hlow⟩ := walkP_outside_aux z hx j
    have hsq : (z : ℝ) = Real.sqrt z ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg z)).symm
    have hrz : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
    have hlow1 : ((j : ℝ) + 2) * (Real.sqrt z) ^ (j + 1) ≤
        (walkP (z : ℤ) (j + 1)).aeval x := by
      have hmul : Real.sqrt z * (((j : ℝ) + 1) * (Real.sqrt z) ^ j) ≤
          Real.sqrt z * (walkP (z : ℤ) j).aeval x :=
        mul_le_mul_of_nonneg_left hlow hrz
      calc
        ((j : ℝ) + 2) * (Real.sqrt z) ^ (j + 1)
            = Real.sqrt z * (((j : ℝ) + 1) * (Real.sqrt z) ^ j) + (Real.sqrt z) ^ (j + 1) := by
                ring
        _ ≤ Real.sqrt z * (walkP (z : ℤ) j).aeval x + (Real.sqrt z) ^ (j + 1) := by linarith
        _ ≤ (walkP (z : ℤ) (j + 1)).aeval x := hstep
    have hnonneg1 : 0 ≤ (walkP (z : ℤ) (j + 1)).aeval x :=
      le_trans (by positivity) hlow1
    refine ⟨?_, ?_⟩
    · rw [walkP, map_sub, map_mul, map_mul, aeval_X, aeval_C, eq_intCast, Int.cast_natCast]
      have hxmul : 2 * Real.sqrt z * (walkP (z : ℤ) (j + 1)).aeval x ≤
          x * (walkP (z : ℤ) (j + 1)).aeval x :=
        mul_le_mul_of_nonneg_right hx hnonneg1
      have hdiff : Real.sqrt z * (Real.sqrt z) ^ (j + 1) ≤
          Real.sqrt z * ((walkP (z : ℤ) (j + 1)).aeval x -
            Real.sqrt z * (walkP (z : ℤ) j).aeval x) :=
        mul_le_mul_of_nonneg_left (by linarith) hrz
      calc
        Real.sqrt z * (walkP (z : ℤ) (j + 1)).aeval x + (Real.sqrt z) ^ (j + 2)
            = Real.sqrt z * (walkP (z : ℤ) (j + 1)).aeval x +
                Real.sqrt z * (Real.sqrt z) ^ (j + 1) := by ring
        _ ≤ Real.sqrt z * (walkP (z : ℤ) (j + 1)).aeval x +
              Real.sqrt z * ((walkP (z : ℤ) (j + 1)).aeval x -
                Real.sqrt z * (walkP (z : ℤ) j).aeval x) := by linarith
        _ = 2 * Real.sqrt z * (walkP (z : ℤ) (j + 1)).aeval x -
              (Real.sqrt z) ^ 2 * (walkP (z : ℤ) j).aeval x := by ring
        _ = 2 * Real.sqrt z * (walkP (z : ℤ) (j + 1)).aeval x -
              (z : ℝ) * (walkP (z : ℤ) j).aeval x := by rw [← hsq]
        _ ≤ x * (walkP (z : ℤ) (j + 1)).aeval x - (z : ℝ) * (walkP (z : ℤ) j).aeval x := by
              linarith
    · push_cast
      linarith

/-- Hyperbolic lower bound and monotonicity outside `[-2√z, 2√z]` (`all-girths/PROOF.md` §2). -/
theorem walkP_abs_outside (z : ℕ) (j : ℕ) {x : ℝ} (hx : 2 * Real.sqrt z ≤ |x|) :
    ((j : ℝ) + 1) * (Real.sqrt z) ^ j ≤ |(walkP (z : ℤ) j).aeval x| ∧
    Real.sqrt z * |(walkP (z : ℤ) j).aeval x| ≤ |(walkP (z : ℤ) (j + 1)).aeval x| := by
  have hnonneg : ∀ {y : ℝ}, 2 * Real.sqrt z ≤ y →
      ((j : ℝ) + 1) * (Real.sqrt z) ^ j ≤ |(walkP (z : ℤ) j).aeval y| ∧
      Real.sqrt z * |(walkP (z : ℤ) j).aeval y| ≤ |(walkP (z : ℤ) (j + 1)).aeval y| := by
    intro y hy
    obtain ⟨hstep, hlow⟩ := walkP_outside_aux z hy j
    have hp0 : 0 ≤ (walkP (z : ℤ) j).aeval y := le_trans (by positivity) hlow
    have hp1 : 0 ≤ (walkP (z : ℤ) (j + 1)).aeval y :=
      le_trans (by positivity) hstep
    rw [abs_of_nonneg hp0, abs_of_nonneg hp1]
    exact ⟨hlow, by linarith [show 0 ≤ (Real.sqrt z) ^ (j + 1) by positivity]⟩
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    exact hnonneg hx
  · rw [abs_of_neg h0] at hx
    obtain ⟨ha, hb⟩ := hnonneg hx
    have e0 : |(walkP (z : ℤ) j).aeval (-x)| = |(walkP (z : ℤ) j).aeval x| := by
      rw [walkP_aeval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have e1 : |(walkP (z : ℤ) (j + 1)).aeval (-x)| = |(walkP (z : ℤ) (j + 1)).aeval x| := by
      rw [walkP_aeval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [e0] at ha
    rw [e0, e1] at hb
    exact ⟨ha, hb⟩

/-- Polynomial lower bound at arguments `|x| ≥ 2√z` for `F_s = P_s + b P_{s-1}` with `b ∈ {0, 1}`
(`all-girths/PROOF.md` §2: odd-girth, diameter and bipartite-diameter cases). -/
theorem outside_Fs_lower_bound {z : ℕ} (hz : 2 ≤ z) (s : ℕ) (hs : 1 ≤ s)
    {b : ℝ} (hb : |b| ≤ 1) {x : ℝ} (hx : 2 * Real.sqrt z ≤ |x|) :
    ((s : ℝ) + 1) * (1 - 1 / Real.sqrt z) * (Real.sqrt z) ^ s ≤
      |(walkP (z : ℤ) s).aeval x + b * (walkP (z : ℤ) (s - 1)).aeval x| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel]
  obtain ⟨hlow, _⟩ := walkP_abs_outside z (k + 1) hx
  obtain ⟨_, hstep⟩ := walkP_abs_outside z k hx
  have hrz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by positivity)
  have hratio : |(walkP (z : ℤ) k).aeval x| ≤ |(walkP (z : ℤ) (k + 1)).aeval x| / Real.sqrt z := by
    rw [le_div_iff₀ hrz_pos]
    linarith
  have hcoef : 0 ≤ 1 - 1 / Real.sqrt z := by
    have h1 : (1 : ℝ) ≤ Real.sqrt z := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_cast
      omega
    have hdiv : 1 / Real.sqrt z ≤ 1 := div_le_one_of_le₀ h1 hrz_pos.le
    linarith
  have htri : |(walkP (z : ℤ) (k + 1)).aeval x| - |b| * |(walkP (z : ℤ) k).aeval x| ≤
      |(walkP (z : ℤ) (k + 1)).aeval x + b * (walkP (z : ℤ) k).aeval x| := by
    have h := abs_sub_abs_le_abs_add ((walkP (z : ℤ) (k + 1)).aeval x)
      (b * (walkP (z : ℤ) k).aeval x)
    rw [abs_mul] at h
    exact h
  have hb_mul : |b| * |(walkP (z : ℤ) k).aeval x| ≤ |(walkP (z : ℤ) k).aeval x| :=
    mul_le_of_le_one_left (abs_nonneg _) hb
  calc
    (((k + 1 : ℕ) : ℝ) + 1) * (1 - 1 / Real.sqrt z) * (Real.sqrt z) ^ (k + 1)
        = (1 - 1 / Real.sqrt z) * ((((k + 1 : ℕ) : ℝ) + 1) * (Real.sqrt z) ^ (k + 1)) := by ring
    _ ≤ (1 - 1 / Real.sqrt z) * |(walkP (z : ℤ) (k + 1)).aeval x| :=
          mul_le_mul_of_nonneg_left hlow hcoef
    _ = |(walkP (z : ℤ) (k + 1)).aeval x| - |(walkP (z : ℤ) (k + 1)).aeval x| / Real.sqrt z := by
          ring
    _ ≤ |(walkP (z : ℤ) (k + 1)).aeval x| - |(walkP (z : ℤ) k).aeval x| := by linarith
    _ ≤ |(walkP (z : ℤ) (k + 1)).aeval x| - |b| * |(walkP (z : ℤ) k).aeval x| := by linarith
    _ ≤ |(walkP (z : ℤ) (k + 1)).aeval x + b * (walkP (z : ℤ) k).aeval x| := htri

/-! ## Section 4: Kesten–McKay Density, Algebraic Product Bound, and Conjugacy Bound -/

/-- Kesten–McKay angular spectral density `g(θ)` (`all-girths/PROOF.md` §3). -/
def kmDensityAngle (d : ℕ) (θ : ℝ) : ℝ :=
  (2 * (d : ℝ) * ((d : ℝ) - 1) * (Real.sin θ) ^ 2) /
    (((d : ℝ) - 2) ^ 2 + 4 * ((d : ℝ) - 1) * (Real.sin θ) ^ 2)

/-- Kesten–McKay algebraic density `G(x) = d(4z - x^2) / (2(d^2 - x^2))` (`all-girths/PROOF.md` §4). -/
def kmDensityAlg (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ) * (4 * ((d : ℝ) - 1) - x ^ 2)) / (2 * ((d : ℝ) ^ 2 - x ^ 2))

theorem kmDensityAlg_eq_angle {d : ℕ} (hd : 3 ≤ d) (θ : ℝ) :
    kmDensityAlg d (2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.cos θ) = kmDensityAngle d θ := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hsq : Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = (d : ℝ) - 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), hsub]
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hx2 : (2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.cos θ) ^ 2 =
      4 * ((d : ℝ) - 1) * (1 - Real.sin θ ^ 2) := by
    calc
      (2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.cos θ) ^ 2
          = 4 * (Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2) * Real.cos θ ^ 2 := by ring
      _ = 4 * ((d : ℝ) - 1) * (1 - Real.sin θ ^ 2) := by rw [hsq, hcos]
  have hden : 0 < ((d : ℝ) - 2) ^ 2 + 4 * ((d : ℝ) - 1) * Real.sin θ ^ 2 := by
    nlinarith [sq_nonneg (Real.sin θ)]
  unfold kmDensityAlg kmDensityAngle
  rw [hx2]
  have hden2 : 0 < 2 * ((d : ℝ) ^ 2 - 4 * ((d : ℝ) - 1) * (1 - Real.sin θ ^ 2)) := by
    have : 2 * ((d : ℝ) ^ 2 - 4 * ((d : ℝ) - 1) * (1 - Real.sin θ ^ 2)) =
        2 * (((d : ℝ) - 2) ^ 2 + 4 * ((d : ℝ) - 1) * Real.sin θ ^ 2) := by ring
    linarith
  rw [div_eq_div_iff hden2.ne' hden.ne']
  ring

theorem kmDensityAngle_nonneg {d : ℕ} (hd : 3 ≤ d) (θ : ℝ) :
    0 ≤ kmDensityAngle d θ := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold kmDensityAngle
  have h : 0 < (d : ℝ) - 1 := by linarith
  exact div_nonneg (by positivity) (by positivity)

theorem kmDensityAngle_zero (d : ℕ) : kmDensityAngle d 0 = 0 := by
  simp [kmDensityAngle]

theorem kmDensityAngle_half_pi_gt_one {d : ℕ} (hd : 3 ≤ d) :
    1 < kmDensityAngle d (Real.pi / 2) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold kmDensityAngle
  rw [Real.sin_pi_div_two]
  have hden : 0 < ((d : ℝ) - 2) ^ 2 + 4 * ((d : ℝ) - 1) * 1 ^ 2 := by nlinarith
  rw [one_lt_div hden]
  nlinarith

/-- Strict monotonicity of `G(x)` in `x^2` on `[0, 4(d-1)]` (`all-girths/PROOF.md` §4 Conjugacy). -/
theorem kmDensityAlg_strict_dec_sq {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hx : x ^ 2 ≤ 4 * ((d : ℝ) - 1)) (hy : y ^ 2 ≤ 4 * ((d : ℝ) - 1))
    (hlt : x ^ 2 < y ^ 2) :
    kmDensityAlg d y < kmDensityAlg d x := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdx : 0 < 2 * ((d : ℝ) ^ 2 - x ^ 2) := by nlinarith
  have hdy : 0 < 2 * ((d : ℝ) ^ 2 - y ^ 2) := by nlinarith
  unfold kmDensityAlg
  rw [div_lt_div_iff₀ hdy hdx]
  have hp : 0 < (d : ℝ) - 2 := by linarith
  have hgap : 0 < 2 * (d : ℝ) * ((d : ℝ) - 2) ^ 2 * (y ^ 2 - x ^ 2) :=
    mul_pos (by positivity) (sub_pos.mpr hlt)
  linarith only [hgap]

theorem kmDensityAlg_eq_iff_sq_eq {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hx : x ^ 2 ≤ 4 * ((d : ℝ) - 1)) (hy : y ^ 2 ≤ 4 * ((d : ℝ) - 1)) :
    kmDensityAlg d x = kmDensityAlg d y ↔ x ^ 2 = y ^ 2 := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (kmDensityAlg_strict_dec_sq hd hx hy hlt) heq.symm
    · exact ne_of_lt (kmDensityAlg_strict_dec_sq hd hy hx hgt) heq
  · intro hsq
    unfold kmDensityAlg
    rw [hsq]

/-- Algebraic-integer small-value proportion bound (`all-girths/PROOF.md` §4):
if `|a_i| ≤ C` (`C ≥ 1`) and `∏_{a_i ≠ 0} |a_i| ≥ 1`, then for `0 < δ < 1`,
the number of indices with `0 < |a_i| < δ` satisfies `k log(1/δ) ≤ N log C`. -/
theorem small_nonzero_count_le {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbound : ∀ i, |a i| ≤ C)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => a i ≠ 0), |a i|) :
    ((univ.filter (fun i => 0 < |a i| ∧ |a i| < δ)).card : ℝ) * Real.log (1 / δ) ≤
      (Fintype.card ι : ℝ) * Real.log C := by
  set S := univ.filter (fun i : ι => a i ≠ 0)
  set A := univ.filter (fun i : ι => 0 < |a i| ∧ |a i| < δ)
  set B := S \ A
  have hsub : A ⊆ S := by
    intro i hi
    simp only [A, S, mem_filter, mem_univ, true_and] at hi ⊢
    exact abs_pos.mp hi.1
  have hprod_split : ∏ i ∈ S, |a i| = (∏ i ∈ A, |a i|) * (∏ i ∈ B, |a i|) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hA : ∏ i ∈ A, |a i| ≤ δ ^ A.card := by
    calc
      ∏ i ∈ A, |a i| ≤ ∏ _i ∈ A, δ :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => by
          simp only [A, mem_filter, mem_univ, true_and] at hi
          exact hi.2.le)
      _ = δ ^ A.card := by simp
  have hB : ∏ i ∈ B, |a i| ≤ C ^ B.card := by
    calc
      ∏ i ∈ B, |a i| ≤ ∏ _i ∈ B, C :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hbound i)
      _ = C ^ B.card := by simp
  have hBC : C ^ B.card ≤ C ^ Fintype.card ι :=
    pow_le_pow_right₀ hC (Finset.card_le_univ B)
  have h1 : 1 ≤ δ ^ A.card * C ^ Fintype.card ι := by
    have hAn : 0 ≤ ∏ i ∈ A, |a i| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hBn : 0 ≤ ∏ i ∈ B, |a i| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hδp : 0 ≤ δ ^ A.card := pow_nonneg hδ0.le _
    calc
      1 ≤ (∏ i ∈ A, |a i|) * (∏ i ∈ B, |a i|) := by rwa [← hprod_split]
      _ ≤ δ ^ A.card * C ^ B.card := mul_le_mul hA hB hBn hδp
      _ ≤ δ ^ A.card * C ^ Fintype.card ι := mul_le_mul_of_nonneg_left hBC hδp
  have hlog := Real.log_le_log zero_lt_one h1
  rw [Real.log_one, Real.log_mul (pow_pos hδ0 _).ne' (pow_pos (by linarith) _).ne',
    Real.log_pow, Real.log_pow] at hlog
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv]
  linarith

/-- Conjugacy equal-square probability bound (`all-girths/PROOF.md` §4):
in a Galois conjugacy class with `k ≥ 2` distinct squares, each occurring `m` times,
the proportion of equal-square ordered pairs is at most `1/2`. -/
theorem conjugacy_eq_pairs_le_half {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) {m : ℕ}
    (heq : ∀ a ∈ univ.image f, (univ.filter (fun i => f i = a)).card = m)
    (hge : 2 ≤ (univ.image f).card) :
    2 * (univ.filter (fun p : ι × ι => f p.1 = f p.2)).card ≤ (Fintype.card ι) ^ 2 := by
  have hcard : Fintype.card ι = (univ.image f).card * m := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ.image f)
      (fun x _ => mem_image_of_mem f (mem_univ x))
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl (fun a ha => heq a ha), Finset.sum_const, smul_eq_mul]
  have hpairs : (univ.filter (fun p : ι × ι => f p.1 = f p.2)).card =
      (univ.image f).card * m ^ 2 := by
    have hbi : (univ.filter (fun p : ι × ι => f p.1 = f p.2)).card =
        ∑ a ∈ univ.image f, (univ.filter (fun i => f i = a)).card ^ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun p : ι × ι => f p.1)
        (s := univ.filter (fun p : ι × ι => f p.1 = f p.2))
        (t := univ.image f)
        (fun p _ => mem_image_of_mem f (mem_univ p.1))
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hprod : ((univ.filter (fun p : ι × ι => f p.1 = f p.2)).filter
          (fun p : ι × ι => f p.1 = a)) =
          (univ.filter (fun i : ι => f i = a)) ×ˢ (univ.filter (fun i : ι => f i = a)) := by
        ext ⟨u, v⟩
        simp only [mem_filter, mem_univ, true_and, mem_product]
        constructor
        · rintro ⟨huv, hu⟩; exact ⟨hu, huv.symm.trans hu⟩
        · rintro ⟨hu, hv⟩; exact ⟨hu.trans hv.symm, hu⟩
      rw [hprod, Finset.card_product, sq]
    rw [hbi, Finset.sum_congr rfl (fun a ha => by rw [heq a ha]), Finset.sum_const, smul_eq_mul]
  rw [hpairs, hcard]
  have hmul : 2 * ((univ.image f).card * m ^ 2) ≤ (univ.image f).card * ((univ.image f).card * m ^ 2) :=
    Nat.mul_le_mul_right _ hge
  calc
    2 * ((univ.image f).card * m ^ 2) ≤ (univ.image f).card * ((univ.image f).card * m ^ 2) := hmul
    _ = ((univ.image f).card * m) ^ 2 := by ring

end
end CageSpectrum
