import Conjectures.CageGraphMatrix
import Conjectures.MooreGapEntry
import Conjectures.MooreWalkResult

/-! Unified error matrices and basic algebraic properties for all four cases
of the fixed-degree Moore gap theorem (`results/bermond-bollobas-cages/all-girths/PROOF.md`,
Section 1). -/

namespace MooreGap.Cage.All
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section

/-- The all-ones matrix on `V`. -/
def allOnes (V : Type) : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)

section MatrixAlgebra

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem allOnes_isSymm : (allOnes V).IsSymm := by
  ext u v; rfl

theorem adj_comm_P (z : ℝ) (A : Matrix V V ℝ) (j : ℕ) :
    A * Walk.P z A j = Walk.P z A j * A := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Walk.P_zero]
  | one => simp [Walk.P_one]
  | more n ih0 ih1 =>
    rw [Walk.P_step, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ih0, Matrix.mul_assoc A _ A, ih1]

theorem P_isSymm (z : ℝ) {A : Matrix V V ℝ} (hA : A.IsSymm) (j : ℕ) :
    (Walk.P z A j).IsSymm := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [Walk.P_zero]
    exact Matrix.isSymm_one
  | one =>
    rw [Walk.P_one]
    exact hA
  | more n ih0 ih1 =>
    rw [Walk.P_step]
    change (A * Walk.P z A (n + 1) - z • Walk.P z A n)ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      hA.eq, ih1.eq, ih0.eq, adj_comm_P]

omit [DecidableEq V] in
theorem adj_mul_allOnes {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ * allOnes V = (d : ℝ) • allOnes V := by
  ext u v
  rw [adjMatrix_mul_apply, Matrix.smul_apply, allOnes, Matrix.of_apply, smul_eq_mul, mul_one]
  simp [reg u]

omit [DecidableEq V] in
theorem allOnes_mul_adj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    allOnes V * G.adjMatrix ℝ = (d : ℝ) • allOnes V := by
  ext u v
  rw [mul_adjMatrix_apply, Matrix.smul_apply, allOnes, Matrix.of_apply, smul_eq_mul, mul_one]
  simp [reg v]

omit [DecidableEq V] in
theorem adj_comm_allOnes {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ * allOnes V = allOnes V * G.adjMatrix ℝ := by
  rw [adj_mul_allOnes reg, allOnes_mul_adj reg]

theorem P_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (j : ℕ) (u v : V) :
    0 ≤ Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v := by
  rw [EvenWalk.row_poly hd reg]
  exact Nat.cast_nonneg _

theorem P_integ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (j : ℕ) (u v : V) :
    ∃ k : ℤ, Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v = (k : ℝ) := by
  refine ⟨(EvenWalk.row G j u v).card, ?_⟩
  rw [EvenWalk.row_poly hd reg, Int.cast_natCast]

/-- Entrywise dominance between consecutive parities of `P_j(A)` on a `d`-regular graph:
`(d-1) * P_j(A) ≤ A * P_{j+1}(A)` entrywise, giving `P_j(A) u v ≤ (d/(d-1)) * max_w P_{j+1}(A) w v`. -/
theorem P_le_adj_mul_succ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (reg : G.IsRegularOfDegree d) (j : ℕ) (u v : V) :
    ((d : ℝ) - 1) * Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v ≤
      ∑ w ∈ G.neighborFinset u, Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (j + 1) w v := by
  have step := Walk.P_step ((d : ℝ) - 1) (G.adjMatrix ℝ) j
  have hnn : 0 ≤ Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (j + 2) u v :=
    P_nonneg (by omega) reg (j + 2) u v
  rw [step, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, adjMatrix_mul_apply] at hnn
  linarith

theorem P_entry_succ_bound {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (reg : G.IsRegularOfDegree d) {j : ℕ} {B : ℝ}
    (hB : ∀ w v, Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (j + 1) w v ≤ B) (u v : V) :
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v ≤ ((d : ℝ) / ((d : ℝ) - 1)) * B := by
  have hz : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 := P_le_adj_mul_succ hd reg j u v
  have h2 : ∑ w ∈ G.neighborFinset u, Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (j + 1) w v ≤
      (d : ℝ) * B := by
    calc
      _ ≤ ∑ _w ∈ G.neighborFinset u, B := sum_le_sum fun w _ => hB w v
      _ = (d : ℝ) * B := by simp [reg u]
  rw [div_mul_eq_mul_div, le_div_iff₀ hz, mul_comm]
  exact h1.trans h2

end MatrixAlgebra

section ErrorMatrices

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Error matrix for odd girth: `E = J - P_h(A) - P_{h-1}(A)`. -/
def E_odd (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) : Matrix V V ℝ :=
  allOnes V - Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h -
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1)

/-- Error matrix for even girth: `E = d J - (d I + A) P_{h-1}(A)`. -/
def E_even (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) : Matrix V V ℝ :=
  (d : ℝ) • allOnes V - Graph.Q G d (h - 1)

/-- Error matrix for diameter: `E = P_h(A) + P_{h-1}(A) - J`. -/
def E_diam (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) : Matrix V V ℝ :=
  Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h +
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) - allOnes V

/-- Error matrix for bipartite diameter: `E = P_{h-1}(A) - J_*`. -/
def E_bip (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) (c : G.Coloring (Fin 2)) :
    Matrix V V ℝ :=
  EvenWalk.E G d (h - 1) c (-1)

theorem E_odd_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) :
    (E_odd G d h).IsSymm := by
  unfold E_odd
  have hA : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  change (allOnes V - Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h -
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1))ᵀ = _
  rw [Matrix.transpose_sub, Matrix.transpose_sub, allOnes_isSymm.eq,
    (P_isSymm _ hA h).eq, (P_isSymm _ hA (h - 1)).eq]

theorem E_diam_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) :
    (E_diam G d h).IsSymm := by
  unfold E_diam
  have hA : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  change (Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h +
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) - allOnes V)ᵀ = _
  rw [Matrix.transpose_sub, Matrix.transpose_add, allOnes_isSymm.eq,
    (P_isSymm _ hA h).eq, (P_isSymm _ hA (h - 1)).eq]

theorem E_even_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) :
    (E_even G d h).IsSymm := by
  unfold E_even Graph.Q
  have hA : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  have hP := P_isSymm ((d : ℝ) - 1) hA (h - 1)
  change ((d : ℝ) • allOnes V - ((d : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ) *
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1))ᵀ = _
  rw [Matrix.transpose_sub, Matrix.transpose_smul, allOnes_isSymm.eq,
    Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hA.eq, hP.eq, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    adj_comm_P]

theorem E_bip_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ)
    (c : G.Coloring (Fin 2)) : (E_bip G d h c).IsSymm := by
  unfold E_bip EvenWalk.E
  have hA : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  have hP := P_isSymm ((d : ℝ) - 1) hA (h - 1)
  have hJ : (EvenWalk.J c (h - 1)).IsSymm := by
    ext u v
    simp [EvenWalk.J, eq_comm]
  change ((-1 : ℝ) • (EvenWalk.J c (h - 1) -
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1)))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_sub, hJ.eq, hP.eq]

theorem E_odd_comm {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) (h : ℕ) :
    G.adjMatrix ℝ * E_odd G d h = E_odd G d h * G.adjMatrix ℝ := by
  simp only [E_odd, mul_sub, sub_mul, adj_comm_allOnes reg, adj_comm_P]

theorem E_diam_comm {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) (h : ℕ) :
    G.adjMatrix ℝ * E_diam G d h = E_diam G d h * G.adjMatrix ℝ := by
  simp only [E_diam, mul_sub, sub_mul, mul_add, add_mul, adj_comm_allOnes reg, adj_comm_P]

theorem E_even_comm {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) (h : ℕ) :
    G.adjMatrix ℝ * E_even G d h = E_even G d h * G.adjMatrix ℝ := by
  simp only [E_even, Graph.Q, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    adj_comm_allOnes reg]
  congr 1
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    ← Matrix.mul_assoc, adj_comm_P]

theorem E_bip_comm {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) (h : ℕ) (c : G.Coloring (Fin 2)) :
    G.adjMatrix ℝ * E_bip G d h c = E_bip G d h c * G.adjMatrix ℝ := by
  simp only [E_bip, EvenWalk.E, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    EvenWalk.commute reg c (h - 1), adj_comm_P]

theorem E_odd_integ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (h : ℕ) (u v : V) :
    ∃ k : ℤ, E_odd G d h u v = (k : ℝ) := by
  obtain ⟨a, ha⟩ := P_integ hd reg h u v
  obtain ⟨b, hb⟩ := P_integ hd reg (h - 1) u v
  refine ⟨1 - a - b, ?_⟩
  simp [E_odd, allOnes, ha, hb]

theorem E_diam_integ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (h : ℕ) (u v : V) :
    ∃ k : ℤ, E_diam G d h u v = (k : ℝ) := by
  obtain ⟨a, ha⟩ := P_integ hd reg h u v
  obtain ⟨b, hb⟩ := P_integ hd reg (h - 1) u v
  refine ⟨a + b - 1, ?_⟩
  simp [E_diam, allOnes, ha, hb]

theorem E_even_integ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (h : ℕ) (u v : V) :
    ∃ k : ℤ, E_even G d h u v = (k : ℝ) := by
  refine ⟨(d : ℤ) - ∑ w ∈ G.neighborFinset u,
      (((EvenWalk.row G (h - 1) u v).card : ℤ) + (EvenWalk.row G (h - 1) w v).card), ?_⟩
  simp only [E_even, Matrix.sub_apply, Matrix.smul_apply, allOnes, Matrix.of_apply,
    smul_eq_mul, mul_one, Graph.entry hd reg]
  push_cast
  rfl

theorem E_bip_integ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (h : ℕ) (c : G.Coloring (Fin 2)) (u v : V) :
    ∃ k : ℤ, E_bip G d h c u v = (k : ℝ) := by
  obtain ⟨a, ha⟩ := P_integ hd reg (h - 1) u v
  refine ⟨a - if Even (h - 1) ↔ c u = c v then 1 else 0, ?_⟩
  simp only [E_bip, EvenWalk.E, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    neg_one_mul, neg_sub, EvenWalk.J, Matrix.of_apply, ha]
  split <;> push_cast <;> ring

end ErrorMatrices

/-- The same choice of case determines the scale, both scalar coefficients and the
error matrix. In particular, a witness cannot choose a zero matrix independently. -/
inductive ErrorForm {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ) :
    ℕ → ℝ → (ℝ → ℝ) → Matrix V V ℝ → Prop where
  | odd : ErrorForm G d h h 1 (fun _ => -1) (E_odd G d h)
  | even : ErrorForm G d h (h - 1) 0 (fun x => -((d : ℝ) + x)) (E_even G d h)
  | diam : ErrorForm G d h h 1 (fun _ => 1) (E_diam G d h)
  | bip (c : G.Coloring (Fin 2)) :
      ErrorForm G d h (h - 1) 0 (fun _ => 1) (E_bip G d h c)

/-- Unified output of Section 1 for any of the four fixed-degree Moore problems:
a `d`-regular graph together with a symmetric nonnegative integral commuting error matrix `E`
with bounded row sums, uniform entry bounds on `P_j(A)` (`j < s`), and trivial diagonal traces
up to radius `r`. -/
structure ErrorData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d h r : ℕ) (M B : ℝ) where
  regular : G.IsRegularOfDegree d
  s : ℕ
  b : ℝ
  a : ℝ → ℝ
  E : Matrix V V ℝ
  form : ErrorForm G d h s b a E
  symm : E.IsSymm
  comm : G.adjMatrix ℝ * E = E * G.adjMatrix ℝ
  nonneg : ∀ u v, 0 ≤ E u v
  integ : ∀ u v, ∃ k : ℤ, E u v = (k : ℝ)
  row_sum_le : ∀ u, ∑ v, E u v ≤ M
  entry_bound : ∀ j < s, ∀ u v, 0 ≤ Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v ∧
    Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v ≤ B
  diag_trivial : ∀ j ≤ r, ∀ u, Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u u =
    if Even j then 1 else 0

end
end MooreGap.Cage.All
