import Definitions.Def_Prove2MeNormalizedNordhausGaddum
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 11 modules in the import closure of
`NormalizedNordhausGaddum.lean`: NormalizedNordhausGaddum/{Spectral, Basic, Cut, Rows, Parallel,
Setting, Sparse, DenseAux, Dense, Transport} and NormalizedNordhausGaddum). Lean formalization
committed by Cinna Davis; written proof in `results/normalized-nordhaus-gaddum/PROOF.md`.
This file uses only the imports `Definitions.Def_Prove2MeNormalizedNordhausGaddum` and `Mathlib`.

Modified for Prove2Me: the modules are concatenated in dependency order, each in its own
`section`, with their imports removed. Backports to Lean 4.33.1 / Mathlib 0df444a3:
the lemma names `ite_eq_left`/`ite_eq_right` used with a condition argument are replaced by
`if_pos`/`if_neg`, and the file sets `maxHeartbeats` to 2000000 (several proofs exceed the
default limit in this Mathlib). Five `positivity` calls (four in `row_bound`, module Rows, and
one in `Hyp.row_eps`, module Setting) are replaced by explicit `add_nonneg`/`mul_nonneg`/`div_nonneg`
terms, because `positivity` takes about 30 s each there in this Mathlib. The code is otherwise unchanged. A new section
`NormalizedNordhausGaddumBridge` (not in the source repository) identifies the platform's
`degree`, `normalizedLaplacian` and `connectivity` with the source's `dg`, `normLap` and
`lambda2` on `Fin n`, and `solution` applies the source theorem
`NormalizedNordhausGaddum.normalized_nordhaus_gaddum` with vertex type `Fin n`.

The source code is distributed under the MIT License:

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
-/

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Spectral.lean =====
section
/-!
# Courant–Fischer facts for the second-smallest eigenvalue

For a real symmetric matrix `M` indexed by a finite type of cardinality at least two,
`lam2 hM` is the second-smallest eigenvalue, read from Mathlib's antitone (decreasing)
eigenvalue list `Matrix.IsHermitian.eigenvalues₀`.  We prove the two Rayleigh-quotient
facts used in the normalized Nordhaus–Gaddum argument.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

section Spectral

variable {M : Matrix V V ℝ} (hM : M.IsHermitian)

/-- The eigenvectors of `M`, as plain functions. -/
noncomputable def evec (j : V) : V → ℝ := fun i => (hM.eigenvectorUnitary : Matrix V V ℝ) i j

lemma mulVec_evec (j : V) : M *ᵥ evec hM j = hM.eigenvalues j • evec hM j := by
  have h := hM.mulVec_eigenvectorBasis j
  have he : evec hM j = ⇑(hM.eigenvectorBasis j) := by
    funext i; simp [evec]
  rw [he]; exact h

lemma evec_complete (i k : V) :
    ∑ j, evec hM j i * evec hM j k = if i = k then 1 else 0 := by
  have h := (Matrix.mem_unitaryGroup_iff.mp (hM.eigenvectorUnitary).2)
  have := congrFun (congrFun h i) k
  simpa [Matrix.mul_apply, evec, Matrix.one_apply] using this

lemma evec_orth (j k : V) :
    evec hM j ⬝ᵥ evec hM k = if j = k then 1 else 0 := by
  have h := (Matrix.mem_unitaryGroup_iff'.mp (hM.eigenvectorUnitary).2)
  have := congrFun (congrFun h j) k
  simpa [Matrix.mul_apply, evec, Matrix.one_apply, dotProduct] using this

lemma expand (x : V → ℝ) : x = ∑ j, (evec hM j ⬝ᵥ x) • evec hM j := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  have : ∀ j, (∑ k, evec hM j k * x k) * evec hM j i
      = ∑ k, x k * (evec hM j i * evec hM j k) := by
    intro j; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, evec_complete]
  simp

lemma dot_expand (x y : V → ℝ) :
    x ⬝ᵥ y = ∑ j, (evec hM j ⬝ᵥ x) * (evec hM j ⬝ᵥ y) := by
  conv_lhs => rw [expand hM y]
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x (evec hM j)]; ring

lemma quad_expand (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = ∑ j, hM.eigenvalues j * (evec hM j ⬝ᵥ x) * (evec hM j ⬝ᵥ y) := by
  conv_lhs => rw [expand hM y]
  rw [Matrix.mulVec_sum, dotProduct_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.mulVec_smul, mulVec_evec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm x (evec hM j)]; ring

/-- The equivalence used by Mathlib to index `eigenvalues` by `V`. -/
noncomputable def eqv : Fin (Fintype.card V) ≃ V :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

lemma eigenvalues_eq (j : V) : hM.eigenvalues j = hM.eigenvalues₀ ((eqv (V := V)).symm j) := rfl

/-- The second-smallest eigenvalue (Mathlib's eigenvalue list is sorted decreasingly). -/
noncomputable def lam2 (h2 : 2 ≤ Fintype.card V) : ℝ :=
  hM.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩

/-- The index of the smallest eigenvalue. -/
noncomputable def jmin (h2 : 2 ≤ Fintype.card V) : V :=
  (eqv (V := V)) ⟨Fintype.card V - 1, by omega⟩

lemma lam2_le_eigenvalues (h2 : 2 ≤ Fintype.card V) (j : V) (hj : j ≠ jmin h2) :
    lam2 hM h2 ≤ hM.eigenvalues j := by
  rw [eigenvalues_eq, lam2]
  apply hM.eigenvalues₀_antitone
  have hj' : (eqv (V := V)).symm j ≠ ⟨Fintype.card V - 1, by omega⟩ := by
    intro h; apply hj; rw [jmin, ← h]; simp
  have hlt := ((eqv (V := V)).symm j).isLt
  have hne : ((eqv (V := V)).symm j).val ≠ Fintype.card V - 1 := by
    intro h; apply hj'; ext; exact h
  show ((eqv (V := V)).symm j).val ≤ Fintype.card V - 2
  omega

/-- Rayleigh lower bound on vectors orthogonal to an eigenvector of the smallest eigenvalue. -/
theorem lam2_le_quad_of_orth (h2 : 2 ≤ Fintype.card V) (v : V → ℝ) (m : ℝ)
    (hv : M *ᵥ v = m • v) (hv0 : v ≠ 0) (hmin : ∀ y : V → ℝ, m * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y))
    (x : V → ℝ) (hx : x ⬝ᵥ v = 0) :
    lam2 hM h2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  by_cases hlm : lam2 hM h2 ≤ m
  · have hxx : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    nlinarith [hmin x]
  push Not at hlm
  set j0 := jmin (V := V) h2
  -- coefficients of v vanish away from j0
  have hcoef : ∀ k, k ≠ j0 → evec hM k ⬝ᵥ v = 0 := by
    intro k hk
    have h1 : evec hM k ⬝ᵥ (M *ᵥ v) = hM.eigenvalues k * (evec hM k ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hT : Mᵀ = M := by
        have := hM.eq; rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this; exact this
      rw [hT, dotProduct_comm, mulVec_evec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [hv, dotProduct_smul, smul_eq_mul] at h1
    have hk2 := lam2_le_eigenvalues hM h2 k hk
    have : (hM.eigenvalues k - m) * (evec hM k ⬝ᵥ v) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hvj0 : evec hM j0 ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hv0
    rw [expand hM v]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j0
    · rw [hk, h0, zero_smul]
    · rw [hcoef k hk, zero_smul]
  have hxj0 : evec hM j0 ⬝ᵥ x = 0 := by
    have h := dot_expand hM x v
    rw [hx] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at h
    have hrest : ∑ k ∈ Finset.univ.erase j0, (evec hM k ⬝ᵥ x) * (evec hM k ⬝ᵥ v) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      rw [hcoef k (Finset.ne_of_mem_erase hk), mul_zero]
    rw [hrest, add_zero] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact h'
    · exact absurd h' hvj0
  rw [quad_expand hM x x, dot_expand hM x x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = j0
  · rw [hk, hxj0]; simp
  · have := lam2_le_eigenvalues hM h2 k hk
    have h0 : 0 ≤ (evec hM k ⬝ᵥ x) * (evec hM k ⬝ᵥ x) := mul_self_nonneg _
    nlinarith

/-- Rayleigh upper bound: a two-dimensional `M`-orthogonal test space bounds `λ₂`. -/
theorem lam2_le_of_test (h2 : 2 ≤ Fintype.card V) (u x : V → ℝ) (t : ℝ)
    (hux : u ⬝ᵥ x = 0) (huMx : u ⬝ᵥ (M *ᵥ x) = 0)
    (hu : 0 < u ⬝ᵥ u) (hx : 0 < x ⬝ᵥ x)
    (hRu : u ⬝ᵥ (M *ᵥ u) ≤ t * (u ⬝ᵥ u)) (hRx : x ⬝ᵥ (M *ᵥ x) ≤ t * (x ⬝ᵥ x)) :
    lam2 hM h2 ≤ t := by
  set j0 := jmin (V := V) h2
  set b := evec hM j0
  have hT : Mᵀ = M := by
    have := hM.eq; rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this; exact this
  have hsymm : ∀ p q : V → ℝ, p ⬝ᵥ (M *ᵥ q) = q ⬝ᵥ (M *ᵥ p) := by
    intro p q
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  -- a nonzero vector `w` in the span, orthogonal to `b`
  obtain ⟨α, β, hw0, hwb⟩ : ∃ α β : ℝ,
      0 < (α • u + β • x) ⬝ᵥ (α • u + β • x) ∧ b ⬝ᵥ (α • u + β • x) = 0 := by
    by_cases hub : b ⬝ᵥ u = 0
    · refine ⟨1, 0, ?_, ?_⟩
      · simpa using hu
      · simpa using hub
    · refine ⟨b ⬝ᵥ x, -(b ⬝ᵥ u), ?_, ?_⟩
      · have e1 : (( b ⬝ᵥ x) • u + (-(b ⬝ᵥ u)) • x) ⬝ᵥ ((b ⬝ᵥ x) • u + (-(b ⬝ᵥ u)) • x)
            = (b ⬝ᵥ x)^2 * (u ⬝ᵥ u) + (b ⬝ᵥ u)^2 * (x ⬝ᵥ x) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul]
          rw [dotProduct_comm x u, hux]; ring
        rw [e1]
        have : 0 < (b ⬝ᵥ u)^2 := by positivity
        have : 0 ≤ (b ⬝ᵥ x)^2 * (u ⬝ᵥ u) := by positivity
        nlinarith
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  set w := α • u + β • x with hwdef
  have hMw : w ⬝ᵥ (M *ᵥ w) ≤ t * (w ⬝ᵥ w) := by
    have e1 : w ⬝ᵥ (M *ᵥ w) = α^2 * (u ⬝ᵥ (M *ᵥ u)) + β^2 * (x ⬝ᵥ (M *ᵥ x)) := by
      simp only [hwdef, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hsymm x u, huMx]; ring
    have e2 : w ⬝ᵥ w = α^2 * (u ⬝ᵥ u) + β^2 * (x ⬝ᵥ x) := by
      simp only [hwdef, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      rw [dotProduct_comm x u, hux]; ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hRu (sq_nonneg α)
    have := mul_le_mul_of_nonneg_left hRx (sq_nonneg β)
    nlinarith
  have hlow : lam2 hM h2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
    rw [quad_expand hM w w, dot_expand hM w w, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = j0
    · rw [hk]; simp [b] at hwb; rw [hwb]; simp
    · have := lam2_le_eigenvalues hM h2 k hk
      have h0 : 0 ≤ (evec hM k ⬝ᵥ w) * (evec hM k ⬝ᵥ w) := mul_self_nonneg _
      nlinarith
  have := le_trans hlow hMw
  exact le_of_mul_le_mul_right this hw0

end Spectral

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Basic.lean =====
section
/-!
# The normalized Laplacian and its second-smallest eigenvalue

`normLap G = D^{-1/2} (D - A) D^{-1/2}` where `D^{-1/2}` takes the inverse square root of a
zero degree to be zero (Lean's `(√0)⁻¹ = 0`), exactly the convention of the source.
`lambda2 G` is its second-smallest eigenvalue (with multiplicity).
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V]

/-- Degree as a real number. -/
noncomputable def dg (G : SimpleGraph V) (i : V) : ℝ := (G.degree i : ℝ)

/-- `D^{-1/2}`, with the inverse square root of a zero degree equal to zero. -/
noncomputable def invSqrtDeg (G : SimpleGraph V) : Matrix V V ℝ :=
  diagonal (fun i => (√(G.degree i : ℝ))⁻¹)

/-- The normalized Laplacian `D^{-1/2} (D - A) D^{-1/2}`. -/
noncomputable def normLap (G : SimpleGraph V) : Matrix V V ℝ :=
  invSqrtDeg G * G.lapMatrix ℝ * invSqrtDeg G

lemma normLap_isHermitian (G : SimpleGraph V) : (normLap G).IsHermitian := by
  unfold normLap invSqrtDeg
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    (G.isHermitian_lapMatrix (R := ℝ)).eq]
  simp [Matrix.mul_assoc]

/-- The second-smallest eigenvalue of the normalized Laplacian (zero if `|V| < 2`). -/
noncomputable def lambda2 (G : SimpleGraph V) : ℝ :=
  if h : 2 ≤ Fintype.card V then lam2 (normLap_isHermitian G) h else 0

lemma lambda2_eq (G : SimpleGraph V) (h : 2 ≤ Fintype.card V) :
    lambda2 G = lam2 (normLap_isHermitian G) h := by
  simp [lambda2, h]

/-- Sum of degrees. -/
noncomputable def sdeg (G : SimpleGraph V) : ℝ := ∑ i, dg G i

/-- Adjacency bilinear form. -/
noncomputable def aq (G : SimpleGraph V) (x y : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then x i * y j else 0

lemma dg_nonneg (G : SimpleGraph V) (i : V) : 0 ≤ dg G i := Nat.cast_nonneg _

lemma sqrt_dg_sq (G : SimpleGraph V) (i : V) : √(dg G i) * √(dg G i) = dg G i :=
  Real.mul_self_sqrt (dg_nonneg G i)

lemma dg_ne_zero_of_adj (G : SimpleGraph V) {i j : V} (h : G.Adj i j) : dg G i ≠ 0 := by
  unfold dg
  have : 0 < G.degree i := (G.degree_pos_iff_exists_adj i).mpr ⟨j, h⟩
  exact_mod_cast this.ne'

lemma aq_comm (G : SimpleGraph V) (x y : V → ℝ) : aq G x y = aq G y x := by
  unfold aq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h : G.Adj i j
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma lap_bilin (G : SimpleGraph V) (z w : V → ℝ) :
    z ⬝ᵥ (G.lapMatrix ℝ *ᵥ w) = ∑ i, dg G i * z i * w i - aq G z w := by
  unfold SimpleGraph.lapMatrix aq dg
  rw [sub_mulVec, dotProduct_sub, SimpleGraph.dotProduct_mulVec_adjMatrix]
  congr 1
  simp only [dotProduct, SimpleGraph.degMatrix_mulVec_apply]
  apply Finset.sum_congr rfl; intro i _; ring

lemma lap_quad_sum (G : SimpleGraph V) (z : V → ℝ) :
    z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (z i - z j) ^ 2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

lemma lap_quad_nonneg (G : SimpleGraph V) (z : V → ℝ) :
    0 ≤ z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
  rw [lap_quad_sum]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  split_ifs <;> positivity

lemma lap_quad_congr (G : SimpleGraph V) (z z' : V → ℝ)
    (h : ∀ i, dg G i ≠ 0 → z i = z' i) :
    z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = z' ⬝ᵥ (G.lapMatrix ℝ *ᵥ z') := by
  rw [lap_quad_sum, lap_quad_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hij : G.Adj i j
  · rw [if_pos hij, if_pos hij, h i (dg_ne_zero_of_adj G hij),
      h j (dg_ne_zero_of_adj G hij.symm)]
  · rw [if_neg hij, if_neg hij]

lemma normLap_mulVec (G : SimpleGraph V) (x : V → ℝ) :
    normLap G *ᵥ x = fun i => (√(dg G i))⁻¹ *
      (G.lapMatrix ℝ *ᵥ (fun k => (√(dg G k))⁻¹ * x k)) i := by
  unfold normLap invSqrtDeg dg
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  rw [mulVec_diagonal]
  congr 2
  funext k
  rw [mulVec_diagonal]

lemma normLap_quad (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (normLap G *ᵥ x) =
      (fun k => (√(dg G k))⁻¹ * x k) ⬝ᵥ
        (G.lapMatrix ℝ *ᵥ (fun k => (√(dg G k))⁻¹ * x k)) := by
  rw [normLap_mulVec]
  simp only [dotProduct]
  apply Finset.sum_congr rfl; intro i _; ring

lemma normLap_quad_nonneg (G : SimpleGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (normLap G *ᵥ x) := by
  rw [normLap_quad]; exact lap_quad_nonneg G _

lemma normLap_symm (G : SimpleGraph V) (p q : V → ℝ) :
    p ⬝ᵥ (normLap G *ᵥ q) = q ⬝ᵥ (normLap G *ᵥ p) := by
  have hT : (normLap G)ᵀ = normLap G := by
    have := (normLap_isHermitian G).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this; exact this
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- The vector `D^{1/2} y`. -/
noncomputable def hv (G : SimpleGraph V) (y : V → ℝ) : V → ℝ := fun i => √(dg G i) * y i

lemma inv_sqrt_mul_sqrt (G : SimpleGraph V) (i : V) (h : dg G i ≠ 0) :
    (√(dg G i))⁻¹ * √(dg G i) = 1 := by
  have : 0 < √(dg G i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (dg_nonneg G i) (Ne.symm h))
  field_simp

lemma normLap_quad_hv (G : SimpleGraph V) (y : V → ℝ) :
    hv G y ⬝ᵥ (normLap G *ᵥ hv G y) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
  rw [normLap_quad]
  apply lap_quad_congr
  intro i hi
  simp only [hv]
  rw [← mul_assoc, inv_sqrt_mul_sqrt G i hi, one_mul]

lemma hv_dot_hv (G : SimpleGraph V) (y z : V → ℝ) :
    hv G y ⬝ᵥ hv G z = ∑ i, dg G i * y i * z i := by
  simp only [hv, dotProduct]
  apply Finset.sum_congr rfl; intro i _
  have := sqrt_dg_sq G i
  calc √(dg G i) * y i * (√(dg G i) * z i) = (√(dg G i) * √(dg G i)) * y i * z i := by ring
    _ = dg G i * y i * z i := by rw [this]

/-- `D^{1/2} 1`. -/
noncomputable def vperron (G : SimpleGraph V) : V → ℝ := fun i => √(dg G i)

lemma vperron_eq (G : SimpleGraph V) : vperron G = hv G 1 := by
  funext i; simp [vperron, hv]

lemma normLap_vperron (G : SimpleGraph V) : normLap G *ᵥ vperron G = 0 := by
  rw [normLap_mulVec]
  funext i
  have hL : (G.lapMatrix ℝ *ᵥ (fun k => (√(dg G k))⁻¹ * vperron G k)) i = 0 := by
    rw [SimpleGraph.lapMatrix_mulVec_apply]
    have hnb : ∀ u ∈ G.neighborFinset i, (√(dg G u))⁻¹ * vperron G u = 1 := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact inv_sqrt_mul_sqrt G u (dg_ne_zero_of_adj G hu.symm)
    rw [Finset.sum_congr rfl hnb]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hi : dg G i = 0
    · have : (G.degree i : ℝ) = 0 := hi
      rw [this]; ring
    · simp only [vperron]; rw [inv_sqrt_mul_sqrt G i hi]; ring
  simp [hL]

lemma vperron_dot (G : SimpleGraph V) : vperron G ⬝ᵥ vperron G = sdeg G := by
  rw [vperron_eq, hv_dot_hv]; simp [sdeg]

lemma normLap_dot_vperron (G : SimpleGraph V) (x : V → ℝ) :
    vperron G ⬝ᵥ (normLap G *ᵥ x) = 0 := by
  rw [normLap_symm, normLap_vperron, dotProduct_zero]

lemma sdeg_pos_of (G : SimpleGraph V) {i : V} (hi : dg G i ≠ 0) : 0 < sdeg G := by
  unfold sdeg
  have h1 : 0 < dg G i := lt_of_le_of_ne (dg_nonneg G i) (Ne.symm hi)
  calc (0:ℝ) < dg G i := h1
    _ ≤ ∑ j, dg G j := Finset.single_le_sum (fun j _ => dg_nonneg G j) (Finset.mem_univ i)

lemma vperron_ne_zero (G : SimpleGraph V) (hs : 0 < sdeg G) : vperron G ≠ 0 := by
  intro h
  have := vperron_dot G
  rw [h, dotProduct_zero] at this
  linarith

/-- **(F1)** The degree-corrected adjacency form is dominated, for every real vector. -/
theorem adj_form_le (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hs : 0 < sdeg G)
    (y : V → ℝ) :
    aq G y y ≤ (1 - lambda2 G) * (∑ i, dg G i * y i * y i)
      + lambda2 G * (∑ i, dg G i * y i) ^ 2 / sdeg G := by
  rw [lambda2_eq G h2]
  set l := lam2 (normLap_isHermitian G) h2
  set v := vperron G
  set x := hv G y
  set t := (x ⬝ᵥ v) / sdeg G
  set x' := x - t • v
  have hx'v : x' ⬝ᵥ v = 0 := by
    simp only [x', sub_dotProduct, smul_dotProduct, smul_eq_mul, vperron_dot, t, v]
    field_simp; ring
  have hLB := lam2_le_quad_of_orth (normLap_isHermitian G) h2 v 0
    (by rw [normLap_vperron, zero_smul]) (vperron_ne_zero G hs)
    (fun y => by rw [zero_mul]; exact normLap_quad_nonneg G y) x' hx'v
  have hLv : normLap G *ᵥ v = 0 := normLap_vperron G
  have hvL : v ⬝ᵥ (normLap G *ᵥ x) = 0 := normLap_dot_vperron G x
  have hq : x' ⬝ᵥ (normLap G *ᵥ x') = x ⬝ᵥ (normLap G *ᵥ x) := by
    simp only [x', Matrix.mulVec_sub, Matrix.mulVec_smul, hLv, smul_zero, sub_zero,
      sub_dotProduct, smul_dotProduct, smul_eq_mul, hvL]
    ring
  have hn : x' ⬝ᵥ x' = x ⬝ᵥ x - (x ⬝ᵥ v) ^ 2 / sdeg G := by
    simp only [x', sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, vperron_dot, t, v]
    rw [dotProduct_comm v x]
    field_simp; ring
  have hxv : x ⬝ᵥ v = ∑ i, dg G i * y i := by
    simp only [x, v, vperron_eq, hv_dot_hv]; simp
  have hxx : x ⬝ᵥ x = ∑ i, dg G i * y i * y i := hv_dot_hv G y y
  have hxL : x ⬝ᵥ (normLap G *ᵥ x) = ∑ i, dg G i * y i * y i - aq G y y := by
    rw [normLap_quad_hv, lap_bilin]
  rw [hq, hn, hxv, hxx, hxL] at hLB
  have : l * (∑ i, dg G i * y i) ^ 2 / sdeg G = l * ((∑ i, dg G i * y i) ^ 2 / sdeg G) := by
    ring
  rw [this]
  nlinarith

/-- Rayleigh upper bound in `y`-coordinates for a vector `y` with `d · y = 0`. -/
theorem lambda2_le_of_test (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hs : 0 < sdeg G)
    (y : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (hdy : ∑ i, dg G i * y i = 0)
    (hpos : 0 < ∑ i, dg G i * y i * y i)
    (hR : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ t * ∑ i, dg G i * y i * y i) :
    lambda2 G ≤ t := by
  rw [lambda2_eq G h2]
  apply lam2_le_of_test (normLap_isHermitian G) h2 (vperron G) (hv G y) t
  · rw [vperron_eq, hv_dot_hv]; simpa using hdy
  · exact normLap_dot_vperron G _
  · rw [vperron_dot]; exact hs
  · rw [hv_dot_hv]; exact hpos
  · rw [normLap_vperron, dotProduct_zero, vperron_dot]; positivity
  · rw [normLap_quad_hv, hv_dot_hv]; exact hR

lemma normLap_single_isolated (G : SimpleGraph V) (i : V) (hi : dg G i = 0) :
    normLap G *ᵥ Pi.single i 1 = 0 := by
  have hz : (fun k => (√(dg G k))⁻¹ * (Pi.single i (1:ℝ) : V → ℝ) k) = 0 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [hk]
  rw [normLap_mulVec, hz]
  funext k
  simp

/-- `λ₂ ≤ 0` when there is an isolated vertex. -/
theorem lambda2_le_zero_of_isolated (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (i : V)
    (hi : dg G i = 0) : lambda2 G ≤ 0 := by
  rw [lambda2_eq G h2]
  have hz := normLap_single_isolated G i hi
  have hei2 : ∀ x : V → ℝ, (Pi.single i (1:ℝ)) ⬝ᵥ (normLap G *ᵥ x) = 0 := by
    intro x
    rw [normLap_symm, hz, dotProduct_zero]
  by_cases hs : 0 < sdeg G
  · apply lam2_le_of_test (normLap_isHermitian G) h2 (Pi.single i 1) (vperron G) 0
    · simp [vperron, hi]
    · exact hei2 _
    · simp
    · rw [vperron_dot]; exact hs
    · rw [hz]; simp
    · rw [normLap_vperron]; simp
  · -- no edges at all: every vertex is isolated
    have hall : ∀ k, dg G k = 0 := by
      intro k
      by_contra hk
      exact hs (sdeg_pos_of G hk)
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [h a, h b])
      omega
    have hzj := normLap_single_isolated G j (hall j)
    apply lam2_le_of_test (normLap_isHermitian G) h2 (Pi.single i 1) (Pi.single j 1) 0
    · simp [Ne.symm hj]
    · exact hei2 _
    · simp
    · simp
    · rw [hz]; simp
    · rw [hzj]; simp

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Cut.lean =====
section
/-!
# Test-vector bounds: the cut test, pair tests, and complement identities
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V]

/-- Number of ordered adjacent pairs `(i, j)` with `i ∈ S`, `j ∉ S`. -/
noncomputable def cut (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ i ∈ S ∧ j ∉ S then (1:ℝ) else 0

/-- Volume of a vertex set. -/
noncomputable def vol (G : SimpleGraph V) (S : Finset V) : ℝ := ∑ i ∈ S, dg G i

lemma cut_nonneg (G : SimpleGraph V) (S : Finset V) : 0 ≤ cut G S := by
  unfold cut
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  split_ifs <;> norm_num

lemma vol_add_compl (G : SimpleGraph V) (S : Finset V) : vol G S + vol G Sᶜ = sdeg G := by
  unfold vol sdeg
  exact Finset.sum_add_sum_compl S _

lemma sum_split {S : Finset V} (f g : V → ℝ) :
    ∑ i, (if i ∈ S then f i else g i) = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, g i := by
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi; rw [if_pos hi]
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_compl] at hi; rw [if_neg hi]

/-- **Cut test (2).** -/
theorem lambda2_le_cut (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (S : Finset V)
    (hS : 0 < vol G S) (hSc : 0 < vol G Sᶜ) :
    lambda2 G ≤ cut G S * (1 / vol G S + 1 / vol G Sᶜ) := by
  set a := vol G S
  set b := vol G Sᶜ
  set k := 1 / a + 1 / b
  set y : V → ℝ := fun i => if i ∈ S then 1 / a else -(1 / b)
  have hs : 0 < sdeg G := by rw [← vol_add_compl G S]; linarith
  have hdy : ∑ i, dg G i * y i = 0 := by
    have : ∀ i, dg G i * y i = if i ∈ S then dg G i * (1 / a) else dg G i * (-(1/b)) := by
      intro i; simp only [y]; split_ifs <;> rfl
    simp_rw [this]
    rw [sum_split, ← Finset.sum_mul, ← Finset.sum_mul]
    show a * (1/a) + b * (-(1/b)) = 0
    field_simp; ring
  have hyy : ∑ i, dg G i * y i * y i = k := by
    have : ∀ i, dg G i * y i * y i =
        if i ∈ S then dg G i * (1 / a ^ 2) else dg G i * (1 / b ^ 2) := by
      intro i; simp only [y]; split_ifs <;> ring
    simp_rw [this]
    rw [sum_split, ← Finset.sum_mul, ← Finset.sum_mul]
    show a * (1 / a ^ 2) + b * (1 / b ^ 2) = k
    simp only [k]; field_simp
  have hk : 0 < k := by positivity
  apply lambda2_le_of_test G h2 hs y _ (mul_nonneg (cut_nonneg G S) hk.le) hdy (by rw [hyy]; exact hk)
  rw [hyy, lap_quad_sum]
  have hpt : ∀ i j, (if G.Adj i j then (y i - y j) ^ 2 else 0) =
      k ^ 2 * ((if G.Adj i j ∧ i ∈ S ∧ j ∉ S then (1:ℝ) else 0)
        + (if G.Adj j i ∧ j ∈ S ∧ i ∉ S then (1:ℝ) else 0)) := by
    intro i j
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := hij.symm
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hij, hji, hi, hj, y, k]
      · simp [hij, hji, hi, hj, y, k]
      · simp [hij, hji, hi, hj, y, k]; ring
      · simp [hij, hji, hi, hj, y, k]
    · have hji : ¬ G.Adj j i := fun h => hij h.symm
      simp [hij, hji]
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, if G.Adj j i ∧ j ∈ S ∧ i ∉ S then (1:ℝ) else 0) = cut G S := by
    unfold cut; rw [Finset.sum_comm]
  rw [hswap]
  unfold cut
  apply le_of_eq
  ring

lemma sum_pair {i j : V} (hij : i ≠ j) (f : V → ℝ) (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero, add_zero]
  intro k hk
  exact hf k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)

/-- Pair test: for distinct non-isolated `i, j`, `λ₂ ≤ 1 + 2 [i ∼ j] / (d_i + d_j)`. -/
theorem lambda2_le_pair (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) {i j : V} (hij : i ≠ j)
    (hi : 0 < dg G i) (hj : 0 < dg G j) :
    lambda2 G ≤ 1 + 2 * (if G.Adj i j then 1 else 0) / (dg G i + dg G j) := by
  set di := dg G i
  set dj := dg G j
  set y : V → ℝ := fun k => if k = i then dj else if k = j then -di else 0
  have hyi : y i = dj := by simp [y]
  have hyj : y j = -di := by simp [y, Ne.symm hij]
  have hy0 : ∀ k, k ≠ i → k ≠ j → y k = 0 := by intro k h1 h2; simp [y, h1, h2]
  have hs : 0 < sdeg G := sdeg_pos_of G hi.ne'
  have hdy : ∑ k, dg G k * y k = 0 := by
    rw [sum_pair hij _ (fun k h1 h2 => by rw [hy0 k h1 h2, mul_zero]), hyi, hyj]
    simp only [di, dj]; ring
  have hyy : ∑ k, dg G k * y k * y k = di * dj * (di + dj) := by
    rw [sum_pair hij _ (fun k h1 h2 => by rw [hy0 k h1 h2]; ring), hyi, hyj]
    simp only [di, dj]; ring
  have haq : aq G y y = -2 * di * dj * (if G.Adj i j then 1 else 0) := by
    unfold aq
    have hrow : ∀ k, (∑ l, if G.Adj k l then y k * y l else 0) =
        (if G.Adj k i then y k * y i else 0) + (if G.Adj k j then y k * y j else 0) := by
      intro k
      apply sum_pair hij
      intro l h1 h2
      rw [hy0 l h1 h2]; simp
    simp_rw [hrow]
    rw [sum_pair hij]
    · simp only [SimpleGraph.irrefl, ite_false, hyi, hyj]
      by_cases hadj : G.Adj i j
      · simp [hadj, hadj.symm]; ring
      · have : ¬ G.Adj j i := fun h => hadj h.symm
        simp [hadj, this]
    · intro k h1 h2
      rw [hy0 k h1 h2]; simp
  have hpos : 0 < di * dj * (di + dj) := by positivity
  apply lambda2_le_of_test G h2 hs y _ _ hdy (by rw [hyy]; exact hpos)
  · rw [lap_bilin, hyy, haq]
    apply le_of_eq
    field_simp
    split_ifs <;> ring
  · positivity

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Rows.lean =====
section
/-!
# Simultaneous estimates for adjacency rows

The projection `Pr g` onto the orthogonal complement of `span {1, g}` (with `g` the centered
degree vector, the same for a graph and its complement) and the uniform row bound (1).
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-! ### Complement identities -/

lemma dg_compl (G : SimpleGraph V) (i : V) :
    dg Gᶜ i = (Fintype.card V : ℝ) - 1 - dg G i := by
  unfold dg
  rw [SimpleGraph.degree_compl]
  have h := G.degree_lt_card_verts i
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp

lemma dg_le (G : SimpleGraph V) (i : V) : dg G i ≤ (Fintype.card V : ℝ) - 1 := by
  have h1 := dg_nonneg Gᶜ i
  rw [dg_compl] at h1; linarith

lemma sdeg_compl (G : SimpleGraph V) :
    sdeg Gᶜ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - sdeg G := by
  unfold sdeg
  simp_rw [dg_compl]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp; ring

lemma aq_eq (G : SimpleGraph V) (x y : V → ℝ) : aq G x y = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
  rw [SimpleGraph.dotProduct_mulVec_adjMatrix]; rfl

lemma aq_compl (G : SimpleGraph V) (x y : V → ℝ) :
    aq Gᶜ x y = (x ⬝ᵥ 1) * (y ⬝ᵥ 1) - x ⬝ᵥ y - aq G x y := by
  have rhs : (x ⬝ᵥ 1) * (y ⬝ᵥ 1) - x ⬝ᵥ y - aq G x y = ∑ i, ∑ j,
      (x i * y j - (if i = j then x i * y j else 0) - (if G.Adj i j then x i * y j else 0)) := by
    simp only [Finset.sum_sub_distrib]
    unfold aq
    simp [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [rhs]
  unfold aq
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases ha : G.Adj i j
    · have : ¬ Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha]
      simp [this, hij, ha]
    · have : Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha, hij]
      simp [this, hij, ha]

lemma aq_add_left (G : SimpleGraph V) (x y z : V → ℝ) : aq G (x + y) z = aq G x z + aq G y z := by
  simp only [aq_eq, add_dotProduct]
lemma aq_smul_left (G : SimpleGraph V) (c : ℝ) (x z : V → ℝ) : aq G (c • x) z = c * aq G x z := by
  simp only [aq_eq, smul_dotProduct, smul_eq_mul]
lemma aq_add_right (G : SimpleGraph V) (x y z : V → ℝ) : aq G z (x + y) = aq G z x + aq G z y := by
  simp only [aq_eq, Matrix.mulVec_add, dotProduct_add]
lemma aq_smul_right (G : SimpleGraph V) (c : ℝ) (x z : V → ℝ) : aq G z (c • x) = c * aq G z x := by
  simp only [aq_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
lemma aq_sub_left (G : SimpleGraph V) (x y z : V → ℝ) : aq G (x - y) z = aq G x z - aq G y z := by
  simp only [aq_eq, sub_dotProduct]
lemma aq_sub_right (G : SimpleGraph V) (x y z : V → ℝ) : aq G z (x - y) = aq G z x - aq G z y := by
  simp only [aq_eq, Matrix.mulVec_sub, dotProduct_sub]

lemma aq_single_single (G : SimpleGraph V) (i : V) :
    aq G (Pi.single i 1) (Pi.single i 1) = 0 := by
  rw [aq_eq]
  simp [SimpleGraph.adjMatrix_apply]

/-- The row of the adjacency matrix. -/
noncomputable def rowv (G : SimpleGraph V) (i : V) : V → ℝ := fun j => if G.Adj i j then 1 else 0

lemma aq_single_right (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    aq G x (Pi.single i 1) = x ⬝ᵥ rowv G i := by
  rw [aq_eq]
  simp only [dotProduct, rowv]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mulVec_single_one]
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-! ### The projection -/

/-- Orthogonal projection onto `span {1, g}ᗮ` (for centered `g`). -/
noncomputable def Pr (g x : V → ℝ) : V → ℝ :=
  x - ((x ⬝ᵥ 1) / (Fintype.card V : ℝ)) • (1 : V → ℝ) - ((x ⬝ᵥ g) / (g ⬝ᵥ g)) • g

section Proj

variable (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
include hg hn

omit hg hn in
lemma one_dot_one : (1 : V → ℝ) ⬝ᵥ 1 = (Fintype.card V : ℝ) := by
  simp [dotProduct]

lemma Pr_dot_one (x : V → ℝ) : Pr g x ⬝ᵥ 1 = 0 := by
  unfold Pr
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hg, one_dot_one (V := V)]
  field_simp; ring

lemma Pr_dot_g (x : V → ℝ) : Pr g x ⬝ᵥ g = 0 := by
  unfold Pr
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm 1 g, hg]
  by_cases hgg : g ⬝ᵥ g = 0
  · have : g = 0 := dotProduct_self_eq_zero.mp hgg
    subst this; simp
  · field_simp; ring

omit hg hn in
lemma Pr_dot (x y : V → ℝ) :
    Pr g x ⬝ᵥ y = x ⬝ᵥ y - (x ⬝ᵥ 1) * (y ⬝ᵥ 1) / (Fintype.card V : ℝ)
      - (x ⬝ᵥ g) * (y ⬝ᵥ g) / (g ⬝ᵥ g) := by
  unfold Pr
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm 1 y, dotProduct_comm g y]
  ring

lemma Pr_dot_Pr (x y : V → ℝ) : Pr g x ⬝ᵥ Pr g y = Pr g x ⬝ᵥ y := by
  have e : Pr g y = y - ((y ⬝ᵥ 1) / (Fintype.card V : ℝ)) • (1 : V → ℝ)
      - ((y ⬝ᵥ g) / (g ⬝ᵥ g)) • g := rfl
  rw [e]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, Pr_dot_one g hg hn, Pr_dot_g g hg hn]
  ring

omit hg hn in
lemma Pr_sub (x y : V → ℝ) : Pr g (x - y) = Pr g x - Pr g y := by
  unfold Pr
  simp only [sub_dotProduct]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hg hn in
lemma Pr_add (x y : V → ℝ) : Pr g (x + y) = Pr g x + Pr g y := by
  unfold Pr
  simp only [add_dotProduct]
  funext k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit hg hn in
lemma Pr_smul (c : ℝ) (x : V → ℝ) : Pr g (c • x) = c • Pr g x := by
  unfold Pr
  simp only [smul_dotProduct, smul_eq_mul]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Pr_one : Pr g (1 : V → ℝ) = 0 := by
  unfold Pr
  rw [one_dot_one (V := V), dotProduct_comm, hg]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply]
  field_simp; ring

lemma Pr_g : Pr g g = 0 := by
  unfold Pr
  rw [hg]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hgg : g ⬝ᵥ g = 0
  · have : g = 0 := by
      have := dotProduct_self_eq_zero.mp hgg
      exact this
    simp [this]
  · field_simp; ring

lemma Pr_self_dot (x : V → ℝ) : Pr g x ⬝ᵥ Pr g x ≤ x ⬝ᵥ x := by
  rw [Pr_dot_Pr g hg hn, Pr_dot g]
  have h1 : 0 ≤ (x ⬝ᵥ 1) * (x ⬝ᵥ 1) / (Fintype.card V : ℝ) :=
    div_nonneg (mul_self_nonneg _) hn.le
  have h2 : 0 ≤ (x ⬝ᵥ g) * (x ⬝ᵥ g) / (g ⬝ᵥ g) := by
    apply div_nonneg (mul_self_nonneg _)
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  linarith

end Proj

lemma Pr_neg (g x : V → ℝ) : Pr (-g) x = Pr g x := by
  unfold Pr
  simp only [dotProduct_neg, neg_dotProduct, neg_neg]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  by_cases hgg : g ⬝ᵥ g = 0
  · rw [hgg]; simp
  · field_simp

/-! ### Degree data -/

/-- Centered degree vector. -/
noncomputable def gvec (G : SimpleGraph V) : V → ℝ :=
  fun i => dg G i - sdeg G / (Fintype.card V : ℝ)

lemma gvec_dot_one (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) :
    gvec G ⬝ᵥ 1 = 0 := by
  simp only [gvec, dotProduct, Pi.one_apply, mul_one]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold sdeg; field_simp; ring

lemma gvec_compl (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) :
    gvec Gᶜ = -gvec G := by
  funext i
  simp only [gvec, Pi.neg_apply, dg_compl, sdeg_compl]
  field_simp; ring

lemma dg_eq_gvec (G : SimpleGraph V) (_hn : (0:ℝ) < Fintype.card V) :
    dg G = gvec G + (sdeg G / (Fintype.card V : ℝ)) • (1 : V → ℝ) := by
  funext i; simp [gvec]

lemma Pr_dg (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) : Pr (gvec G) (dg G) = 0 := by
  have hg := gvec_dot_one G hn
  rw [dg_eq_gvec G hn, Pr_add _, Pr_smul _, Pr_one _ hg hn, Pr_g _ hg hn]
  simp

lemma Pr_dot_dg (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (x : V → ℝ) :
    Pr (gvec G) x ⬝ᵥ dg G = 0 := by
  have hg := gvec_dot_one G hn
  rw [dg_eq_gvec G hn, dotProduct_add, dotProduct_smul, Pr_dot_one _ hg hn, Pr_dot_g _ hg hn]
  simp

/-! ### Quadratic discriminant -/

lemma disc_le {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 0
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exfalso
    have hc' : 0 < -c := by linarith
    set t := √((a + 1) / (-c))
    have ht : t ^ 2 = (a + 1) / (-c) := Real.sq_sqrt (by positivity)
    have h1 := h t
    have h2 := h (-t)
    have hct : c * t ^ 2 = -(a + 1) := by
      rw [ht]; have : c ≠ 0 := by linarith
      field_simp
    nlinarith
  · subst hc
    by_contra hb
    push Not at hb
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0] at hb; simp at hb
    have h1 := h (-(a + 1) / (2 * b))
    have : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
      field_simp; ring
    linarith
  · have h1 := h (-b / c)
    have : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp; ring
    rw [this] at h1
    have : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hc] at this
    linarith

/-! ### The row bound -/

/-- Degree-corrected form `B_θ`. -/
noncomputable def Bf (G : SimpleGraph V) (θ : ℝ) (x y : V → ℝ) : ℝ :=
  θ * (∑ k, dg G k * x k * y k) + (1 - θ) * (x ⬝ᵥ dg G) * (y ⬝ᵥ dg G) / sdeg G - aq G x y

lemma Bf_nonneg (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hs : 0 < sdeg G) (y : V → ℝ) :
    0 ≤ Bf G (1 - lambda2 G) y y := by
  have h := adj_form_le G h2 hs y
  unfold Bf
  have e1 : y ⬝ᵥ dg G = ∑ i, dg G i * y i := by
    simp only [dotProduct]; apply Finset.sum_congr rfl; intro i _; ring
  rw [e1]
  have : (1 - (1 - lambda2 G)) * (∑ i, dg G i * y i) * (∑ i, dg G i * y i) / sdeg G =
      lambda2 G * (∑ i, dg G i * y i) ^ 2 / sdeg G := by ring
  rw [this]; linarith

lemma Bf_expand (G : SimpleGraph V) (θ : ℝ) (z e : V → ℝ) (t : ℝ) :
    Bf G θ (z + t • e) (z + t • e) =
      Bf G θ z z + 2 * Bf G θ z e * t + Bf G θ e e * t ^ 2 := by
  unfold Bf
  rw [aq_add_left, aq_add_right, aq_add_right, aq_smul_left, aq_smul_right, aq_smul_left,
    aq_smul_right, aq_comm G e z]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hs1 : ∑ k, dg G k * (z k + t * e k) * (z k + t * e k) =
      (∑ k, dg G k * z k * z k) + 2 * t * (∑ k, dg G k * z k * e k)
        + t ^ 2 * (∑ k, dg G k * e k * e k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hs1]
  ring

lemma Bf_cs (G : SimpleGraph V) (θ : ℝ) (hB : ∀ y, 0 ≤ Bf G θ y y) (z e : V → ℝ) :
    Bf G θ z e ^ 2 ≤ Bf G θ z z * Bf G θ e e := by
  apply disc_le
  intro t
  have := hB (z + t • e)
  rw [Bf_expand] at this
  linarith

/-- **Row bound (1)**, in squared form: for every vertex `i`,
`‖P a_i‖² ≤ 2 θ² d_i² + 2 L (θ d_i + d_i² / s)` with `L = 1 + (n - 1)(θ + β)`. -/
theorem row_bound (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V)
    (hs : 0 < sdeg G) (hsc : 0 < sdeg Gᶜ)
    (hθ : 0 ≤ 1 - lambda2 G) (hβ : 0 ≤ 1 - lambda2 Gᶜ) (i : V) :
    Pr (gvec G) (rowv G i) ⬝ᵥ Pr (gvec G) (rowv G i) ≤
      2 * (1 - lambda2 G) ^ 2 * dg G i ^ 2 +
      2 * (1 + ((Fintype.card V : ℝ) - 1) * ((1 - lambda2 G) + (1 - lambda2 Gᶜ))) *
        ((1 - lambda2 G) * dg G i + dg G i ^ 2 / sdeg G) := by
  set θ := 1 - lambda2 G
  set β := 1 - lambda2 Gᶜ
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : (0:ℝ) < n := by simp only [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  set g := gvec G
  have hg : g ⬝ᵥ 1 = 0 := gvec_dot_one G hn
  set di := dg G i
  set s := sdeg G
  set L := 1 + (n - 1) * (θ + β)
  set e : V → ℝ := Pi.single i 1
  set h : V → ℝ := (θ * di) • e + ((1 - θ) * di / s) • dg G - rowv G i
  set z := Pr g h
  have hB : ∀ y, 0 ≤ Bf G θ y y := Bf_nonneg G h2 hs
  have hBc : ∀ y, 0 ≤ Bf Gᶜ β y y := Bf_nonneg Gᶜ h2 hsc
  -- orthogonality of z
  have hz1 : z ⬝ᵥ 1 = 0 := Pr_dot_one g hg hn h
  have hzd : z ⬝ᵥ dg G = 0 := Pr_dot_dg G hn h
  have hzdc : z ⬝ᵥ dg Gᶜ = 0 := by
    have : dg Gᶜ = (n - 1) • (1 : V → ℝ) - dg G := by
      funext k; simp [dg_compl, n]
    rw [this, dotProduct_sub, dotProduct_smul, hz1, hzd]; simp
  -- B(z,z) ≤ L |z|²
  have hdz : ∀ (F : SimpleGraph V), (∑ k, dg F k * z k * z k) ≤ (n - 1) * (z ⬝ᵥ z) := by
    intro F
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have := dg_le F k
    have h0 : 0 ≤ z k * z k := mul_self_nonneg _
    calc dg F k * z k * z k = dg F k * (z k * z k) := by ring
      _ ≤ (n - 1) * (z k * z k) := mul_le_mul_of_nonneg_right this h0
  have hcomp := hBc z
  unfold Bf at hcomp
  rw [hzdc, aq_compl, hz1] at hcomp
  have hzz0 : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  simp only [mul_zero, zero_div, add_zero, zero_sub] at hcomp
  have hBzz : Bf G θ z z ≤ L * (z ⬝ᵥ z) := by
    unfold Bf
    rw [hzd]
    simp only [mul_zero, zero_div, add_zero]
    have h1 := hdz G
    have h2' := hdz Gᶜ
    have := mul_le_mul_of_nonneg_left h1 hθ
    have := mul_le_mul_of_nonneg_left h2' hβ
    simp only [L]
    nlinarith
  -- B(z,e) = |z|²
  have hBze : Bf G θ z e = z ⬝ᵥ z := by
    have hzh : z ⬝ᵥ z = z ⬝ᵥ h := Pr_dot_Pr g hg hn h h
    rw [hzh]
    unfold Bf
    simp only [e, h, aq_single_right, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_single, mul_one]
    rw [hzd]
    have hsum : ∑ k, dg G k * z k * (Pi.single i (1:ℝ) : V → ℝ) k = di * z i := by
      rw [Finset.sum_eq_single i]
      · simp [di]
      · intro k _ hk; simp [hk]
      · simp
    have hdi : (Pi.single i (1:ℝ) : V → ℝ) ⬝ᵥ dg G = di := by
      rw [single_dotProduct, one_mul]
    rw [hsum, hdi]
    ring
  have hBee : Bf G θ e e ≤ θ * di + di ^ 2 / s := by
    unfold Bf
    simp only [e, aq_single_single, single_dotProduct, one_mul]
    have hsum : ∑ k, dg G k * (Pi.single i (1:ℝ) : V → ℝ) k * (Pi.single i (1:ℝ) : V → ℝ) k
        = di := by
      rw [Finset.sum_eq_single i]
      · simp [di]
      · intro k _ hk; simp [hk]
      · simp
    rw [hsum]
    have : 0 ≤ θ * di * di / s :=
      div_nonneg (mul_nonneg (mul_nonneg hθ (dg_nonneg G i)) (dg_nonneg G i)) hs.le
    have e2 : (1 - θ) * di * di / s = di ^ 2 / s - θ * di * di / s := by ring
    linarith
  have hcs := Bf_cs G θ hB z e
  rw [hBze] at hcs
  have hBee0 : 0 ≤ Bf G θ e e := hB e
  have hL0 : 0 ≤ L := by
    simp only [L]
    have : (1:ℝ) ≤ n := by simp only [n]; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    nlinarith
  have hzz : z ⬝ᵥ z ≤ L * (θ * di + di ^ 2 / s) := by
    by_cases hz : z ⬝ᵥ z = 0
    · rw [hz]
      have : 0 ≤ θ * di + di ^ 2 / s :=
        add_nonneg (mul_nonneg hθ (dg_nonneg G i)) (div_nonneg (sq_nonneg _) hs.le)
      exact mul_nonneg hL0 this
    · have hzpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne hzz0 (Ne.symm hz)
      have h3 : (z ⬝ᵥ z) ^ 2 ≤ L * (z ⬝ᵥ z) * (θ * di + di ^ 2 / s) := by
        calc (z ⬝ᵥ z) ^ 2 ≤ Bf G θ z z * Bf G θ e e := hcs
          _ ≤ (L * (z ⬝ᵥ z)) * (θ * di + di ^ 2 / s) :=
            mul_le_mul hBzz hBee hBee0 (mul_nonneg hL0 hzz0)
      have : (z ⬝ᵥ z) * (z ⬝ᵥ z) ≤ (z ⬝ᵥ z) * (L * (θ * di + di ^ 2 / s)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hzpos
  -- P a_i = θ d_i P e_i - z
  have hrow : Pr g (rowv G i) = (θ * di) • Pr g e - z := by
    have : rowv G i = (θ * di) • e + ((1 - θ) * di / s) • dg G - h := by
      simp only [h]; abel
    rw [this, Pr_sub g, Pr_add g, Pr_smul g, Pr_smul g, Pr_dg G hn]
    simp [z]
  have hee : Pr g e ⬝ᵥ Pr g e ≤ 1 := by
    have := Pr_self_dot g hg hn e
    simpa [e] using this
  rw [hrow]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm z (Pr g e)]
  have hpe0 : 0 ≤ Pr g e ⬝ᵥ Pr g e := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have hcross : 2 * (θ * di) * (Pr g e ⬝ᵥ z) ≥
      -((θ * di) ^ 2 * (Pr g e ⬝ᵥ Pr g e) + z ⬝ᵥ z) := by
    have : 0 ≤ ((θ * di) • Pr g e + z) ⬝ᵥ ((θ * di) • Pr g e + z) := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at this
    rw [dotProduct_comm z (Pr g e)] at this
    nlinarith
  have := mul_le_mul_of_nonneg_left hee (sq_nonneg (θ * di))
  nlinarith

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Parallel.lean =====
section
/-!
# Near-parallel centered rows

Centered vectors whose projections off `span {1, g}` are relatively small are nearly
parallel (they all lie close to the centered degree line).  Together with the row bound this
is the engine of both density regimes.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

lemma dot_self_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

lemma dot_cs (x y : V → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have e1 : x ⬝ᵥ x = ∑ i, x i ^ 2 := Finset.sum_congr rfl (fun i _ => (pow_two _).symm)
  have e2 : y ⬝ᵥ y = ∑ i, y i ^ 2 := Finset.sum_congr rfl (fun i _ => (pow_two _).symm)
  rw [e1, e2]; exact this

lemma sq_ge_of {W Z a b P : ℝ} (hP : 0 ≤ P) (hab : 0 ≤ a - b) (hb : 0 ≤ b)
    (hW : a ^ 2 * P ≤ W ^ 2) (hZ : Z ^ 2 ≤ b ^ 2 * P) : (a - b) ^ 2 * P ≤ (W + Z) ^ 2 := by
  set M := √P
  have hM : 0 ≤ M := Real.sqrt_nonneg P
  have hM2 : M ^ 2 = P := Real.sq_sqrt hP
  have ha : 0 ≤ a := by linarith
  have h1 : a * M ≤ |W| := by
    have : (a * M) ^ 2 ≤ W ^ 2 := by rw [mul_pow, hM2]; exact hW
    have := sq_le_sq.mp this
    rw [abs_of_nonneg (mul_nonneg ha hM)] at this; exact this
  have h2 : |Z| ≤ b * M := by
    have : Z ^ 2 ≤ (b * M) ^ 2 := by rw [mul_pow, hM2]; exact hZ
    have := sq_le_sq.mp this
    rw [abs_of_nonneg (mul_nonneg hb hM)] at this; exact this
  have h3 : (a - b) * M ≤ |W + Z| := by
    have := abs_add_le (W + Z) (-Z)
    simp only [add_neg_cancel_right, abs_neg] at this
    nlinarith
  have h4 : 0 ≤ (a - b) * M := mul_nonneg hab hM
  have := pow_le_pow_left₀ h4 h3 2
  rw [sq_abs, mul_pow, hM2] at this
  exact this

/-- **Near-parallel lemma.** -/
theorem near_parallel (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (x y : V → ℝ) (hx1 : x ⬝ᵥ 1 = 0) (hy1 : y ⬝ᵥ 1 = 0) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hx : Pr g x ⬝ᵥ Pr g x ≤ η * (x ⬝ᵥ x)) (hy : Pr g y ⬝ᵥ Pr g y ≤ η * (y ⬝ᵥ y)) :
    (1 - 2 * η) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) ≤ (x ⬝ᵥ y) ^ 2 := by
  set X := Pr g x ⬝ᵥ Pr g x
  set Y := Pr g y ⬝ᵥ Pr g y
  set Z := Pr g x ⬝ᵥ Pr g y
  set G2 := g ⬝ᵥ g
  set p := x ⬝ᵥ g
  set q := y ⬝ᵥ g
  have hxx : x ⬝ᵥ x = p * p / G2 + X := by
    have h1 := Pr_dot_Pr g hg hn x x
    have h2 := Pr_dot g x x
    rw [hx1] at h2
    simp only [X, p, G2]; rw [h1, h2]; ring
  have hyy : y ⬝ᵥ y = q * q / G2 + Y := by
    have h1 := Pr_dot_Pr g hg hn y y
    have h2 := Pr_dot g y y
    rw [hy1] at h2
    simp only [Y, q, G2]; rw [h1, h2]; ring
  have hxy : x ⬝ᵥ y = p * q / G2 + Z := by
    have h1 := Pr_dot_Pr g hg hn x y
    have h2 := Pr_dot g x y
    rw [hx1] at h2
    simp only [Z, p, q, G2]; rw [h1, h2]; ring
  have hG : 0 ≤ G2 := dot_self_nonneg g
  have hA : 0 ≤ p * p / G2 := div_nonneg (mul_self_nonneg _) hG
  have hB : 0 ≤ q * q / G2 := div_nonneg (mul_self_nonneg _) hG
  have hX0 : 0 ≤ X := dot_self_nonneg _
  have hY0 : 0 ≤ Y := dot_self_nonneg _
  have hW2 : (p * q / G2) ^ 2 = (p * p / G2) * (q * q / G2) := by ring
  have hZ2 : Z ^ 2 ≤ X * Y := dot_cs _ _
  have hxx0 : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have hyy0 : 0 ≤ y ⬝ᵥ y := dot_self_nonneg y
  have hA' : (1 - η) * (x ⬝ᵥ x) ≤ p * p / G2 := by rw [hxx] at hx ⊢; nlinarith
  have hB' : (1 - η) * (y ⬝ᵥ y) ≤ q * q / G2 := by rw [hyy] at hy ⊢; nlinarith
  have hW : (1 - η) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) ≤ (p * q / G2) ^ 2 := by
    rw [hW2]
    have h1 : 0 ≤ (1 - η) * (x ⬝ᵥ x) := by nlinarith
    have h2 : 0 ≤ (1 - η) * (y ⬝ᵥ y) := by nlinarith
    calc (1 - η) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = ((1 - η) * (x ⬝ᵥ x)) * ((1 - η) * (y ⬝ᵥ y)) := by
          ring
      _ ≤ (p * p / G2) * (q * q / G2) := mul_le_mul hA' hB' h2 hA
  have hZ : Z ^ 2 ≤ η ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
    calc Z ^ 2 ≤ X * Y := hZ2
      _ ≤ (η * (x ⬝ᵥ x)) * (η * (y ⬝ᵥ y)) := mul_le_mul hx hy hY0 (by positivity)
      _ = η ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by ring
  have := sq_ge_of (mul_nonneg hxx0 hyy0) (by linarith : 0 ≤ (1 - η) - η) hη0 hW hZ
  rw [hxy]
  have e : (1 - 2 * η) = (1 - η) - η := by ring
  rw [e]; exact this

/-! ### Rows and centered rows -/

omit [Fintype V] in
lemma rowv_zero_one (G : SimpleGraph V) (i j : V) :
    rowv G i j = 0 ∨ rowv G i j = 1 := by
  unfold rowv; split_ifs <;> simp

omit [Fintype V] in
lemma rowv_sq (G : SimpleGraph V) (i j : V) : rowv G i j * rowv G i j = rowv G i j := by
  rcases rowv_zero_one G i j with h | h <;> norm_num [h]

omit [Fintype V] in
lemma rowv_symm (G : SimpleGraph V) (i j : V) : rowv G i j = rowv G j i := by
  unfold rowv
  by_cases h : G.Adj i j
  · have h' : G.Adj j i := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj j i := fun h'' => h h''.symm
    simp [h, h']

omit [Fintype V] in
lemma rowv_self (G : SimpleGraph V) (i : V) : rowv G i i = 0 := by
  simp [rowv]

omit [Fintype V] in
lemma rowv_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ rowv G i j := by
  rcases rowv_zero_one G i j with h | h <;> norm_num [h]

omit [Fintype V] in
lemma rowv_le_one (G : SimpleGraph V) (i j : V) : rowv G i j ≤ 1 := by
  rcases rowv_zero_one G i j with h | h <;> norm_num [h]

lemma rowv_dot_one (G : SimpleGraph V) (i : V) : rowv G i ⬝ᵥ 1 = dg G i := by
  simp only [dotProduct, Pi.one_apply, mul_one, rowv, dg]
  rw [Finset.sum_boole]
  congr 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j; simp

lemma rowv_dot_self (G : SimpleGraph V) (i : V) : rowv G i ⬝ᵥ rowv G i = dg G i := by
  rw [← rowv_dot_one]
  simp only [dotProduct, rowv_sq, Pi.one_apply, mul_one]

lemma sum_rowv (G : SimpleGraph V) (i : V) : ∑ j, rowv G i j = dg G i := by
  have := rowv_dot_one G i
  simpa [dotProduct] using this

omit [Fintype V] in
lemma rowv_compl (G : SimpleGraph V) (i j : V) :
    rowv Gᶜ i j = (if i = j then 0 else 1) - rowv G i j := by
  unfold rowv
  by_cases hij : i = j
  · subst hij; simp
  · by_cases ha : G.Adj i j
    · have : ¬ Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha]
      simp [this, hij, ha]
    · have : Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha, hij]
      simp [this, hij, ha]

/-- Centered row. -/
noncomputable def cv (G : SimpleGraph V) (i : V) : V → ℝ :=
  rowv G i - (dg G i / (Fintype.card V : ℝ)) • (1 : V → ℝ)

lemma cv_dot_one (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (i : V) :
    cv G i ⬝ᵥ 1 = 0 := by
  unfold cv
  rw [sub_dotProduct, smul_dotProduct, rowv_dot_one, one_dot_one (V := V)]
  simp only [smul_eq_mul]; field_simp; ring

lemma cv_dot (G H : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (i j : V) :
    cv G i ⬝ᵥ cv H j = rowv G i ⬝ᵥ rowv H j - dg G i * dg H j / (Fintype.card V : ℝ) := by
  unfold cv
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    rowv_dot_one, one_dot_one (V := V)]
  rw [dotProduct_comm 1 (rowv H j), rowv_dot_one]
  field_simp; ring

lemma cv_dot_self (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (i : V) :
    cv G i ⬝ᵥ cv G i = dg G i * ((Fintype.card V : ℝ) - dg G i) / (Fintype.card V : ℝ) := by
  rw [cv_dot G G hn, rowv_dot_self]
  field_simp

lemma Pr_cv (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (G : SimpleGraph V) (i : V) : Pr g (cv G i) = Pr g (rowv G i) := by
  unfold cv
  rw [Pr_sub g, Pr_smul g, Pr_one g hg hn]; simp

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Setting.lean =====
section
/-!
# The hypothetical violating configuration

`Hyp G c iN` collects the hypotheses of the contradiction argument: both `G` and its
complement have no isolated vertices, `θ = 1 - λ₂(G) ≥ 0`, `β = 1 - λ₂(Gᶜ) ≥ 0`,
`(θ + β)² n ≤ c²`, `θ + β ≤ c²` and `1 / n ≤ iN`.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-- Hypotheses of the asymptotic contradiction argument. -/
structure Hyp (G : SimpleGraph V) (c iN : ℝ) : Prop where
  h2 : 2 ≤ Fintype.card V
  hdeg : ∀ i, 1 ≤ dg G i
  hdegc : ∀ i, 1 ≤ dg Gᶜ i
  hθ : 0 ≤ 1 - lambda2 G
  hβ : 0 ≤ 1 - lambda2 Gᶜ
  hγ : ((1 - lambda2 G) + (1 - lambda2 Gᶜ)) ^ 2 * (Fintype.card V : ℝ) ≤ c ^ 2
  hγc : (1 - lambda2 G) + (1 - lambda2 Gᶜ) ≤ c ^ 2
  hiN : 1 / (Fintype.card V : ℝ) ≤ iN

lemma Hyp.symm {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : Hyp Gᶜ c iN where
  h2 := h.h2
  hdeg := h.hdegc
  hdegc := by rw [compl_compl]; exact h.hdeg
  hθ := h.hβ
  hβ := by rw [compl_compl]; exact h.hθ
  hγ := by rw [compl_compl, add_comm]; exact h.hγ
  hγc := by rw [compl_compl, add_comm]; exact h.hγc
  hiN := h.hiN

lemma Hyp.hn {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : (0:ℝ) < Fintype.card V := by
  have := h.h2; exact_mod_cast (show 0 < Fintype.card V by omega)

lemma Hyp.hs {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : 0 < sdeg G := by
  obtain ⟨i⟩ : Nonempty V := by
    have := h.h2
    exact Fintype.card_pos_iff.mp (by omega)
  have := h.hdeg i
  exact sdeg_pos_of G (by linarith)

lemma Hyp.hsc {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) : 0 < sdeg Gᶜ := h.symm.hs

lemma Hyp.lam_ge {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) :
    1 - c ^ 2 ≤ lambda2 G := by
  have := h.hγc; have := h.hβ; linarith

/-- The row bound in the form used below: if `d_i n ≤ K s` then
`‖P a_i‖² ≤ d_i (6 c² + 2 K (iN + c²))`. -/
theorem Hyp.row_eps {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN) (K : ℝ) (hK : 0 ≤ K)
    (i : V) (hi : dg G i * (Fintype.card V : ℝ) ≤ K * sdeg G) :
    Pr (gvec G) (rowv G i) ⬝ᵥ Pr (gvec G) (rowv G i) ≤
      dg G i * (6 * c ^ 2 + 2 * K * (iN + c ^ 2)) := by
  have hrb := row_bound G h.h2 h.hs h.hsc h.hθ h.hβ i
  set θ := 1 - lambda2 G
  set β := 1 - lambda2 Gᶜ
  set n : ℝ := (Fintype.card V : ℝ)
  set d := dg G i
  set s := sdeg G
  set γ := θ + β
  have hn : 0 < n := h.hn
  have hs : 0 < s := h.hs
  have hθ := h.hθ
  have hβ := h.hβ
  have hγn : γ ^ 2 * n ≤ c ^ 2 := h.hγ
  have hγc : γ ≤ c ^ 2 := h.hγc
  have hθγ : θ ≤ γ := by simp only [γ]; linarith
  have hγ0 : 0 ≤ γ := by simp only [γ]; linarith
  have hd0 : 0 ≤ d := dg_nonneg G i
  have hdn : d ≤ n := by have := dg_le G i; simp only [d, n]; linarith
  have hiN : 1 / n ≤ iN := h.hiN
  -- term 1
  have t1 : 2 * θ ^ 2 * d ^ 2 ≤ d * (2 * c ^ 2) := by
    have a1 : θ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hθ hθγ 2
    have a2 : d ^ 2 ≤ n * d := by nlinarith
    have a3 : θ ^ 2 * d ^ 2 ≤ γ ^ 2 * (n * d) :=
      mul_le_mul a1 a2 (sq_nonneg d) (sq_nonneg γ)
    have a4 : γ ^ 2 * (n * d) = (γ ^ 2 * n) * d := by ring
    have a5 : (γ ^ 2 * n) * d ≤ c ^ 2 * d := mul_le_mul_of_nonneg_right hγn hd0
    nlinarith
  -- the factor L
  have hL : 1 + (n - 1) * (θ + β) ≤ 1 + n * γ := by
    have : (n - 1) * γ ≤ n * γ := by nlinarith
    simpa [γ] using this
  have hL0 : 0 ≤ 1 + (n - 1) * (θ + β) := by
    have : 0 ≤ n - 1 := by
      have : (1:ℝ) ≤ n := by
        have := h.h2; simp only [n]; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
      linarith
    have : 0 ≤ (n - 1) * (θ + β) := mul_nonneg this (by linarith)
    linarith
  -- term 2
  have hds : d ^ 2 / s ≤ d * (K / n) := by
    rw [div_le_iff₀ hs]
    have : d * (K / n) * s = d * (K * s) / n := by field_simp
    rw [this, le_div_iff₀ hn]
    nlinarith
  have hinner : θ * d + d ^ 2 / s ≤ γ * d + d * (K / n) := by
    have : θ * d ≤ γ * d := mul_le_mul_of_nonneg_right hθγ hd0
    linarith
  have hinner0 : 0 ≤ θ * d + d ^ 2 / s :=
    add_nonneg (mul_nonneg hθ hd0) (div_nonneg (sq_nonneg _) hs.le)
  have t2 : 2 * (1 + (n - 1) * (θ + β)) * (θ * d + d ^ 2 / s) ≤
      2 * (1 + n * γ) * (γ * d + d * (K / n)) := by
    have := mul_le_mul hL hinner hinner0 (by nlinarith)
    nlinarith
  have e2 : 2 * (1 + n * γ) * (γ * d + d * (K / n)) =
      d * (2 * γ + 2 * (γ ^ 2 * n) + 2 * K * (1 / n) + 2 * K * γ) := by
    field_simp; ring
  have t3 : 2 * γ + 2 * (γ ^ 2 * n) + 2 * K * (1 / n) + 2 * K * γ ≤
      4 * c ^ 2 + 2 * K * (iN + c ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hiN hK
    have h2 := mul_le_mul_of_nonneg_left hγc hK
    have e : 2 * K * (iN + c ^ 2) = 2 * (K * iN) + 2 * (K * c ^ 2) := by ring
    rw [e]
    have e' : 2 * K * (1 / n) + 2 * K * γ = 2 * (K * (1 / n)) + 2 * (K * γ) := by ring
    linarith
  have t4 := mul_le_mul_of_nonneg_left t3 hd0
  rw [e2] at t2
  have e3 : d * (6 * c ^ 2 + 2 * K * (iN + c ^ 2)) =
      d * (2 * c ^ 2) + d * (4 * c ^ 2 + 2 * K * (iN + c ^ 2)) := by ring
  rw [e3]
  linarith

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Sparse.lean =====
section
/-!
# One graph has vanishing density

If `s < n² / 10⁷` (the sparse regime), the neighbourhood `U` of a minimum-degree vertex is
almost entirely made of vertices of tiny complement degree, whose complement neighbourhoods
again concentrate on `U`.  This gives a sparse cut of the complement, contradicting
`λ₂(Gᶜ) ≥ 1 - c²`.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-! ### Generic helpers -/

lemma rel_err (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (F : SimpleGraph V) (i : V) (eps η ρ : ℝ) (_hρ0 : 0 ≤ ρ) (hη0 : 0 ≤ η)
    (hPr : Pr g (rowv F i) ⬝ᵥ Pr g (rowv F i) ≤ dg F i * eps)
    (hρ : ρ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - dg F i) (hηρ : eps ≤ η * ρ) :
    Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i) := by
  rw [Pr_cv g hg hn, cv_dot_self F hn]
  have hd := dg_nonneg F i
  have h1 : dg F i * ρ ≤ dg F i * ((Fintype.card V : ℝ) - dg F i) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hn]
    have := mul_le_mul_of_nonneg_left hρ hd
    linarith
  have h2 : dg F i * eps ≤ η * (dg F i * ρ) := by
    have := mul_le_mul_of_nonneg_left hηρ hd
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hη0
  linarith

lemma pair_bound (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (F H : SimpleGraph V) (i j : V) (η ρ ρ' : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ0' : 0 ≤ ρ')
    (h1 : Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i))
    (h2 : Pr g (cv H j) ⬝ᵥ Pr g (cv H j) ≤ η * (cv H j ⬝ᵥ cv H j))
    (hρ : ρ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - dg F i)
    (hρ' : ρ' * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - dg H j) :
    (1 - 2 * η) ^ 2 * ((ρ * dg F i) * (ρ' * dg H j)) ≤
      (rowv F i ⬝ᵥ rowv H j - dg F i * dg H j / (Fintype.card V : ℝ)) ^ 2 := by
  have hnp := near_parallel g hg hn (cv F i) (cv H j) (cv_dot_one F hn i) (cv_dot_one H hn j)
    η hη0 hη h1 h2
  rw [cv_dot F H hn] at hnp
  have hx : ρ * dg F i ≤ cv F i ⬝ᵥ cv F i := by
    rw [cv_dot_self F hn, le_div_iff₀ hn]
    have := mul_le_mul_of_nonneg_left hρ (dg_nonneg F i)
    linarith
  have hy : ρ' * dg H j ≤ cv H j ⬝ᵥ cv H j := by
    rw [cv_dot_self H hn, le_div_iff₀ hn]
    have := mul_le_mul_of_nonneg_left hρ' (dg_nonneg H j)
    linarith
  have hxy : (ρ * dg F i) * (ρ' * dg H j) ≤ (cv F i ⬝ᵥ cv F i) * (cv H j ⬝ᵥ cv H j) :=
    mul_le_mul hx hy (mul_nonneg hρ0' (dg_nonneg H j)) (le_trans (mul_nonneg hρ0 (dg_nonneg F i)) hx)
  have := mul_le_mul_of_nonneg_left hxy (sq_nonneg (1 - 2 * η))
  linarith

lemma rowv_dot_nonneg (F H : SimpleGraph V) (i j : V) : 0 ≤ rowv F i ⬝ᵥ rowv H j := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (rowv_nonneg F i k) (rowv_nonneg H j k))

lemma rowv_dot_le_left (F H : SimpleGraph V) (i j : V) : rowv F i ⬝ᵥ rowv H j ≤ dg F i := by
  rw [← sum_rowv]
  simp only [dotProduct]
  apply Finset.sum_le_sum; intro k _
  have := rowv_le_one H j k
  have := rowv_nonneg F i k
  nlinarith

lemma rowv_dot_le_right (F H : SimpleGraph V) (i j : V) : rowv F i ⬝ᵥ rowv H j ≤ dg H j := by
  rw [dotProduct_comm]; exact rowv_dot_le_left H F j i

lemma sum_rowv_dot (G : SimpleGraph V) (v : V) :
    ∑ i, rowv G i ⬝ᵥ rowv G v = ∑ j, rowv G v j * dg G j := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← sum_rowv G j, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [rowv_symm G i j]; ring

lemma rowv_eq_ite (G : SimpleGraph V) (v j : V) :
    rowv G v j = if j ∈ G.neighborFinset v then 1 else 0 := by
  simp [rowv, SimpleGraph.mem_neighborFinset]

lemma sum_rowv_mul (G : SimpleGraph V) (v : V) (f : V → ℝ) :
    ∑ j, rowv G v j * f j = ∑ j ∈ G.neighborFinset v, f j := by
  simp_rw [rowv_eq_ite, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma card_nbr (G : SimpleGraph V) (v : V) : ((G.neighborFinset v).card : ℝ) = dg G v := by
  simp [dg, SimpleGraph.card_neighborFinset_eq_degree]

lemma cut_eq (F : SimpleGraph V) (S : Finset V) :
    cut F S = ∑ i ∈ S, ∑ j, rowv F i j * (if j ∈ S then 0 else 1) := by
  unfold cut
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
      ∑ j, (if F.Adj i j ∧ i ∈ S ∧ j ∉ S then (1:ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_filter] at hi
    apply Finset.sum_eq_zero; intro j _
    simp [hi.2]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j _
  unfold rowv
  by_cases ha : F.Adj i j <;> by_cases hj : j ∈ S <;> simp [ha, hj, hi]

lemma sq_le_imp {m k q : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hq : 0 ≤ q) (h : (k * q) ^ 2 ≤ m ^ 2) :
    k * q ≤ m := by
  by_contra hc
  push Not at hc
  have h0 : 0 ≤ k * q := mul_nonneg hk hq
  nlinarith

lemma le_of_sq_le_sq' {m b : ℝ} (hb : 0 ≤ b) (h : m ^ 2 ≤ b ^ 2) : m ≤ b := by
  by_contra hc
  push Not at hc
  nlinarith

lemma sign_lemma {m B P κ ε : ℝ} (hm : 0 ≤ m) (hB : 0 ≤ B) (hP : 0 ≤ P) (hεκ : ε < κ)
    (h1 : κ * P ≤ (m - B) ^ 2) (h2 : B ^ 2 ≤ ε * P) : κ * P ≤ m ^ 2 := by
  rcases le_or_gt B m with hbm | hbm
  · have : (m - B) ^ 2 ≤ m ^ 2 := by nlinarith
    linarith
  · have : (m - B) ^ 2 ≤ B ^ 2 := by nlinarith
    rcases hP.lt_or_eq with hp | hp
    · nlinarith [mul_pos (sub_pos.2 hεκ) hp]
    · rw [← hp, mul_zero]; positivity

lemma lower_lemma {m d e κ κ' : ℝ} (hm : 0 ≤ m) (_hκ' : 0 ≤ κ') (hκ : κ' ^ 2 ≤ κ) (he : 0 ≤ e)
    (hde : e ≤ d) (h : κ * (d * e) ≤ m ^ 2) : κ' * e ≤ m := by
  have h1 : e * e ≤ d * e := mul_le_mul_of_nonneg_right hde he
  have h2 : κ' ^ 2 * (e * e) ≤ κ * (d * e) := by
    have : 0 ≤ e * e := mul_nonneg he he
    have : κ' ^ 2 * (e * e) ≤ κ * (e * e) := mul_le_mul_of_nonneg_right hκ this
    have : κ * (e * e) ≤ κ * (d * e) :=
      mul_le_mul_of_nonneg_left h1 (le_trans (sq_nonneg _) hκ)
    linarith
  have h3 : (κ' * e) ^ 2 ≤ m ^ 2 := by
    have : (κ' * e) ^ 2 = κ' ^ 2 * (e * e) := by ring
    linarith
  by_contra hc
  push Not at hc
  nlinarith

lemma ratio_lemma {m d e κ : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (he : 0 < e) (hmd : m ≤ d)
    (hme : m ≤ e) (hκ : 0 ≤ κ) (h : κ * (d * e) ≤ m ^ 2) :
    κ * e ≤ d ∧ κ * d ≤ e ∧ κ * d ≤ m := by
  have hA : κ * e ≤ d := by
    have : m ^ 2 ≤ d * d := by rw [pow_two]; exact mul_le_mul hmd hmd hm hd.le
    have : d * (κ * e) ≤ d * d := by linarith
    exact le_of_mul_le_mul_left this hd
  have hB : κ * d ≤ e := by
    have : m ^ 2 ≤ e * e := by rw [pow_two]; exact mul_le_mul hme hme hm he.le
    have : e * (κ * d) ≤ e * e := by linarith
    exact le_of_mul_le_mul_left this he
  refine ⟨hA, hB, ?_⟩
  have h1 : (κ * d) ^ 2 ≤ κ * (d * e) := by
    have : (κ * d) * (κ * d) ≤ (κ * d) * e :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hκ hd.le)
    nlinarith
  have h3 : (κ * d) ^ 2 ≤ m ^ 2 := le_trans h1 h
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hκ hd.le]

/-! ### The sparse regime -/

set_option maxHeartbeats 4000000 in
theorem sparse_false {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN)
    (heps : 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) ≤ 1 / 10 ^ 5) (_hc : c ^ 2 ≤ 1 / 2)
    (hsp : sdeg G < (Fintype.card V : ℝ) ^ 2 / 10 ^ 7) : False := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := h.hn
  set s := sdeg G
  set sc := sdeg Gᶜ
  have hs : 0 < s := h.hs
  have hsc_eq : sc = n * (n - 1) - s := sdeg_compl G
  set eps := 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) with heps_def
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hiN0 : 0 ≤ iN := le_trans (by positivity) h.hiN
  have heps0 : 0 ≤ eps := by positivity
  have hnbig : 10 ^ 12 ≤ n := by
    have h1 : 1 / n ≤ iN := h.hiN
    have h2 : iN ≤ 1 / 10 ^ 12 := by nlinarith
    have h3 : 1 / n ≤ 1 / 10 ^ 12 := le_trans h1 h2
    rw [div_le_div_iff₀ hn (by norm_num)] at h3
    linarith
  have hsc_big : n ^ 2 / 2 ≤ sc := by rw [hsc_eq]; nlinarith
  have hsc_pos : 0 < sc := by nlinarith
  set g := gvec G with hg_def
  have hg : g ⬝ᵥ 1 = 0 := gvec_dot_one G hn
  have hPrc : ∀ x, Pr (gvec Gᶜ) x = Pr g x := by
    intro x; rw [gvec_compl G hn, Pr_neg]
  -- row errors
  have rowG : ∀ i (K : ℝ), 0 ≤ K → K ≤ 10 ^ 7 → dg G i * n ≤ K * s →
      Pr g (rowv G i) ⬝ᵥ Pr g (rowv G i) ≤ dg G i * eps := by
    intro i K hK0 hK hi
    have h1 := h.row_eps K hK0 i hi
    have h2 : 6 * c ^ 2 + 2 * K * (iN + c ^ 2) ≤ eps := by
      have : K * (iN + c ^ 2) ≤ 10 ^ 7 * (iN + c ^ 2) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      simp only [heps_def]; nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (dg_nonneg G i))
  have rowGc : ∀ i, Pr g (rowv Gᶜ i) ⬝ᵥ Pr g (rowv Gᶜ i) ≤ dg Gᶜ i * eps := by
    intro i
    have hi : dg Gᶜ i * n ≤ 2 * sc := by
      have := dg_le Gᶜ i
      have : dg Gᶜ i * n ≤ n * n := by
        apply mul_le_mul_of_nonneg_right _ hn.le; linarith
      nlinarith
    have h1 := h.symm.row_eps 2 (by norm_num) i hi
    rw [hPrc] at h1
    have h2 : 6 * c ^ 2 + 2 * 2 * (iN + c ^ 2) ≤ eps := by
      simp only [heps_def]; nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (dg_nonneg Gᶜ i))
  set η := 2 * eps with hη_def
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 := by simp only [hη_def]; linarith
  have hκ : (9999 / 10000 : ℝ) ≤ (1 - 2 * η) ^ 2 := by
    have : η ≤ 2 / 10 ^ 5 := by simp only [hη_def]; linarith
    nlinarith
  -- minimum degree vertex
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ (dg G)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by have := h.h2; omega)))
  set δ := dg G v0 with hδ_def
  have hδ1 : 1 ≤ δ := h.hdeg v0
  have hδmu : δ * n ≤ s := by
    have : ∑ _i : V, δ ≤ ∑ i, dg G i := Finset.sum_le_sum (fun i _ => hv0 i (Finset.mem_univ i))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    simp only [s, sdeg]; linarith
  set μ := s / n with hμ_def
  have hμ : s = μ * n := by simp only [hμ_def]; field_simp
  have hμsmall : μ < n / 10 ^ 7 := by
    rw [hμ_def, div_lt_iff₀ hn]; nlinarith
  -- typical vertices
  set T := Finset.univ.filter (fun i => dg G i ≤ 10 ^ 4 * μ) with hT_def
  set Tc := Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ) with hTc_def
  have hTc : (Tc.card : ℝ) * (10 ^ 4 * μ)
      ≤ s := by
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ), (10 ^ 4 * μ)
        ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ), dg G i := by
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mem_filter] at hi; linarith [hi.2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ), dg G i ≤ s := by
      simp only [s, sdeg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => dg_nonneg G i)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hμpos : 0 < μ := by rw [hμ_def]; positivity
  have hTcard : n - n / 10 ^ 4 ≤ (T.card : ℝ) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => dg G i ≤ 10 ^ 4 * μ)
    have hsplit' : (T.card : ℝ) + (Tc.card : ℝ)
        = n := by
      simp only [T, Tc, hn_def]; exact_mod_cast hsplit
    have : (Tc.card : ℝ) ≤ n / 10 ^ 4 := by
      rw [le_div_iff₀ (by norm_num)]
      have h1 := hTc
      rw [hμ] at h1
      have h2 : ((Tc.card : ℝ) * 10 ^ 4) * μ
          ≤ n * μ := by linarith
      exact le_of_mul_le_mul_right h2 hμpos
    linarith
  -- properties of typical vertices
  have htyp_small : ∀ i ∈ T, dg G i ≤ n / 1000 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have := hi.2; nlinarith
  have hv0T : v0 ∈ T := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have : δ ≤ μ := by rw [hμ_def, le_div_iff₀ hn]; linarith
    show δ ≤ 10 ^ 4 * μ
    nlinarith
  have hrelT : ∀ i ∈ T, Pr g (cv G i) ⬝ᵥ Pr g (cv G i) ≤ η * (cv G i ⬝ᵥ cv G i) := by
    intro i hi
    apply rel_err g hg hn G i eps η (999 / 1000) (by norm_num) hη0
    · apply rowG i (10 ^ 4) (by norm_num) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 hn.le
      rw [hμ]
      linarith
    · have := htyp_small i hi; linarith
    · simp only [hη_def]; linarith
  -- Step S1
  set U := G.neighborFinset v0 with hU_def
  have hS1 : ∀ i ∈ T, (499 / 500) * δ ≤ rowv G i ⬝ᵥ rowv G v0 := by
    intro i hi
    have hb := pair_bound g hg hn G G i v0 η (999/1000) (999/1000) hη0 hη1 (by norm_num)
      (by norm_num) (hrelT i hi) (hrelT v0 hv0T) (by have := htyp_small i hi; linarith)
      (by have := htyp_small v0 hv0T; linarith)
    set m := rowv G i ⬝ᵥ rowv G v0
    set d := dg G i
    have hd1 : 1 ≤ d := h.hdeg i
    have hdδ : δ ≤ d := hv0 i (Finset.mem_univ i)
    have hm0 : 0 ≤ m := rowv_dot_nonneg G G i v0
    have hdi := htyp_small i hi
    have hδs := htyp_small v0 hv0T
    have hlow : (9979 / 10000) * (d * δ) ≤ (m - d * δ / n) ^ 2 := by
      have e : ((999 / 1000) * d) * ((999 / 1000) * δ) = (998001 / 1000000) * (d * δ) := by ring
      rw [e] at hb
      have : (9999 / 10000) * ((998001 / 1000000) * (d * δ)) ≤
          (1 - 2 * η) ^ 2 * ((998001 / 1000000) * (d * δ)) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
      have : 0 ≤ d * δ := by positivity
      linarith
    have hBsmall : (d * δ / n) ^ 2 ≤ (1 / 10 ^ 6) * (d * δ) := by
      have e : (d * δ / n) ^ 2 = (d * δ) * ((d / n) * (δ / n)) := by field_simp
      rw [e]
      have h1 : d / n ≤ 1 / 1000 := by rw [div_le_iff₀ hn]; linarith
      have h2 : δ / n ≤ 1 / 1000 := by rw [div_le_iff₀ hn]; linarith
      have h3 : (d / n) * (δ / n) ≤ 1 / 10 ^ 6 := by
        have := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ d * δ)
      linarith
    have hm2 : (9979 / 10000) * (d * δ) ≤ m ^ 2 :=
      sign_lemma hm0 (by positivity) (by positivity) (by norm_num) hlow hBsmall
    exact lower_lemma hm0 (by norm_num) (by norm_num) (by linarith) hdδ hm2
  -- Step S2
  have hS2 : ∑ j, rowv G v0 j * dg Gᶜ j ≤ n * δ * (23 / 10000) := by
    have e1 : ∑ j, rowv G v0 j * dg Gᶜ j = (n - 1) * δ - ∑ i, rowv G i ⬝ᵥ rowv G v0 := by
      rw [sum_rowv_dot]
      simp_rw [dg_compl]
      have : ∀ j, rowv G v0 j * ((Fintype.card V : ℝ) - 1 - dg G j) =
          (n - 1) * rowv G v0 j - rowv G v0 j * dg G j := by intro j; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rowv]
    have e2 : ∑ i ∈ T, (499 / 500) * δ ≤ ∑ i, rowv G i ⬝ᵥ rowv G v0 := by
      calc ∑ i ∈ T, (499 / 500) * δ ≤ ∑ i ∈ T, rowv G i ⬝ᵥ rowv G v0 :=
            Finset.sum_le_sum hS1
        _ ≤ ∑ i, rowv G i ⬝ᵥ rowv G v0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => rowv_dot_nonneg G G i v0)
    simp only [Finset.sum_const, nsmul_eq_mul] at e2
    rw [e1]
    have : (n - n / 10 ^ 4) * ((499 / 500) * δ) ≤ (T.card : ℝ) * ((499 / 500) * δ) :=
      mul_le_mul_of_nonneg_right hTcard (by positivity)
    nlinarith
  -- Step S3
  set U0 := U.filter (fun u => dg Gᶜ u ≤ n / 20) with hU0_def
  set B := U.filter (fun u => ¬ dg Gᶜ u ≤ n / 20) with hB_def
  have hUcard : (U0.card : ℝ) + (B.card : ℝ) = δ := by
    have := Finset.card_filter_add_card_filter_not (s := U) (fun u => dg Gᶜ u ≤ n / 20)
    rw [hδ_def, ← card_nbr G v0]
    exact_mod_cast this
  have hBcard : (B.card : ℝ) ≤ δ * (46 / 1000) := by
    have h1 : ∑ j ∈ B, n / 20 ≤ ∑ j ∈ B, dg Gᶜ j := by
      apply Finset.sum_le_sum; intro j hj
      rw [Finset.mem_filter] at hj; linarith [hj.2]
    have h2 : ∑ j ∈ B, dg Gᶜ j ≤ ∑ j ∈ U, dg Gᶜ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => dg_nonneg Gᶜ j)
    rw [← sum_rowv_mul] at h2
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have : (B.card : ℝ) * (n / 20) ≤ n * δ * (23 / 10000) := by linarith
    have e : (B.card : ℝ) * (n / 20) = n * ((B.card : ℝ) / 20) := by ring
    rw [e] at this
    have := le_of_mul_le_mul_left (by linarith : n * ((B.card : ℝ) / 20) ≤ n * (δ * (23 / 10000)))
      hn
    linarith
  have hU0card : (1:ℝ) ≤ U0.card := by
    have : (0:ℝ) < U0.card := by linarith
    have : 0 < U0.card := by exact_mod_cast this
    exact_mod_cast this
  -- Step S4
  have hS4 : ∀ u ∈ U0, (237 / 250) * δ ≤ dg Gᶜ u ∧ (237 / 250) * dg Gᶜ u ≤ δ ∧
      (237 / 250) * dg Gᶜ u ≤ rowv Gᶜ u ⬝ᵥ rowv G v0 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hdc : dg Gᶜ u ≤ n / 20 := hu.2
    have hrel : Pr g (cv Gᶜ u) ⬝ᵥ Pr g (cv Gᶜ u) ≤ η * (cv Gᶜ u ⬝ᵥ cv Gᶜ u) := by
      apply rel_err g hg hn Gᶜ u eps η (19 / 20) (by norm_num) hη0 (rowGc u)
      · linarith
      · simp only [hη_def]; linarith
    have hb := pair_bound g hg hn Gᶜ G u v0 η (19/20) (999/1000) hη0 hη1 (by norm_num)
      (by norm_num) hrel (hrelT v0 hv0T) (by linarith)
      (by have := htyp_small v0 hv0T; linarith)
    set m := rowv Gᶜ u ⬝ᵥ rowv G v0
    set d := dg Gᶜ u
    have hd1 : 1 ≤ d := h.hdegc u
    have hm0 : 0 ≤ m := rowv_dot_nonneg Gᶜ G u v0
    have hmd : m ≤ d := rowv_dot_le_left Gᶜ G u v0
    have hmδ : m ≤ δ := rowv_dot_le_right Gᶜ G u v0
    have hδs := htyp_small v0 hv0T
    have hlow : (237 / 250) * (d * δ) ≤ (m - d * δ / n) ^ 2 := by
      have e : ((19 / 20) * d) * ((999 / 1000) * δ) = (18981 / 20000) * (d * δ) := by ring
      rw [e] at hb
      have : (9999 / 10000) * ((18981 / 20000) * (d * δ)) ≤
          (1 - 2 * η) ^ 2 * ((18981 / 20000) * (d * δ)) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
      have : 0 ≤ d * δ := by positivity
      linarith
    have hBsmall : (d * δ / n) ^ 2 ≤ (1 / 20000) * (d * δ) := by
      have e : (d * δ / n) ^ 2 = (d * δ) * ((d / n) * (δ / n)) := by field_simp
      rw [e]
      have h1 : d / n ≤ 1 / 20 := by rw [div_le_iff₀ hn]; linarith
      have h2 : δ / n ≤ 1 / 1000 := by rw [div_le_iff₀ hn]; linarith
      have h3 : (d / n) * (δ / n) ≤ 1 / 20000 := by
        have := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ d * δ)
      linarith
    have hm2 : (237 / 250) * (d * δ) ≤ m ^ 2 :=
      sign_lemma hm0 (by positivity) (by positivity) (by norm_num) hlow hBsmall
    exact ratio_lemma hm0 (by linarith) (by linarith) hmd hmδ (by norm_num) hm2
  -- Step S5: the cut
  have hcut_pt : ∀ u ∈ U0, ∑ j, rowv Gᶜ u j * (if j ∈ U0 then 0 else 1) ≤
      (103 / 1000) * dg Gᶜ u := by
    intro u hu
    obtain ⟨hA, hB', hC⟩ := hS4 u hu
    have hpt : ∀ j, rowv Gᶜ u j * (if j ∈ U0 then 0 else 1) ≤
        rowv Gᶜ u j * (1 - rowv G v0 j) + (if j ∈ B then 1 else 0) := by
      intro j
      have h0 := rowv_nonneg Gᶜ u j
      have h1 := rowv_le_one Gᶜ u j
      have hr : rowv G v0 j = if j ∈ U then 1 else 0 := rowv_eq_ite G v0 j
      rw [hr]
      by_cases hjU : j ∈ U
      · by_cases hj0 : j ∈ U0
        · have hjB : j ∉ B := by
            rw [Finset.mem_filter] at hj0 ⊢; push Not; intro _; exact hj0.2
          simp only [hjU, hj0, hjB, ↓reduceIte]
          norm_num
        · have hjB : j ∈ B := by
            rw [Finset.mem_filter] at hj0 ⊢; push Not at hj0
            exact ⟨hjU, not_le.mpr (hj0 hjU)⟩
          simp only [hjU, hj0, hjB, ↓reduceIte]
          norm_num
          exact h1
      · have hj0 : j ∉ U0 := fun h' => hjU (Finset.mem_of_mem_filter _ h')
        have hjB : j ∉ B := fun h' => hjU (Finset.mem_of_mem_filter _ h')
        simp only [hjU, hj0, hjB, ↓reduceIte]
        norm_num
    calc ∑ j, rowv Gᶜ u j * (if j ∈ U0 then 0 else 1)
        ≤ ∑ j, (rowv Gᶜ u j * (1 - rowv G v0 j) + (if j ∈ B then 1 else 0)) :=
          Finset.sum_le_sum (fun j _ => hpt j)
      _ = (dg Gᶜ u - rowv Gᶜ u ⬝ᵥ rowv G v0) + B.card := by
          rw [Finset.sum_add_distrib]
          congr 1
          · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_rowv]
            rfl
          · simp
      _ ≤ (103 / 1000) * dg Gᶜ u := by
          have : (B.card : ℝ) ≤ dg Gᶜ u * (250 / 237) * (46 / 1000) := by
            have : δ ≤ dg Gᶜ u * (250 / 237) := by linarith
            linarith
          linarith
  have hcut : cut Gᶜ U0 ≤ (103 / 1000) * vol Gᶜ U0 := by
    rw [cut_eq, vol, Finset.mul_sum]
    exact Finset.sum_le_sum hcut_pt
  have hvol_pos : 0 < vol Gᶜ U0 := by
    obtain ⟨u, hu⟩ : U0.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast (lt_of_lt_of_le zero_lt_one hU0card)
    unfold vol
    have : dg Gᶜ u ≤ ∑ i ∈ U0, dg Gᶜ i :=
      Finset.single_le_sum (fun i _ => dg_nonneg Gᶜ i) hu
    have := h.hdegc u
    linarith
  have hvol_small : vol Gᶜ U0 ≤ n ^ 2 / 10 ^ 13 := by
    unfold vol
    have h1 : ∑ i ∈ U0, dg Gᶜ i ≤ ∑ i ∈ U0, δ * (250 / 237) := by
      apply Finset.sum_le_sum; intro u hu
      have := (hS4 u hu).2.1; linarith
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hU0le : (U0.card : ℝ) ≤ δ := by
      have : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
      linarith
    have hδle : δ ≤ n / 10 ^ 7 := by
      have : δ ≤ μ := by rw [hμ_def, le_div_iff₀ hn]; linarith
      linarith
    have : (U0.card : ℝ) * (δ * (250 / 237)) ≤ δ * (δ * (250 / 237)) :=
      mul_le_mul_of_nonneg_right hU0le (by positivity)
    have : δ * δ ≤ (n / 10 ^ 7) * (n / 10 ^ 7) := mul_le_mul hδle hδle (by positivity) (by positivity)
    nlinarith
  have hvolc : vol Gᶜ U0 ≤ vol Gᶜ U0ᶜ := by
    have := vol_add_compl Gᶜ U0
    nlinarith
  have hvolc_pos : 0 < vol Gᶜ U0ᶜ := by linarith
  have hlam := lambda2_le_cut Gᶜ h.h2 U0 hvol_pos hvolc_pos
  have hlamlow := h.symm.lam_ge
  have hfrac : cut Gᶜ U0 * (1 / vol Gᶜ U0 + 1 / vol Gᶜ U0ᶜ) ≤ 2 * (103 / 1000) := by
    have h1 : 1 / vol Gᶜ U0ᶜ ≤ 1 / vol Gᶜ U0 := one_div_le_one_div_of_le hvol_pos hvolc
    have h2 : cut Gᶜ U0 * (1 / vol Gᶜ U0 + 1 / vol Gᶜ U0ᶜ) ≤ cut Gᶜ U0 * (2 / vol Gᶜ U0) := by
      apply mul_le_mul_of_nonneg_left _ (cut_nonneg _ _)
      have : 2 / vol Gᶜ U0 = 1 / vol Gᶜ U0 + 1 / vol Gᶜ U0 := by ring
      linarith
    have h3 : cut Gᶜ U0 * (2 / vol Gᶜ U0) ≤ 2 * (103 / 1000) := by
      rw [mul_div_assoc', div_le_iff₀ hvol_pos]; nlinarith
    linarith
  linarith

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/DenseAux.lean =====
section
/-!
# Auxiliary lemmas for the dense regime
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-- Every row has small projection error once the graph has positive density. -/
lemma all_rows {F : SimpleGraph V} {c iN : ℝ} (h : Hyp F c iN)
    (hs : (Fintype.card V : ℝ) ^ 2 / 10 ^ 7 ≤ sdeg F) (i : V) :
    Pr (gvec F) (rowv F i) ⬝ᵥ Pr (gvec F) (rowv F i) ≤
      dg F i * (6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2)) := by
  apply h.row_eps (10 ^ 7) (by norm_num) i
  have hn := h.hn
  have h1 := dg_le F i
  have h2 : dg F i * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hn.le
  have h3 : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤ 10 ^ 7 * sdeg F := by
    have := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 10 ^ 7)
    have e : (10:ℝ) ^ 7 * ((Fintype.card V : ℝ) ^ 2 / 10 ^ 7) =
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by ring
    linarith
  linarith

lemma pair_bound2 (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (F H : SimpleGraph V) (i j : V) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (h1 : Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i))
    (h2 : Pr g (cv H j) ⬝ᵥ Pr g (cv H j) ≤ η * (cv H j ⬝ᵥ cv H j))
    (X Y : ℝ) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : X ≤ cv F i ⬝ᵥ cv F i)
    (hY : Y ≤ cv H j ⬝ᵥ cv H j) :
    (1 - 2 * η) ^ 2 * (X * Y) ≤
      (rowv F i ⬝ᵥ rowv H j - dg F i * dg H j / (Fintype.card V : ℝ)) ^ 2 := by
  have hnp := near_parallel g hg hn (cv F i) (cv H j) (cv_dot_one F hn i) (cv_dot_one H hn j)
    η hη0 hη h1 h2
  rw [cv_dot F H hn] at hnp
  have hxy : X * Y ≤ (cv F i ⬝ᵥ cv F i) * (cv H j ⬝ᵥ cv H j) :=
    mul_le_mul hX hY hY0 (le_trans hX0 hX)
  have := mul_le_mul_of_nonneg_left hxy (sq_nonneg (1 - 2 * η))
  linarith

lemma abs_row_le (F H : SimpleGraph V) (i j : V) (hn : (0:ℝ) < Fintype.card V) :
    (rowv F i ⬝ᵥ rowv H j - dg F i * dg H j / (Fintype.card V : ℝ)) ^ 2 ≤ dg F i ^ 2 := by
  have h1 := rowv_dot_nonneg F H i j
  have h2 := rowv_dot_le_left F H i j
  have hd := dg_nonneg F i
  have hd' := dg_nonneg H j
  have hB0 : 0 ≤ dg F i * dg H j / (Fintype.card V : ℝ) := by positivity
  have hB1 : dg F i * dg H j / (Fintype.card V : ℝ) ≤ dg F i := by
    rw [div_le_iff₀ hn]
    have := dg_le H j
    have : dg F i * dg H j ≤ dg F i * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    linarith
  set m := rowv F i ⬝ᵥ rowv H j
  set B := dg F i * dg H j / (Fintype.card V : ℝ)
  nlinarith

/-- Degrees bounded below: a vertex of tiny degree cannot have a row nearly parallel to that of
an intermediate vertex. -/
theorem deg_lower (F : SimpleGraph V) (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0)
    (hn : (0:ℝ) < Fintype.card V) (eps : ℝ) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 10 ^ 50)
    (hrow : ∀ i, Pr g (rowv F i) ⬝ᵥ Pr g (rowv F i) ≤ dg F i * eps)
    (hdeg : ∀ i, 1 ≤ dg F i) (i0 : V)
    (h0a : (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg F i0)
    (h0b : (Fintype.card V : ℝ) / 10 ^ 15 ≤ (Fintype.card V : ℝ) - dg F i0) (i : V) :
    (Fintype.card V : ℝ) / 10 ^ 16 ≤ dg F i := by
  set n : ℝ := (Fintype.card V : ℝ)
  by_contra hlt
  push Not at hlt
  set η := 10 ^ 16 * eps with hη_def
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 10 ^ 34 := by simp only [hη_def]; linarith
  have hrel0 : Pr g (cv F i0) ⬝ᵥ Pr g (cv F i0) ≤ η * (cv F i0 ⬝ᵥ cv F i0) :=
    rel_err g hg hn F i0 eps η (1 / 10 ^ 15) (by norm_num) hη0 (hrow i0)
      (by linarith) (by simp only [hη_def]; linarith)
  have hreli : Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i) :=
    rel_err g hg hn F i eps η (1 / 2) (by norm_num) hη0 (hrow i)
      (by linarith) (by simp only [hη_def]; linarith)
  set d := dg F i
  set d0 := dg F i0
  have hd1 : 1 ≤ d := hdeg i
  have hX : d / 2 ≤ cv F i ⬝ᵥ cv F i := by
    rw [cv_dot_self F hn, le_div_iff₀ hn]
    have : d * (n / 2) ≤ d * (n - d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hY : n / (2 * 10 ^ 15) ≤ cv F i0 ⬝ᵥ cv F i0 := by
    rw [cv_dot_self F hn, le_div_iff₀ hn]
    have : (d0 - n / 10 ^ 15) * ((n - d0) - n / 10 ^ 15) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hb := pair_bound2 g hg hn F F i i0 η hη0 (by linarith) hreli hrel0 (d / 2)
    (n / (2 * 10 ^ 15)) (by positivity) (by positivity) hX hY
  have hab := abs_row_le F F i i0 hn
  have hκ : (99 / 100 : ℝ) ≤ (1 - 2 * η) ^ 2 := by nlinarith
  have h1 : (99 / 100) * ((d / 2) * (n / (2 * 10 ^ 15))) ≤ d ^ 2 := by
    have := mul_le_mul_of_nonneg_right hκ
      (by positivity : (0:ℝ) ≤ (d / 2) * (n / (2 * 10 ^ 15)))
    linarith
  have h2 : d * ((99 / 100) * (n / (4 * 10 ^ 15))) ≤ d * d := by
    have e : (99 / 100) * ((d / 2) * (n / (2 * 10 ^ 15))) =
        d * ((99 / 100) * (n / (4 * 10 ^ 15))) := by ring
    rw [← e]; nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by linarith)
  have : n / 10 ^ 16 < (99 / 100) * (n / (4 * 10 ^ 15)) := by
    have : 0 < n := hn
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- The core Hamming inequality. -/
lemma ham_aux {P Q t K : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) (htP : t ≤ P) (ht0 : 0 ≤ t)
    (hK0 : 0 ≤ K) (h : K * (P * Q) ≤ t ^ 2) : K * Q ≤ t := by
  have h1 : t ^ 2 ≤ P ^ 2 := by nlinarith
  have h2 : P * (K * Q) ≤ P * P := by nlinarith
  have h3 : K * Q ≤ P := le_of_mul_le_mul_left h2 hP
  have h4 : (K * Q) ^ 2 ≤ t ^ 2 := by
    have : (K * Q) * (K * Q) ≤ (K * Q) * P :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hK0 (by linarith))
    nlinarith
  by_contra hc
  push Not at hc
  nlinarith

lemma ham_core {n a b m K : ℝ} (ha0 : 0 < a) (ha1 : a < n) (hb0 : 0 < b) (hb1 : b < n)
    (_hm0 : 0 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (ht : 0 ≤ n * m - a * b)
    (h : K * ((a * (n - b)) * (b * (n - a))) ≤ (n * m - a * b) ^ 2) :
    n * (a + b - 2 * m) ≤ 2 * (1 - K) * n ^ 2 := by
  set P := a * (n - b)
  set Q := b * (n - a)
  set t := n * m - a * b
  have hn : 0 < n := by linarith
  have hP : 0 < P := mul_pos ha0 (by linarith)
  have hQ : 0 < Q := mul_pos hb0 (by linarith)
  have htP : t ≤ P := by
    have : P - t = n * (a - m) := by simp only [P, t]; ring
    have : 0 ≤ n * (a - m) := mul_nonneg hn.le (by linarith)
    linarith
  have htQ : t ≤ Q := by
    have : Q - t = n * (b - m) := by simp only [Q, t]; ring
    have : 0 ≤ n * (b - m) := mul_nonneg hn.le (by linarith)
    linarith
  have hsum : n * (a + b - 2 * m) = P + Q - 2 * t := by simp only [P, Q, t]; ring
  have hPn : P ≤ n ^ 2 := by
    have : a * (n - b) ≤ n * n := mul_le_mul ha1.le (by linarith) (by linarith) hn.le
    simp only [P]; nlinarith
  have hQn : Q ≤ n ^ 2 := by
    have : b * (n - a) ≤ n * n := mul_le_mul hb1.le (by linarith) (by linarith) hn.le
    simp only [Q]; nlinarith
  rw [hsum]
  rcases le_total P Q with hPQ | hQP
  · have := ham_aux hP hPQ htP ht hK0 h
    have : (1 - K) * Q ≤ (1 - K) * n ^ 2 := mul_le_mul_of_nonneg_left hQn (by linarith)
    nlinarith
  · have h' : K * (Q * P) ≤ t ^ 2 := by rw [mul_comm Q P]; exact h
    have := ham_aux hQ hQP htQ ht hK0 h'
    have : (1 - K) * P ≤ (1 - K) * n ^ 2 := mul_le_mul_of_nonneg_left hPn (by linarith)
    nlinarith

lemma rowv_dot_compl_le (F H : SimpleGraph V) (i j : V) :
    dg F i - rowv F i ⬝ᵥ rowv H j ≤ (Fintype.card V : ℝ) - dg H j := by
  rw [← sum_rowv F i, ← sum_rowv H j]
  have : (Fintype.card V : ℝ) = ∑ _k : V, (1:ℝ) := by simp
  rw [this]
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro k _
  have := rowv_le_one F i k
  have := rowv_nonneg F i k
  have := rowv_le_one H j k
  nlinarith

/-- Hamming estimate for one vertex against the intermediate vertex `i0`. -/
theorem vertex_ham (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (G : SimpleGraph V) (i i0 : V) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hreli : Pr g (cv G i) ⬝ᵥ Pr g (cv G i) ≤ η * (cv G i ⬝ᵥ cv G i))
    (hrel0 : Pr g (cv G i0) ⬝ᵥ Pr g (cv G i0) ≤ η * (cv G i0 ⬝ᵥ cv G i0))
    (ha0 : 0 < dg G i0) (ha1 : dg G i0 < (Fintype.card V : ℝ))
    (hb0 : 0 < dg G i) (hb1 : dg G i < (Fintype.card V : ℝ)) :
    (0 ≤ (Fintype.card V : ℝ) * (rowv G i ⬝ᵥ rowv G i0) - dg G i0 * dg G i →
      dg G i0 + dg G i - 2 * (rowv G i ⬝ᵥ rowv G i0) ≤ 8 * η * (Fintype.card V : ℝ)) ∧
    ((Fintype.card V : ℝ) * (rowv G i ⬝ᵥ rowv G i0) - dg G i0 * dg G i < 0 →
      ((Fintype.card V : ℝ) - dg G i0) - dg G i + 2 * (rowv G i ⬝ᵥ rowv G i0) ≤
        8 * η * (Fintype.card V : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set a := dg G i0
  set b := dg G i
  set m := rowv G i ⬝ᵥ rowv G i0
  set K := (1 - 2 * η) ^ 2 with hK_def
  have hnp := near_parallel g hg hn (cv G i) (cv G i0) (cv_dot_one G hn i) (cv_dot_one G hn i0)
    η hη0 hη hreli hrel0
  rw [cv_dot_self G hn, cv_dot_self G hn, cv_dot G G hn] at hnp
  have key : K * ((a * (n - b)) * (b * (n - a))) ≤ (n * m - a * b) ^ 2 := by
    have e1 : (m - b * a / n) ^ 2 = (n * m - a * b) ^ 2 / n ^ 2 := by
      field_simp
    have e2 : b * (n - b) / n * (a * (n - a) / n) = (a * (n - b)) * (b * (n - a)) / n ^ 2 := by
      field_simp
    rw [e1, e2, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at hnp
    exact hnp
  have hK0 : 0 ≤ K := sq_nonneg _
  have hK1 : K ≤ 1 := by simp only [hK_def]; nlinarith
  have hKη : 2 * (1 - K) * n ^ 2 ≤ n * (8 * η * n) := by
    have : 1 - K ≤ 4 * η := by simp only [hK_def]; nlinarith
    nlinarith
  have hm0 : 0 ≤ m := rowv_dot_nonneg G G i i0
  have hma : m ≤ a := rowv_dot_le_right G G i i0
  have hmb : m ≤ b := rowv_dot_le_left G G i i0
  constructor
  · intro ht
    have := ham_core ha0 ha1 hb0 hb1 hm0 hma hmb hK0 hK1 ht key
    have h2 : n * (a + b - 2 * m) ≤ n * (8 * η * n) := le_trans this hKη
    exact le_of_mul_le_mul_left h2 hn
  · intro ht
    have hc := rowv_dot_compl_le G G i i0
    have key' : K * (((n - a) * (n - b)) * (b * (n - (n - a)))) ≤
        (n * (b - m) - (n - a) * b) ^ 2 := by
      have e1 : ((n - a) * (n - b)) * (b * (n - (n - a))) = (a * (n - b)) * (b * (n - a)) := by
        ring
      have e2 : (n * (b - m) - (n - a) * b) ^ 2 = (n * m - a * b) ^ 2 := by ring
      rw [e1, e2]; exact key
    have := ham_core (a := n - a) (b := b) (m := b - m) (n := n) (by linarith) (by linarith)
      hb0 hb1 (by linarith) (by linarith) (by linarith) hK0 hK1 (by nlinarith) key'
    have h2 : n * ((n - a) + b - 2 * (b - m)) ≤ n * (8 * η * n) := le_trans this hKη
    have := le_of_mul_le_mul_left h2 hn
    linarith

lemma ham_eq1 (F H : SimpleGraph V) (i k : V) :
    ∑ j, (rowv F i j - rowv H k j) ^ 2 = dg F i - 2 * (rowv F i ⬝ᵥ rowv H k) + dg H k := by
  have : ∀ j, (rowv F i j - rowv H k j) ^ 2 =
      rowv F i j - 2 * (rowv F i j * rowv H k j) + rowv H k j := by
    intro j
    have h1 := rowv_sq F i j
    have h2 := rowv_sq H k j
    nlinarith
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rowv, sum_rowv]
  rfl

lemma ham_eq2 (F H : SimpleGraph V) (i k : V) :
    ∑ j, (rowv F i j - (1 - rowv H k j)) ^ 2 =
      (Fintype.card V : ℝ) - dg F i - dg H k + 2 * (rowv F i ⬝ᵥ rowv H k) := by
  have : ∀ j, (rowv F i j - (1 - rowv H k j)) ^ 2 =
      1 - rowv F i j - rowv H k j + 2 * (rowv F i j * rowv H k j) := by
    intro j
    have h1 := rowv_sq F i j
    have h2 := rowv_sq H k j
    nlinarith
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_rowv, sum_rowv]
  simp [dotProduct]

/-- The cut test with volume lower bounds. -/
lemma lambda2_le_cut' (F : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (S : Finset V) (L C : ℝ)
    (hL : 0 < L) (hv1 : L ≤ vol F S) (hv2 : L ≤ vol F Sᶜ) (hC : cut F S ≤ C) :
    lambda2 F ≤ 2 * C / L := by
  have hlam := lambda2_le_cut F h2 S (by linarith) (by linarith)
  have h1 : 1 / vol F S ≤ 1 / L := one_div_le_one_div_of_le hL hv1
  have h2' : 1 / vol F Sᶜ ≤ 1 / L := one_div_le_one_div_of_le hL hv2
  have hc0 := cut_nonneg F S
  have h3 : cut F S * (1 / vol F S + 1 / vol F Sᶜ) ≤ cut F S * (2 / L) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : 2 / L = 1 / L + 1 / L := by ring
    linarith
  have h4 : cut F S * (2 / L) ≤ C * (2 / L) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  have e : C * (2 / L) = 2 * C / L := by ring
  linarith

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Dense.lean =====
section
/-!
# Both graphs have positive density

If `n² / 10⁷ ≤ s ≤ s̄`, every row is nearly parallel to the row of an intermediate vertex `i₀`,
so every neighbourhood is close in Hamming distance to `N(i₀)` or to its complement.  A
symmetry count then shows that `G` is close to two cliques or to a complete bipartite graph
on the sides `N(i₀)`, `N(i₀)ᶜ`, and the corresponding cut test contradicts
`λ₂ ≥ 1 - c²` in `G` or in `Gᶜ`.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-! ### An intermediate vertex -/

lemma sum_rowv_sub_le (G : SimpleGraph V) (b : V) (S : Finset V) :
    (S.card : ℝ) - 1 - dg Gᶜ b ≤ ∑ v ∈ S, rowv G b v := by
  have e : ∀ v, rowv G b v = (if b = v then 0 else 1) - rowv Gᶜ b v := by
    intro v; rw [rowv_compl]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ v ∈ S, rowv Gᶜ b v ≤ dg Gᶜ b := by
    rw [← sum_rowv Gᶜ b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => rowv_nonneg Gᶜ b v)
  have h2 : (S.card : ℝ) - 1 ≤ ∑ v ∈ S, (if b = v then (0:ℝ) else 1) := by
    have e2 : ∀ v, (if b = v then (0:ℝ) else 1) = 1 - (if b = v then 1 else 0) := by
      intro v; split_ifs <;> norm_num
    simp_rw [e2]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∑ v ∈ S, (if b = v then (1:ℝ) else 0) ≤ ∑ v, (if b = v then (1:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _ => by split_ifs <;> norm_num)
    have hu : ∑ v, (if b = v then (1:ℝ) else 0) = 1 := by simp
    linarith
  linarith

theorem exists_mid (G : SimpleGraph V) (hn100 : (100:ℝ) ≤ Fintype.card V)
    (hs : (Fintype.card V : ℝ) ^ 2 / 10 ^ 7 ≤ sdeg G) (hss : sdeg G ≤ sdeg Gᶜ) :
    ∃ i0, (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg G i0 ∧
      (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg Gᶜ i0 := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  by_contra hno
  push Not at hno
  set e := n / 10 ^ 15 with he_def
  have hn : 0 < n := by linarith
  have he0 : 0 < e := by positivity
  set Bs := Finset.univ.filter (fun i => e ≤ dg G i) with hBs_def
  set Ss := Finset.univ.filter (fun i => ¬ e ≤ dg G i) with hSs_def
  have hcard : (Bs.card : ℝ) + (Ss.card : ℝ) = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => e ≤ dg G i)
    simp only [Bs, Ss, hn_def]; exact_mod_cast this
  have hsplit : sdeg G = ∑ i ∈ Bs, dg G i + ∑ i ∈ Ss, dg G i := by
    unfold sdeg
    rw [Finset.sum_filter_add_sum_filter_not]
  have hSsum : ∑ i ∈ Ss, dg G i ≤ (Ss.card : ℝ) * e := by
    have : ∑ i ∈ Ss, dg G i ≤ ∑ i ∈ Ss, e := by
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mem_filter] at hi; push Not at hi; exact hi.2.le
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hBle : ∑ i ∈ Bs, dg G i ≤ (Bs.card : ℝ) * n := by
    have : ∑ i ∈ Bs, dg G i ≤ ∑ i ∈ Bs, n := by
      apply Finset.sum_le_sum; intro i _
      have := dg_le G i; linarith
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hBge : (Bs.card : ℝ) * (n - 1 - e) ≤ ∑ i ∈ Bs, dg G i := by
    have : ∑ i ∈ Bs, (n - 1 - e) ≤ ∑ i ∈ Bs, dg G i := by
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mem_filter] at hi
      have h1 := hno i hi.2
      have h2 := dg_compl G i
      linarith
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  have hhalf : sdeg G ≤ n * (n - 1) / 2 := by
    have := sdeg_compl G; linarith
  have hS0 : (0:ℝ) ≤ Ss.card := Nat.cast_nonneg _
  have hB0 : (0:ℝ) ≤ Bs.card := Nat.cast_nonneg _
  -- lower bound on the number of big vertices
  have hBlow : n / (2 * 10 ^ 7) ≤ (Bs.card : ℝ) := by
    have h1 : n ^ 2 / 10 ^ 7 ≤ (Ss.card : ℝ) * e + (Bs.card : ℝ) * n := by linarith
    have h2 : (Ss.card : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
    have h3 : n * (n / (2 * 10 ^ 7)) ≤ n * (Bs.card : ℝ) := by
      have : n * e = n ^ 2 / 10 ^ 15 := by rw [he_def]; ring
      nlinarith
    exact le_of_mul_le_mul_left h3 hn
  have hSnn : 0 ≤ ∑ i ∈ Ss, dg G i := Finset.sum_nonneg (fun i _ => dg_nonneg G i)
  -- upper bound on the number of big vertices
  have hBup : (Bs.card : ℝ) ≤ 3 * n / 5 := by
    by_contra hc
    push Not at hc
    have hpos : 0 < n - 1 - e := by rw [he_def]; nlinarith
    have h1 : 3 * n / 5 * (n - 1 - e) < (Bs.card : ℝ) * (n - 1 - e) :=
      mul_lt_mul_of_pos_right hc hpos
    have h2 : n * (n - 1) / 2 ≤ 3 * n / 5 * (n - 1 - e) := by rw [he_def]; nlinarith
    linarith
  -- cross count
  have hcross : ∑ b ∈ Bs, ((Ss.card : ℝ) - 1 - e) ≤ ∑ v ∈ Ss, dg G v := by
    calc ∑ b ∈ Bs, ((Ss.card : ℝ) - 1 - e) ≤ ∑ b ∈ Bs, ∑ v ∈ Ss, rowv G b v := by
          apply Finset.sum_le_sum; intro b hb
          have h1 := sum_rowv_sub_le G b Ss
          rw [Finset.mem_filter] at hb
          have h2 := hno b hb.2
          linarith
      _ = ∑ v ∈ Ss, ∑ b ∈ Bs, rowv G v b := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          apply Finset.sum_congr rfl; intro b _
          exact rowv_symm G b v
      _ ≤ ∑ v ∈ Ss, dg G v := by
          apply Finset.sum_le_sum; intro v _
          rw [← sum_rowv G v]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun b _ _ => rowv_nonneg G v b)
  simp only [Finset.sum_const, nsmul_eq_mul] at hcross
  have hSbig : n / 3 ≤ (Ss.card : ℝ) - 1 - e := by rw [he_def]; nlinarith
  have h1 : (n / (2 * 10 ^ 7)) * (n / 3) ≤ (Bs.card : ℝ) * ((Ss.card : ℝ) - 1 - e) :=
    mul_le_mul hBlow hSbig (by positivity) hB0
  have h2 : (Ss.card : ℝ) * e ≤ n * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
  have h3 : n * e < (n / (2 * 10 ^ 7)) * (n / 3) := by
    rw [he_def]; nlinarith
  linarith

/-! ### Counting and cuts -/

omit [Fintype V] in
lemma mismatch (G : SimpleGraph V) (i0 : V) (good : V → Prop) (i j : V)
    (h : ¬((good i ↔ G.Adj i0 i) ↔ (good j ↔ G.Adj i0 j))) :
    1 / 2 ≤ (rowv G i j - (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 +
      (rowv G j i - (if good j then rowv G i0 i else 1 - rowv G i0 i)) ^ 2 := by
  rw [rowv_symm G j i]
  have hr := rowv_zero_one G i j
  set r := rowv G i j
  have k1 : ∀ x : ℝ, 1 / 2 ≤ (x - 1) ^ 2 + (x - 0) ^ 2 := fun x => by nlinarith [sq_nonneg (2*x-1)]
  unfold rowv
  by_cases h1 : good i <;> by_cases h2 : good j <;> by_cases h3 : G.Adj i0 i <;>
    by_cases h4 : G.Adj i0 j <;> simp [h1, h2, h3, h4] at h ⊢ <;>
    rcases hr with hr | hr <;> rw [hr] <;> norm_num

lemma double_sum_le (f : V → V → ℝ) (hf : ∀ i j, 0 ≤ f i j) (A B : Finset V) :
    ∑ i ∈ A, ∑ j ∈ B, f i j ≤ ∑ i, ∑ j, f i j := by
  calc ∑ i ∈ A, ∑ j ∈ B, f i j ≤ ∑ i ∈ A, ∑ j, f i j := by
        apply Finset.sum_le_sum; intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => hf i j)
    _ ≤ ∑ i, ∑ j, f i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg (fun j _ => hf i j))

theorem count_bound (G : SimpleGraph V) (i0 : V) (good : V → Prop) (h : ℝ)
    (hham : ∀ i, ∑ j, (rowv G i j - (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 ≤ h) :
    ((Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i))).card : ℝ) *
      ((Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i))).card : ℝ) ≤
        4 * (Fintype.card V : ℝ) * h := by
  set Tp := Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i))
  set Tm := Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i))
  set f : V → V → ℝ := fun i j =>
    (rowv G i j - (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 with hf_def
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => sq_nonneg _
  have htot : ∑ i, ∑ j, f i j ≤ (Fintype.card V : ℝ) * h := by
    have : ∑ i, ∑ j, f i j ≤ ∑ _i : V, h := Finset.sum_le_sum (fun i _ => hham i)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h1 : ∑ i ∈ Tp, ∑ j ∈ Tm, (1 / 2 : ℝ) ≤ ∑ i ∈ Tp, ∑ j ∈ Tm, (f i j + f j i) := by
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro j hj
    rw [Finset.mem_filter] at hi hj
    apply mismatch G i0 good i j
    intro hc; exact hj.2 (hc.mp hi.2)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)] at h1
  rw [Finset.sum_add_distrib] at h1
  have h2 := double_sum_le f hf0 Tp Tm
  have h3 : ∑ i ∈ Tp, ∑ j ∈ Tm, f j i ≤ ∑ i, ∑ j, f i j := by
    rw [Finset.sum_comm]; exact double_sum_le f hf0 Tm Tp
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  nlinarith

lemma ind_eq (G : SimpleGraph V) (i0 j : V) :
    (if j ∈ G.neighborFinset i0 then (0:ℝ) else 1) = 1 - rowv G i0 j := by
  rw [rowv_eq_ite]; split_ifs <;> norm_num

lemma card_filter_real (p : V → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i, (if p i then (1:ℝ) else 0) := by
  rw [Finset.card_filter]; push_cast; rfl

theorem cut_boundG (G : SimpleGraph V) (i0 : V) (good : V → Prop) (h : ℝ) (hh : 0 ≤ h)
    (hham : ∀ i, good i → ∑ j, (rowv G i j - rowv G i0 j) ^ 2 ≤ h) :
    cut G (G.neighborFinset i0) ≤ (Fintype.card V : ℝ) * h +
      (Fintype.card V : ℝ) *
        ((Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i))).card : ℝ) := by
  rw [cut_eq, card_filter_real]
  simp_rw [ind_eq]
  have hpt : ∀ i ∈ G.neighborFinset i0, ∑ j, rowv G i j * (1 - rowv G i0 j) ≤
      h + (Fintype.card V : ℝ) * (if ¬ (good i ↔ G.Adj i0 i) then 1 else 0) := by
    intro i hi
    rw [SimpleGraph.mem_neighborFinset] at hi
    by_cases ht : (good i ↔ G.Adj i0 i)
    · have hg : good i := ht.mpr hi
      have : ∑ j, rowv G i j * (1 - rowv G i0 j) ≤ ∑ j, (rowv G i j - rowv G i0 j) ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        rcases rowv_zero_one G i j with h1 | h1 <;> rcases rowv_zero_one G i0 j with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      have := hham i hg
      simp only [ht, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      linarith
    · simp only [ht, not_false_eq_true, ↓reduceIte, mul_one]
      have : ∑ j, rowv G i j * (1 - rowv G i0 j) ≤ ∑ _j : V, (1:ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have := rowv_nonneg G i j; have := rowv_le_one G i j
        have := rowv_nonneg G i0 j; have := rowv_le_one G i0 j
        nlinarith
      simp at this
      linarith
  calc ∑ i ∈ G.neighborFinset i0, ∑ j, rowv G i j * (1 - rowv G i0 j)
      ≤ ∑ i ∈ G.neighborFinset i0,
          (h + (Fintype.card V : ℝ) * (if ¬ (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ i, (h + (Fintype.card V : ℝ) * (if ¬ (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by split_ifs <;> positivity)
    _ = (Fintype.card V : ℝ) * h + (Fintype.card V : ℝ) *
          ∑ i, (if ¬ (good i ↔ G.Adj i0 i) then (1:ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]

theorem cut_boundGc (G : SimpleGraph V) (i0 : V) (good : V → Prop) (h : ℝ) (hh : 0 ≤ h)
    (hham : ∀ i, ¬ good i → ∑ j, (rowv G i j - (1 - rowv G i0 j)) ^ 2 ≤ h) :
    cut Gᶜ (G.neighborFinset i0) ≤ (Fintype.card V : ℝ) * h +
      (Fintype.card V : ℝ) *
        ((Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i))).card : ℝ) := by
  rw [cut_eq, card_filter_real]
  simp_rw [ind_eq]
  have hpt : ∀ i ∈ G.neighborFinset i0, ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j) ≤
      h + (Fintype.card V : ℝ) * (if (good i ↔ G.Adj i0 i) then 1 else 0) := by
    intro i hi
    rw [SimpleGraph.mem_neighborFinset] at hi
    by_cases ht : (good i ↔ G.Adj i0 i)
    · simp only [ht, ↓reduceIte, mul_one]
      have : ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j) ≤ ∑ _j : V, (1:ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have := rowv_nonneg Gᶜ i j; have := rowv_le_one Gᶜ i j
        have := rowv_nonneg G i0 j; have := rowv_le_one G i0 j
        nlinarith
      simp at this
      linarith
    · have hg : ¬ good i := fun hg => ht ⟨fun _ => hi, fun _ => hg⟩
      have : ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j) ≤
          ∑ j, (rowv G i j - (1 - rowv G i0 j)) ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        rw [rowv_compl]
        rcases rowv_zero_one G i j with h1 | h1 <;> rcases rowv_zero_one G i0 j with h2 | h2 <;>
          rw [h1, h2] <;> split_ifs <;> norm_num
      have := hham i hg
      simp only [ht, ↓reduceIte, mul_zero, add_zero]
      linarith
  calc ∑ i ∈ G.neighborFinset i0, ∑ j, rowv Gᶜ i j * (1 - rowv G i0 j)
      ≤ ∑ i ∈ G.neighborFinset i0,
          (h + (Fintype.card V : ℝ) * (if (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ i, (h + (Fintype.card V : ℝ) * (if (good i ↔ G.Adj i0 i) then 1 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by split_ifs <;> positivity)
    _ = (Fintype.card V : ℝ) * h + (Fintype.card V : ℝ) *
          ∑ i, (if (good i ↔ G.Adj i0 i) then (1:ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]

lemma vol_lower (F : SimpleGraph V) (S : Finset V) (L : ℝ) (hL : ∀ i, L ≤ dg F i) :
    (S.card : ℝ) * L ≤ vol F S := by
  unfold vol
  have : ∑ _i ∈ S, L ≤ ∑ i ∈ S, dg F i := Finset.sum_le_sum (fun i _ => hL i)
  simpa [Finset.sum_const, nsmul_eq_mul] using this

lemma card_compl_real (S : Finset V) :
    ((Sᶜ).card : ℝ) = (Fintype.card V : ℝ) - S.card := by
  have := Finset.card_add_card_compl S
  have h' : ((S.card : ℕ) : ℝ) + ((Sᶜ.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast this
  linarith

/-- Volume bounds for the cut `N(i₀)` in `F ∈ {G, Gᶜ}`. -/
lemma vols (F G : SimpleGraph V) (i0 : V) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ i, L ≤ dg F i)
    (ha : (Fintype.card V : ℝ) / 10 ^ 15 ≤ dg G i0)
    (hb : (Fintype.card V : ℝ) / 10 ^ 15 ≤ (Fintype.card V : ℝ) - dg G i0) :
    (Fintype.card V : ℝ) / 10 ^ 15 * L ≤ vol F (G.neighborFinset i0) ∧
      (Fintype.card V : ℝ) / 10 ^ 15 * L ≤ vol F (G.neighborFinset i0)ᶜ := by
  have h1 := vol_lower F (G.neighborFinset i0) L hL
  have h2 := vol_lower F (G.neighborFinset i0)ᶜ L hL
  rw [card_nbr] at h1
  rw [card_compl_real, card_nbr] at h2
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right ha hL0) h1
  · exact le_trans (mul_le_mul_of_nonneg_right hb hL0) h2

/-! ### The dense regime -/

set_option maxHeartbeats 4000000 in
theorem dense_false {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN)
    (heps : 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) ≤ 1 / 10 ^ 50) (_hc : c ^ 2 ≤ 1 / 2)
    (hd : (Fintype.card V : ℝ) ^ 2 / 10 ^ 7 ≤ sdeg G) (hss : sdeg G ≤ sdeg Gᶜ) : False := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := h.hn
  set eps := 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) with heps_def
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hiN0 : 0 ≤ iN := le_trans (by positivity) h.hiN
  have heps0 : 0 ≤ eps := by positivity
  have hnbig : 10 ^ 12 ≤ n := by
    have h1 : 1 / n ≤ iN := h.hiN
    have h2 : iN ≤ 1 / 10 ^ 12 := by nlinarith
    have h3 : 1 / n ≤ 1 / 10 ^ 12 := le_trans h1 h2
    rw [div_le_div_iff₀ hn (by norm_num)] at h3
    linarith
  have hdc : n ^ 2 / 10 ^ 7 ≤ sdeg Gᶜ := le_trans hd hss
  have hrowG := all_rows h hd
  have hrowGc := all_rows h.symm hdc
  obtain ⟨i0, h0a, h0c⟩ := exists_mid G (by linarith) hd hss
  have hdc0 := dg_compl G i0
  have h0b : n / 10 ^ 15 ≤ n - dg G i0 := by linarith
  have h0d : n / 10 ^ 15 ≤ n - dg Gᶜ i0 := by linarith
  have hg := gvec_dot_one G hn
  have hgc := gvec_dot_one Gᶜ hn
  have hlowG : ∀ i, n / 10 ^ 16 ≤ dg G i :=
    deg_lower G (gvec G) hg hn eps heps0 heps hrowG h.hdeg i0 h0a h0b
  have hlowGc : ∀ i, n / 10 ^ 16 ≤ dg Gᶜ i :=
    deg_lower Gᶜ (gvec Gᶜ) hgc hn eps heps0 heps hrowGc h.hdegc i0 h0c h0d
  set η := 10 ^ 16 * eps with hη_def
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 10 ^ 34 := by simp only [hη_def]; linarith
  have hrel : ∀ i, Pr (gvec G) (cv G i) ⬝ᵥ Pr (gvec G) (cv G i) ≤ η * (cv G i ⬝ᵥ cv G i) := by
    intro i
    apply rel_err (gvec G) hg hn G i eps η (1 / 10 ^ 16) (by norm_num) hη0 (hrowG i)
    · have := hlowGc i; have := dg_compl G i; linarith
    · simp only [hη_def]; linarith
  set hh := 8 * η * n with hhh
  have hh0 : 0 ≤ hh := by positivity
  set good : V → Prop := fun i =>
    0 ≤ n * (rowv G i ⬝ᵥ rowv G i0) - dg G i0 * dg G i with hgood
  have hvh : ∀ i, _ := fun i => vertex_ham (gvec G) hg hn G i i0 η hη0 (by linarith) (hrel i)
    (hrel i0) (by linarith [h.hdeg i0]) (by linarith [dg_le G i0]) (by linarith [h.hdeg i])
    (by linarith [dg_le G i])
  have hham1 : ∀ i, good i → ∑ j, (rowv G i j - rowv G i0 j) ^ 2 ≤ hh := by
    intro i hgi
    rw [ham_eq1]
    have := (hvh i).1 hgi
    linarith
  have hham2 : ∀ i, ¬ good i → ∑ j, (rowv G i j - (1 - rowv G i0 j)) ^ 2 ≤ hh := by
    intro i hgi
    rw [ham_eq2]
    have := (hvh i).2 (lt_of_not_ge hgi)
    linarith
  have hham : ∀ i, ∑ j, (rowv G i j -
      (if good i then rowv G i0 j else 1 - rowv G i0 j)) ^ 2 ≤ hh := by
    intro i
    by_cases hgi : good i
    · simp only [hgi, ↓reduceIte]; exact hham1 i hgi
    · simp only [hgi, ↓reduceIte]; exact hham2 i hgi
  have hprod := count_bound G i0 good hh hham
  set Tp := Finset.univ.filter (fun i => (good i ↔ G.Adj i0 i)) with hTp
  set Tm := Finset.univ.filter (fun i => ¬ (good i ↔ G.Adj i0 i)) with hTm
  have hTsum : (Tp.card : ℝ) + (Tm.card : ℝ) = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => (good i ↔ G.Adj i0 i))
    simp only [Tp, Tm, hn_def]; exact_mod_cast this
  have hTp0 : (0:ℝ) ≤ Tp.card := Nat.cast_nonneg _
  have hTm0 : (0:ℝ) ≤ Tm.card := Nat.cast_nonneg _
  have hcase : (Tm.card : ℝ) ≤ 8 * hh ∨ (Tp.card : ℝ) ≤ 8 * hh := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hm, hp⟩ := hcon
    rcases le_total (n / 2) (Tp.card : ℝ) with hbig | hbig
    · have : n / 2 * (8 * hh) < (Tp.card : ℝ) * (Tm.card : ℝ) :=
        mul_lt_mul' hbig hm (by positivity) (by linarith)
      nlinarith
    · have hbig' : n / 2 ≤ (Tm.card : ℝ) := by linarith
      have : n / 2 * (8 * hh) < (Tm.card : ℝ) * (Tp.card : ℝ) :=
        mul_lt_mul' hbig' hp (by positivity) (by linarith)
      nlinarith
  set L := n / 10 ^ 15 * (n / 10 ^ 16) with hL_def
  have hL0 : 0 < L := by positivity
  have hfinal : 2 * (n * hh + n * (8 * hh)) / L ≤ 1 / 4 := by
    rw [div_le_iff₀ hL0]
    have e : 2 * (n * hh + n * (8 * hh)) = 144 * η * n ^ 2 := by simp only [hhh]; ring
    have e2 : 1 / 4 * L = n ^ 2 / (4 * 10 ^ 31) := by simp only [hL_def]; ring
    rw [e, e2]
    have : η * n ^ 2 ≤ (1 / 10 ^ 34) * n ^ 2 := mul_le_mul_of_nonneg_right hη1 (by positivity)
    nlinarith
  rcases hcase with hsm | hsm
  · -- `G` is close to two cliques
    have hcut := cut_boundG G i0 good hh hh0 hham1
    have hcut' : cut G (G.neighborFinset i0) ≤ n * hh + n * (8 * hh) := by
      have := mul_le_mul_of_nonneg_left hsm hn.le
      linarith
    obtain ⟨hv1, hv2⟩ := vols G G i0 (n / 10 ^ 16) (by positivity) hlowG h0a h0b
    have hlam := lambda2_le_cut' G h.h2 _ L _ hL0 hv1 hv2 hcut'
    have := h.lam_ge
    linarith
  · -- `G` is close to a complete bipartite graph
    have hcut := cut_boundGc G i0 good hh hh0 hham2
    have hcut' : cut Gᶜ (G.neighborFinset i0) ≤ n * hh + n * (8 * hh) := by
      have := mul_le_mul_of_nonneg_left hsm hn.le
      linarith
    obtain ⟨hv1, hv2⟩ := vols Gᶜ G i0 (n / 10 ^ 16) (by positivity) hlowGc h0a h0b
    have hlam := lambda2_le_cut' Gᶜ h.h2 _ L _ hL0 hv1 hv2 hcut'
    have := h.symm.lam_ge
    linarith

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum/Transport.lean =====
section
/-!
# Invariance of `λ₂` under relabelling the vertices
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V W : Type*} [Fintype V] [Fintype W]

lemma dg_comap (e : V ≃ W) (G : SimpleGraph V) (w : W) :
    dg (G.comap e.symm) w = dg G (e.symm w) := by
  rw [← sum_rowv, ← sum_rowv]
  have : ∀ w', rowv (G.comap e.symm) w w' = rowv G (e.symm w) (e.symm w') := by
    intro w'; simp [rowv, SimpleGraph.comap_adj]
  simp_rw [this]
  exact Equiv.sum_comp e.symm (fun v => rowv G (e.symm w) v)

lemma normLap_apply (G : SimpleGraph V) (i j : V) :
    normLap G i j = (√(dg G i))⁻¹ * ((if i = j then dg G i else 0) -
      (if G.Adj i j then 1 else 0)) * (√(dg G j))⁻¹ := by
  simp only [normLap, invSqrtDeg, Matrix.diagonal_mul, Matrix.mul_diagonal, dg,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]

lemma normLap_comap (e : V ≃ W) (G : SimpleGraph V) :
    normLap (G.comap e.symm) = reindex e e (normLap G) := by
  ext w w'
  simp only [reindex_apply, submatrix_apply, normLap_apply, dg_comap, SimpleGraph.comap_adj,
    e.symm.injective.eq_iff]

lemma ofFn_getD {m : ℕ} (f : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    (List.ofFn f).getD k 0 = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem lambda2_comap (e : V ≃ W) (G : SimpleGraph V) :
    lambda2 (G.comap e.symm) = lambda2 G := by
  have hc : Fintype.card W = Fintype.card V := (Fintype.card_congr e).symm
  have hcp : (normLap (G.comap e.symm)).charpoly = (normLap G).charpoly := by
    rw [normLap_comap, charpoly_reindex]
  have hL : List.ofFn (normLap_isHermitian (G.comap e.symm)).eigenvalues₀ =
      List.ofFn (normLap_isHermitian G).eigenvalues₀ := by
    rw [← (normLap_isHermitian (G.comap e.symm)).sort_roots_charpoly_eq_eigenvalues₀,
      ← (normLap_isHermitian G).sort_roots_charpoly_eq_eigenvalues₀, hcp]
  by_cases h : 2 ≤ Fintype.card V
  · have h' : 2 ≤ Fintype.card W := by omega
    rw [lambda2_eq _ h', lambda2_eq _ h]
    unfold lam2
    rw [← ofFn_getD (normLap_isHermitian (G.comap e.symm)).eigenvalues₀ (Fintype.card W - 2)
      (by omega), ← ofFn_getD (normLap_isHermitian G).eigenvalues₀ (Fintype.card V - 2)
      (by omega), hL, hc]
  · have h' : ¬ 2 ≤ Fintype.card W := by omega
    simp [lambda2, h, h']

omit [Fintype V] [Fintype W] in
lemma compl_comap (e : V ≃ W) (G : SimpleGraph V) :
    (G.comap e.symm)ᶜ = Gᶜ.comap e.symm := by
  ext u v
  simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, e.symm.injective.eq_iff]

end NormalizedNordhausGaddum
end

-- ===== from sc/lean/Conjectures/NormalizedNordhausGaddum.lean =====
section
/-!
# A normalized-Laplacian Nordhaus–Gaddum gap

For a finite simple graph `G`, `normLap G = D^{-1/2} (D - A) D^{-1/2}` (with `(√0)⁻¹ = 0`)
and `lambda2 G` is its second-smallest eigenvalue, i.e. the entry of index `card V - 2` of
Mathlib's decreasingly sorted `Matrix.IsHermitian.eigenvalues₀`.

Main theorem `normalized_nordhaus_gaddum`: there is an absolute constant `c > 0` such that every
simple graph on `n ≥ 3` vertices satisfies `λ₂(ℒ(G)) + λ₂(ℒ(Gᶜ)) ≤ 2 - c / √n`.

The proof has three parts:
* an explicit asymptotic argument for `n ≥ 10⁶⁰` with `c = 10⁻³⁰`
  (`sparse_false`, `dense_false`, assembled in `gap_large`);
* strict inequality `λ₂(G) + λ₂(Gᶜ) < 2` for every graph with `n ≥ 3` (`gap_pos`);
* finiteness of the set of graphs on `Fin n` for each `n < 10⁶⁰`, plus invariance of `λ₂`
  under relabelling (`lambda2_comap`).
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


section General

variable {V : Type*} [Fintype V]

lemma dot_single_left (m : V) (v : V → ℝ) : Pi.single m (1:ℝ) ⬝ᵥ v = v m := by
  simp [dotProduct, Pi.single_apply]

lemma sd_single (F : SimpleGraph V) (m : V) :
    ∑ l, dg F l * (Pi.single m (1:ℝ) : V → ℝ) l = dg F m := by
  simp [Pi.single_apply]

lemma sd_sub_smul (F : SimpleGraph V) (x w : V → ℝ) (c : ℝ) :
    ∑ l, dg F l * (x - c • w) l = ∑ l, dg F l * x l - c * ∑ l, dg F l * w l := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro l _; ring

lemma sd_add_smul (F : SimpleGraph V) (x w : V → ℝ) (c : ℝ) :
    ∑ l, dg F l * (x + c • w) l = ∑ l, dg F l * x l + c * ∑ l, dg F l * w l := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro l _; ring

omit [Fintype V] in
lemma rowv_eq_zero_of_not_adj (F : SimpleGraph V) {i j : V} (h : ¬ F.Adj i j) :
    rowv F i j = 0 := by
  simp [rowv, h]

omit [Fintype V] in
lemma rowv_eq_one_of_adj (F : SimpleGraph V) {i j : V} (h : F.Adj i j) : rowv F i j = 1 := by
  simp [rowv, h]

/-- If `λ₂(F) ≥ 1` and `F` has no isolated vertex, nonadjacent vertices have nested
neighbourhoods. -/
theorem kernel (F : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hdeg : ∀ i, 1 ≤ dg F i)
    (hlam : 1 ≤ lambda2 F) {i j : V} (_hij : i ≠ j) (hna : ¬ F.Adj i j) {k : V}
    (hik : F.Adj i k) : F.Adj j k := by
  have hs : 0 < sdeg F := sdeg_pos_of F (i := i) (by have := hdeg i; linarith)
  have hneg : ∀ y : V → ℝ, ∑ l, dg F l * y l = 0 → aq F y y ≤ 0 := by
    intro y hy
    have h1 := adj_form_le F h2 hs y
    rw [hy] at h1
    have hq : 0 ≤ ∑ l, dg F l * y l * y l := Finset.sum_nonneg (fun l _ => by
      rw [mul_assoc]; exact mul_nonneg (dg_nonneg F l) (mul_self_nonneg _))
    have h3 : (1 - lambda2 F) * ∑ l, dg F l * y l * y l ≤ 0 := by nlinarith
    have e : lambda2 F * (0:ℝ) ^ 2 / sdeg F = 0 := by simp
    linarith
  have hdi : 0 < dg F i := by have := hdeg i; linarith
  have hdj : 0 < dg F j := by have := hdeg j; linarith
  set ei : V → ℝ := Pi.single i 1
  set ej : V → ℝ := Pi.single j 1
  set ek : V → ℝ := Pi.single k 1
  set r := dg F i / dg F j with hr
  set q := dg F k / dg F i with hq
  set y := ei - r • ej
  set z := ek - q • ei
  have hy0 : ∑ l, dg F l * y l = 0 := by
    simp only [y, sd_sub_smul, ei, ej, sd_single, hr]; field_simp; ring
  have hz0 : ∑ l, dg F l * z l = 0 := by
    simp only [z, sd_sub_smul, ek, ei, sd_single, hq]; field_simp; ring
  have hdoty : ∀ m, aq F y (Pi.single m 1) = rowv F m i - r * rowv F m j := by
    intro m
    rw [aq_single_right]
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul, ei, ej, dot_single_left]
  have hrij : rowv F i j = 0 := rowv_eq_zero_of_not_adj F hna
  have hrji : rowv F j i = 0 := by rw [rowv_symm]; exact hrij
  have hyy : aq F y y = 0 := by
    have : aq F y y = aq F y ei - r * aq F y ej := by
      simp only [y, aq_sub_right, aq_smul_right]
    rw [this, hdoty, hdoty, rowv_self, rowv_self, hrij, hrji]; ring
  have hyz : aq F y z = rowv F k i - r * rowv F k j := by
    have : aq F y z = aq F y ek - q * aq F y ei := by
      simp only [z, aq_sub_right, aq_smul_right]
    rw [this, hdoty, hdoty, rowv_self, hrij]; ring
  have hall : ∀ t : ℝ, 0 ≤ 0 + 2 * (-aq F y z) * t + (-aq F z z) * t ^ 2 := by
    intro t
    have h1 := hneg (y + t • z) (by rw [sd_add_smul, hy0, hz0]; ring)
    have e : aq F (y + t • z) (y + t • z) = aq F y y + 2 * aq F y z * t + aq F z z * t ^ 2 := by
      rw [aq_add_left, aq_add_right, aq_add_right, aq_smul_left, aq_smul_left, aq_smul_right,
        aq_smul_right, aq_comm F z y]
      ring
    rw [e, hyy] at h1
    linarith
  have hd := disc_le hall
  have hyz0 : aq F y z = 0 := by nlinarith [sq_nonneg (aq F y z)]
  rw [hyz, rowv_symm F k i, rowv_eq_one_of_adj F hik] at hyz0
  by_contra hjk
  have : rowv F k j = 0 := rowv_eq_zero_of_not_adj F (fun h => hjk h.symm)
  rw [this] at hyz0
  linarith

lemma one_le_dg_of_adj (F : SimpleGraph V) {i j : V} (h : F.Adj i j) : 1 ≤ dg F i := by
  have : 0 < F.degree i := (F.degree_pos_iff_exists_adj i).mpr ⟨j, h⟩
  unfold dg; exact_mod_cast this

lemma exists_adj_of_dg (F : SimpleGraph V) {i : V} (h : 1 ≤ dg F i) : ∃ j, F.Adj i j := by
  have : 0 < F.degree i := by unfold dg at h; exact_mod_cast h
  exact (F.degree_pos_iff_exists_adj i).mp this

/-- A graph with an isolated vertex. -/
theorem isolated_case (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) (v : V)
    (hv : dg G v = 0) : lambda2 G + lambda2 Gᶜ ≤ 5 / 3 := by
  have hG := lambda2_le_zero_of_isolated G (by omega) v hv
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  have hadj : Gᶜ.Adj v j := by
    rw [SimpleGraph.compl_adj]
    refine ⟨hj.symm, fun h => ?_⟩
    have := one_le_dg_of_adj G h
    linarith
  have hdv : dg Gᶜ v = (Fintype.card V : ℝ) - 1 := by rw [dg_compl, hv]; ring
  have hn3 : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  have hdj := one_le_dg_of_adj Gᶜ hadj.symm
  have hp := lambda2_le_pair Gᶜ (by omega) hj.symm (by linarith) (by linarith)
  simp only [hadj, ↓reduceIte, mul_one] at hp
  have : 2 / (dg Gᶜ v + dg Gᶜ j) ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- A graph and its complement without isolated vertices. -/
theorem no_isolated_case (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V)
    (hdeg : ∀ i, 1 ≤ dg G i) (hdegc : ∀ i, 1 ≤ dg Gᶜ i) :
    lambda2 G ≤ 1 ∧ lambda2 Gᶜ ≤ 1 ∧ lambda2 G + lambda2 Gᶜ < 2 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hne
  obtain ⟨j, hj⟩ := exists_adj_of_dg Gᶜ (hdegc i)
  obtain ⟨k, hk⟩ := exists_adj_of_dg G (hdeg i)
  rw [SimpleGraph.compl_adj] at hj
  obtain ⟨hij, hna⟩ := hj
  have hik : i ≠ k := G.ne_of_adj hk
  have hnc : ¬ Gᶜ.Adj i k := by simp [SimpleGraph.compl_adj, hk]
  have h1 : lambda2 G ≤ 1 := by
    have hp := lambda2_le_pair G (by omega) hij (by linarith [hdeg i]) (by linarith [hdeg j])
    simp only [hna, ↓reduceIte, mul_zero, zero_div, add_zero] at hp
    exact hp
  have h2 : lambda2 Gᶜ ≤ 1 := by
    have hp := lambda2_le_pair Gᶜ (by omega) hik (by linarith [hdegc i])
      (by linarith [hdegc k])
    simp only [hnc, ↓reduceIte, mul_zero, zero_div, add_zero] at hp
    exact hp
  refine ⟨h1, h2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hl1 : 1 ≤ lambda2 G := by linarith
  have hl2 : 1 ≤ lambda2 Gᶜ := by linarith
  have hjk := kernel G (by omega) hdeg hl1 hij hna hk
  have hcij : Gᶜ.Adj i j := by rw [SimpleGraph.compl_adj]; exact ⟨hij, hna⟩
  have hkj := kernel Gᶜ (by omega) hdegc hl2 hik hnc hcij
  rw [SimpleGraph.compl_adj] at hkj
  exact hkj.2 hjk.symm

lemma one_le_dg_of_ne (F : SimpleGraph V) {i : V} (h : dg F i ≠ 0) : 1 ≤ dg F i := by
  unfold dg at h ⊢
  have : F.degree i ≠ 0 := by exact_mod_cast h
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

/-- Strict inequality for every graph with at least three vertices. -/
theorem gap_pos (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) :
    lambda2 G + lambda2 Gᶜ < 2 := by
  by_cases hG : ∃ v, dg G v = 0
  · obtain ⟨v, hv⟩ := hG
    have := isolated_case G h3 v hv
    linarith
  by_cases hGc : ∃ v, dg Gᶜ v = 0
  · obtain ⟨v, hv⟩ := hGc
    have := isolated_case Gᶜ h3 v hv
    rw [compl_compl] at this
    linarith
  push Not at hG hGc
  exact (no_isolated_case G h3 (fun i => one_le_dg_of_ne G (hG i))
    (fun i => one_le_dg_of_ne Gᶜ (hGc i))).2.2

/-- The explicit asymptotic bound in the case without isolated vertices. -/
theorem asymp (G : SimpleGraph V) (hN : (10:ℝ) ^ 60 ≤ Fintype.card V)
    (hdeg : ∀ i, 1 ≤ dg G i) (hdegc : ∀ i, 1 ≤ dg Gᶜ i) :
    (1 / 10 ^ 30) / √(Fintype.card V : ℝ) ≤ (1 - lambda2 G) + (1 - lambda2 Gᶜ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have h3 : 3 ≤ Fintype.card V := by
    have : (3:ℝ) ≤ Fintype.card V := le_trans (by norm_num) hN
    exact_mod_cast this
  obtain ⟨hθ', hβ', -⟩ := no_isolated_case G h3 hdeg hdegc
  by_contra hlt
  push Not at hlt
  set S := (1 - lambda2 G) + (1 - lambda2 Gᶜ) with hS
  have hS0 : 0 ≤ S := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hN
  have hsq : (10:ℝ) ^ 30 ≤ √n := by
    have := Real.sqrt_le_sqrt hN
    rwa [show (10:ℝ) ^ 60 = (10 ^ 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hsp : 0 < √n := lt_of_lt_of_le (by norm_num) hsq
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / 10 ^ 30 := ⟨_, rfl⟩
  rw [← hc_def] at hlt
  have hSc : S * √n < c := by rwa [lt_div_iff₀ hsp] at hlt
  have hγ : S ^ 2 * n ≤ c ^ 2 := by
    have e : S ^ 2 * n = (S * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0.le]
    rw [e]
    have : 0 ≤ S * √n := mul_nonneg hS0 hsp.le
    nlinarith
  have hγc : S ≤ c ^ 2 := by
    have h1 : c / √n ≤ c / 10 ^ 30 :=
      div_le_div_of_nonneg_left (by rw [hc_def]; norm_num) (by norm_num) hsq
    have h2 : c / 10 ^ 30 = c ^ 2 := by rw [hc_def]; norm_num
    linarith
  have hiN : 1 / n ≤ 1 / 10 ^ 60 := one_div_le_one_div_of_le (by norm_num) hN
  have h : Hyp G c (1 / 10 ^ 60) :=
    { h2 := by omega
      hdeg := hdeg
      hdegc := hdegc
      hθ := by linarith
      hβ := by linarith
      hγ := hγ
      hγc := hγc
      hiN := hiN }
  have heps : 6 * c ^ 2 + 2 * 10 ^ 7 * (1 / 10 ^ 60 + c ^ 2) ≤ 1 / 10 ^ 50 := by
    rw [hc_def]; norm_num
  have heps' : 6 * c ^ 2 + 2 * 10 ^ 7 * (1 / 10 ^ 60 + c ^ 2) ≤ 1 / 10 ^ 5 := by
    rw [hc_def]; norm_num
  have hc2 : c ^ 2 ≤ 1 / 2 := by rw [hc_def]; norm_num
  by_cases hsp1 : sdeg G < n ^ 2 / 10 ^ 7
  · exact sparse_false h heps' hc2 hsp1
  by_cases hsp2 : sdeg Gᶜ < n ^ 2 / 10 ^ 7
  · exact sparse_false h.symm heps' hc2 hsp2
  push Not at hsp1 hsp2
  by_cases hss : sdeg G ≤ sdeg Gᶜ
  · exact dense_false h heps hc2 hsp1 hss
  · push Not at hss
    have hss' : sdeg Gᶜ ≤ sdeg Gᶜᶜ := by rw [compl_compl]; exact hss.le
    exact dense_false h.symm heps hc2 hsp2 hss'

/-- The bound for `n ≥ 10⁶⁰` with the explicit constant `10⁻³⁰`. -/
theorem gap_large (G : SimpleGraph V) (hN : (10:ℝ) ^ 60 ≤ Fintype.card V) :
    lambda2 G + lambda2 Gᶜ ≤ 2 - (1 / 10 ^ 30) / √(Fintype.card V : ℝ) := by
  have h3 : 3 ≤ Fintype.card V := by
    have : (3:ℝ) ≤ Fintype.card V := le_trans (by norm_num) hN
    exact_mod_cast this
  have hsq : 1 ≤ √(Fintype.card V : ℝ) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hN)
  have hsmall : (1 / 10 ^ 30) / √(Fintype.card V : ℝ) ≤ 1 / 3 := by
    have : (1 / 10 ^ 30) / √(Fintype.card V : ℝ) ≤ 1 / 10 ^ 30 :=
      div_le_self (by norm_num) hsq
    linarith
  by_cases hG : ∃ v, dg G v = 0
  · obtain ⟨v, hv⟩ := hG
    have := isolated_case G h3 v hv
    linarith
  by_cases hGc : ∃ v, dg Gᶜ v = 0
  · obtain ⟨v, hv⟩ := hGc
    have := isolated_case Gᶜ h3 v hv
    rw [compl_compl] at this
    linarith
  push Not at hG hGc
  have := asymp G hN (fun i => one_le_dg_of_ne G (hG i)) (fun i => one_le_dg_of_ne Gᶜ (hGc i))
  linarith

end General

/-! ### Finitely many small graphs -/

theorem finite_pos (n : ℕ) (h3 : 3 ≤ n) :
    ∃ m : ℝ, 0 < m ∧ ∀ G : SimpleGraph (Fin n), m ≤ 2 - (lambda2 G + lambda2 Gᶜ) := by
  obtain ⟨G0, -, hG0⟩ := Finset.exists_min_image (Finset.univ : Finset (SimpleGraph (Fin n)))
    (fun G => 2 - (lambda2 G + lambda2 Gᶜ)) ⟨⊥, Finset.mem_univ _⟩
  refine ⟨2 - (lambda2 G0 + lambda2 G0ᶜ), ?_, fun G => hG0 G (Finset.mem_univ _)⟩
  have := gap_pos G0 (by simp [Fintype.card_fin]; omega)
  linarith

theorem uniform_small :
    ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, 3 ≤ n → n < 10 ^ 60 →
      ∀ G : SimpleGraph (Fin n), m ≤ 2 - (lambda2 G + lambda2 Gᶜ) := by
  let M : ℕ → ℝ := fun n => if h : 3 ≤ n then Classical.choose (finite_pos n h) else 1
  have hM : ∀ n, 0 < M n := by
    intro n
    by_cases h : 3 ≤ n
    · simp only [M, h, ↓reduceDIte]; exact (Classical.choose_spec (finite_pos n h)).1
    · simp only [M, h, ↓reduceDIte]; norm_num
  obtain ⟨n0, -, hn0⟩ := Finset.exists_min_image (Finset.range (10 ^ 60)) M
    ⟨0, by simp⟩
  refine ⟨M n0, hM n0, fun n h3 hn G => ?_⟩
  have h1 : M n0 ≤ M n := hn0 n (Finset.mem_range.mpr hn)
  have h2 : M n = Classical.choose (finite_pos n h3) := by simp only [M, h3, ↓reduceDIte]
  have h4 := (Classical.choose_spec (finite_pos n h3)).2 G
  rw [← h2] at h4
  linarith

/-! ### Main theorem -/

universe u

/-- **Normalized Nordhaus–Gaddum gap.** There is an absolute constant `c > 0` such that for
every simple graph `G` on `n ≥ 3` vertices (vertex type in any universe),
`λ₂(ℒ(G)) + λ₂(ℒ(Gᶜ)) ≤ 2 - c / √n`. -/
theorem normalized_nordhaus_gaddum :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      3 ≤ Fintype.card V → lambda2 G + lambda2 Gᶜ ≤ 2 - c / √(Fintype.card V : ℝ) := by
  obtain ⟨m, hm, hsmall⟩ := uniform_small
  refine ⟨min (1 / 10 ^ 30) m, lt_min (by norm_num) hm, ?_⟩
  intro V _ G h3
  have hsq : 1 ≤ √(Fintype.card V : ℝ) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by have : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast h3
                                linarith)
  have hsp : 0 < √(Fintype.card V : ℝ) := lt_of_lt_of_le one_pos hsq
  by_cases hN : (10:ℝ) ^ 60 ≤ Fintype.card V
  · have h1 := gap_large G hN
    have h2 : min (1 / 10 ^ 30) m / √(Fintype.card V : ℝ) ≤
        (1 / 10 ^ 30) / √(Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsp.le
    linarith
  · have hlt : Fintype.card V < 10 ^ 60 := by
      push Not at hN
      exact_mod_cast hN
    set e := Fintype.equivFin V
    have h1 := hsmall (Fintype.card V) h3 hlt (G.comap e.symm)
    rw [compl_comap, lambda2_comap, lambda2_comap] at h1
    have h2 : min (1 / 10 ^ 30) m / √(Fintype.card V : ℝ) ≤ m := by
      calc min (1 / 10 ^ 30) m / √(Fintype.card V : ℝ) ≤ min (1 / 10 ^ 30) m :=
            div_le_self (le_of_lt (lt_min (by norm_num) hm)) hsq
        _ ≤ m := min_le_right _ _
    linarith

end NormalizedNordhausGaddum
end

/-! ## Bridge to the Prove2Me definitions (new code, not in the source repository) -/

namespace NormalizedNordhausGaddumBridge

open Matrix

theorem degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    Prove2MeNormalizedNordhausGaddum.degree G i = NormalizedNordhausGaddum.dg G i := by
  classical
  simp only [Prove2MeNormalizedNordhausGaddum.degree, Prove2MeNormalizedNordhausGaddum.adjacency,
    NormalizedNordhausGaddum.dg]
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

theorem laplacian_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    Prove2MeNormalizedNordhausGaddum.normalizedLaplacian G = NormalizedNordhausGaddum.normLap G := by
  classical
  ext i j
  have hd : Prove2MeNormalizedNordhausGaddum.degree G = fun k => (G.degree k : ℝ) := by
    funext k
    rw [degree_eq]
    rfl
  simp only [Prove2MeNormalizedNordhausGaddum.normalizedLaplacian, NormalizedNordhausGaddum.normLap,
    NormalizedNordhausGaddum.invSqrtDeg, Matrix.diagonal_mul, Matrix.mul_diagonal, hd,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, SimpleGraph.adjMatrix_apply,
    Prove2MeNormalizedNordhausGaddum.adjacency]
  congr 2
  by_cases h : G.Adj i j <;> simp [h, Matrix.diagonal_apply]

theorem connectivity_eq {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Prove2MeNormalizedNordhausGaddum.connectivity hn G = NormalizedNordhausGaddum.lambda2 G := by
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [NormalizedNordhausGaddum.lambda2_eq G h2]
  unfold Prove2MeNormalizedNordhausGaddum.connectivity NormalizedNordhausGaddum.lam2
  have hL := laplacian_eq G
  have key : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.eigenvalues₀ = hB.eigenvalues₀ := by
    intro A B hA hB h
    subst h
    congr
  convert congrFun (key _ _ (Prove2MeNormalizedNordhausGaddum.normalizedHermitian G)
    (NormalizedNordhausGaddum.normLap_isHermitian G) hL) _ using 2
  ext
  simp

end NormalizedNordhausGaddumBridge


open Prove2MeNormalizedNordhausGaddum

open scoped BigOperators

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n)),
    connectivity (by omega : 2 ≤ n) G + connectivity (by omega : 2 ≤ n) Gᶜ ≤
      2 - c / Real.sqrt n := by 
  obtain ⟨c, hc, H⟩ := NormalizedNordhausGaddum.normalized_nordhaus_gaddum.{0}
  refine ⟨c, hc, fun n hn G => ?_⟩
  have h := H (Fin n) G (by simpa using hn)
  rw [Fintype.card_fin] at h
  rw [NormalizedNordhausGaddumBridge.connectivity_eq, NormalizedNordhausGaddumBridge.connectivity_eq]
  exact h
