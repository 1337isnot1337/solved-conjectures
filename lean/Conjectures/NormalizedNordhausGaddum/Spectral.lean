import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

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
