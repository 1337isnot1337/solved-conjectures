import Conjectures.MooreSpectrumMatrix
import Conjectures.MooreSpectrumBound

/-! Every index other than the chosen principal index has a nonzero,
zero-sum eigenvector at its eigenvalue. -/

namespace MooreGap.Spectrum
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem zero_sum (h : A.IsHermitian) {d : ℝ} (rows : ∀ u, ∑ v, A u v = d)
    {i j : V} (hi : mass h i ≠ 0) (ne : j ≠ i) :
    ∃ x : V → ℝ, A *ᵥ x = h.eigenvalues j • x ∧ ∑ v, x v = 0 ∧ x ≠ 0 := by
  refine ⟨mass h i • column h j - mass h j • column h i,?_,?_,?_⟩
  · rw [mulVec_sub,mulVec_smul,mulVec_smul,eigen,eigen,smul_sub,smul_comm (mass h i)]
    by_cases zero : mass h j = 0
    · rw [zero,zero_smul,zero_smul,smul_zero]
    rw [mass_eigen h rows i hi,mass_eigen h rows j zero,smul_comm (mass h j)]
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,mass,
      mul_comm,sub_self]
  · intro eq
    have lift (a : V) :
        star (h.eigenvectorUnitary : Matrix V V ℝ) *ᵥ column h a = Pi.single a 1 :=
      h.star_eigenvectorUnitary_mulVec a
    have bad := congrArg (fun x => star (h.eigenvectorUnitary : Matrix V V ℝ) *ᵥ x) eq
    simp only [mulVec_sub,mulVec_smul,lift,mulVec_zero] at bad
    exact hi (by simpa [Pi.single_apply,ne] using congrFun bad j)

theorem other_bound [Nonempty V] (h : A.IsHermitian) {d : ℝ} (rows : ∀ u, ∑ v, A u v = d)
    {i j : V} (hi : mass h i ≠ 0) (ne : j ≠ i) {z r : ℝ} {k : ℕ}
    (hrow : ∀ u, ∑ v, |(Walk.P z A k + Walk.P z A (k-1)) u v - 1| = r) :
    |Roots.F z k (h.eigenvalues j)| ≤ r := by
  obtain ⟨x,ev,zero,nz⟩ := zero_sum h rows hi ne
  exact row_bound hrow (mul_ball ev z k) zero nz

end
end MooreGap.Spectrum
