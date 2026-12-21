import Conjectures.MoorePriceProduct
import Conjectures.MooreJointMatrix

/-! Both the shifted determinant and the quadratic moment use the
full adjacency spectrum, including the principal eigenvalue. -/

namespace MooreGap.Price
open Finset Real Matrix Spectrum

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem shifted (h : (G.adjMatrix ℝ).IsHermitian) :
    (∀ i, 2*h.eigenvalues i+1 ≠ 0) ∧ 0 ≤ ∑ i, log |2*h.eigenvalues i+1| := by
  have integ (u v : V) : ∃ n : ℤ, G.adjMatrix ℝ u v = (n:ℝ) := by
    exact ⟨G.adjMatrix ℤ u v,by simp⟩
  obtain ⟨p,mon,sp,roots⟩ := Joint.charpoly h (eigen h) integ
  exact determinant mon sp roots

theorem squares (reg : G.IsRegularOfDegree d) (h : (G.adjMatrix ℝ).IsHermitian) :
    ∑ i, (h.eigenvalues i)^2 = (Fintype.card V:ℝ)*d := by
  have ev (i) : (G.adjMatrix ℝ * G.adjMatrix ℝ) *ᵥ column h i =
      (h.eigenvalues i)^2 • column h i := by
    rw [← mulVec_mulVec,eigen,mulVec_smul,eigen,smul_smul,sq]
  rw [← Joint.trace h ev]
  simp only [Matrix.trace,diag_apply,SimpleGraph.adjMatrix_mul_self_apply_self,
    (show ∀ i, G.degree i = d from reg),sum_const,card_univ,nsmul_eq_mul]

end MooreGap.Price
