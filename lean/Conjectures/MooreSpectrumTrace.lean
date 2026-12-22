import Conjectures.MooreSpectrumMatrix

/-! The trace of each walk polynomial is the sum of the scalar walk
polynomial on the spectrum, with multiplicity. -/

namespace MooreGap.Spectrum
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem trace_walk (h : A.IsHermitian) (z : ℝ) (j : ℕ) :
    (A.charpoly.roots.map (Roots.P z j)).sum = Matrix.trace (Walk.P z A j) := by
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  let D := diagonal (fun i => Roots.P z j (h.eigenvalues i))
  have calcU : Walk.P z A j * U = U * D := by
    ext v i
    have eq := congrFun (mul_walk (eigen h i) z j) v
    unfold D
    rw [mul_diagonal,mul_comm (U v i)]
    exact eq
  have uu : U * star U = 1 := Unitary.coe_mul_star_self _
  have uu' : star U * U = 1 := Unitary.coe_star_mul_self _
  have tr : Matrix.trace (Walk.P z A j) = Matrix.trace D := calc
    _ = Matrix.trace (Walk.P z A j * U * star U) := by rw [Matrix.mul_assoc,uu,Matrix.mul_one]
    _ = Matrix.trace (star U * (U * D)) := by rw [calcU,trace_mul_comm]
    _ = Matrix.trace D := by rw [← Matrix.mul_assoc,uu',Matrix.one_mul]
  rw [tr,h.roots_charpoly_eq_eigenvalues,Multiset.map_map,trace_diagonal]
  simp only [Function.comp_def,RCLike.ofReal_real_eq_id]
  rfl

end
end MooreGap.Spectrum
