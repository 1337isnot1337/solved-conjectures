import Graph
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace Nous.BSS
namespace Graph

attribute [local instance] Classical.propDecidable

noncomputable def permanentPolynomial (m : Nat) : Base (Fin m × Fin m) ℂ :=
  Matrix.permanent (fun i j => MvPolynomial.X (i,j))

@[simp] theorem eval_permanent (m : Nat) (a : Fin m × Fin m → ℂ) :
    MvPolynomial.eval a (permanentPolynomial m) = Matrix.permanent (fun i j => a (i,j)) := by
  simp [permanentPolynomial, Matrix.permanent, map_sum, map_prod]

/-- The permanent-graph specialization over C of the strengthened Lemma 2.
The branch counts include equality tests, and source divisions must be
defined on every executed path. The witness is a division-free shared SLP. -/
theorem permanent_lemma2 (m : Nat) (t : Src)
    (names : Reg (Sum (Option (Fin m × Fin m)) ℂ)) (T : Nat)
    (correct : ∀ x : Point (Fin m × Fin m) ℂ, ∃ n ≤ T,
      t.run (input names x) =
        some ((if x.2 = Matrix.permanent (fun i j => x.1 (i,j)) then true else false), n)) :
    ∃ e : Ambient (Fin m × Fin m) ℂ, e ≠ 0 ∧ normal (permanentPolynomial m) ∣ e ∧
      ∃ seen c, Script primitive seen c ∧ seen e ∧ c ≤ 4*T-1 := by
  apply lemma2 (permanentPolynomial m) t names T
  simpa only [eval_permanent] using correct

#print axioms permanent_lemma2

end Graph
end Nous.BSS
