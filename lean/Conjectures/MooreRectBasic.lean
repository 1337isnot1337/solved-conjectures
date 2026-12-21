import Conjectures.MooreSpectrumMatrix

namespace MooreGap.Rect
open Matrix Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def P (L R : V → Finset V) (forbid : V → V → V) : Matrix V V ℝ :=
  Matrix.of fun x y => ∑ a, if x ∈ L a ∧ y ∈ R a ∧ x ≠ forbid a y then (1:ℝ) else 0

theorem P_apply (L R : V → Finset V) (forbid : V → V → V) (x y : V) :
    P L R forbid x y = ∑ a, if x ∈ L a ∧ y ∈ R a ∧ x ≠ forbid a y then (1:ℝ) else 0 := rfl

end
end MooreGap.Rect
