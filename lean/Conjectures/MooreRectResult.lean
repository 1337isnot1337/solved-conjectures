import Conjectures.MooreRectBound
import Conjectures.MooreRectMatrix

namespace MooreGap.Rect
open Matrix Finset Real
noncomputable section

theorem upper {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (h : A.IsHermitian) (z : ℝ) (L R : V → Finset V) (forbid : V → V → V) :
    ∑ i, |Roots.F z 3 (h.eigenvalues i)| ≤ (Fintype.card V:ℝ) +
      2 * (∑ a, √(((L a).card:ℝ)*(R a).card)) +
      √((Fintype.card V:ℝ) * (∑ x, ∑ y,
        ((Walk.P z A 3 + Walk.P z A 2) x y - 1 - P L R forbid x y)^2)) := by
  obtain ⟨B,hB,tr⟩ := signs h z
  rw [← tr]
  exact trace_bound hB _ L R forbid

end
end MooreGap.Rect
