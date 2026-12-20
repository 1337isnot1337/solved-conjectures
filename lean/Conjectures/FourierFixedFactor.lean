import Conjectures.FourierFixedSpan

/-! Two inputs give identical rows of the addition matrix if and
only if they agree on the span of the Fourier support. -/

namespace FourierDim.Fixed
open Module Project
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem rows_iff (f : G → ℝ) (x y : Input G) :
    (∀ z, eval f (x+z) = eval f (y+z)) ↔
      ∀ a ∈ Submodule.span (ZMod 2) (Pairs.support f : Set G), x a = y a := by
  constructor
  · intro rows
    have period (w : Input G) : eval f (x-y+w) = eval f w := by
      simpa only [sub_eq_add_neg,add_assoc,add_neg_cancel_left] using rows (-y+w)
    have agree : Set.EqOn x y (Pairs.support f : Set G) := by
      intro a ha
      exact sub_eq_zero.mp ((period_iff f (x-y)).mp period a ha)
    exact fun _ ha => LinearMap.eqOn_span agree ha
  · intro all z
    apply (determines_iff f _).mpr le_rfl
    intro a ha
    simp only [LinearMap.add_apply,all a ha]

end
end FourierDim.Fixed
