import Conjectures.FourierIterDimension
import Conjectures.FourierProjectResult

namespace FourierDim
open Module

/-- The nonadaptive dimension assertion of Theorem 2, in coefficient
form. Only the nonzero-shift correlation identities are required. -/
theorem dimension :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ), (∀ t, t ≠ 0 → ∑ x, f x * f (x+t) = 0) →
    (finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support f : Set G)):ℝ) ≤
      C * Real.sqrt (Pairs.support f).card := by
  classical
  obtain ⟨C,pos,bound⟩ := Iter.dimension_of_projection
  exact ⟨C,pos,fun f corr => bound (Pairs.support f) (fun A => Project.exists_large corr A)⟩

end FourierDim
