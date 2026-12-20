import Conjectures.FourierSignGain
import Conjectures.FourierIterResult

/-! The dimension estimate for Boolean signs, with a single constant
independent of the binary vector space and the values of the coefficients. -/

namespace FourierDim
open Module Project

theorem sign_dimension :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
      [Fintype (Input G)] (F : Input G → ℝ), (∀ x, F x = 1 ∨ F x = -1) →
      (finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support (coeff F) : Set G)):ℝ)
        ≤ C * Real.sqrt (Pairs.support (coeff F)).card := by
  obtain ⟨C,pos,bound⟩ := dimension
  exact ⟨C,pos,fun F h => bound (coeff F) (boolean_corr (by rwa [inversion]))⟩

end FourierDim
