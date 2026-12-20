import Conjectures.FourierSignGain
import Conjectures.FourierDepthResult

/-! The adaptive upper bound with the Boolean sign as the input function. -/

namespace FourierDim
open Project

theorem sign_depth :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
      [Fintype (Input G)] (F : Input G → ℝ), (∀ x, F x = 1 ∨ F x = -1) →
      ∃ T : Depth.Tree G, (T.depth:ℝ) ≤ C*((Pairs.support (coeff F)).card:ℝ)^(0.49975:ℝ) ∧
        Depth.Computes T F := by
  obtain ⟨C,pos,bound⟩ := adaptive
  refine ⟨C,pos,?_⟩
  intro G _ _ _ _ _ F h
  have tree := bound (coeff F) (boolean_corr (by rwa [inversion]))
  rwa [inversion] at tree

end FourierDim
