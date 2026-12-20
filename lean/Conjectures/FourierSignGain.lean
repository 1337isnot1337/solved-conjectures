import Conjectures.FourierSignInvert
import Conjectures.FourierProjectBoolean
import Conjectures.FourierGainResult

/-! Theorem 1 for a Boolean sign and its normalized Fourier coefficients. -/

namespace FourierDim
open Finset Filter Module Project
open scoped Classical
noncomputable section

theorem sign_gain : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    [Fintype (Input G)] (F : Input G → ℝ), (∀ x, F x = 1 ∨ F x = -1) →
    ∀ S : Finset G, S = Pairs.support (coeff F) → S.card = s →
    ∃ D : Submodule (ZMod 2) G, D ≠ ⊥ ∧ (s:ℝ)^(0.50025:ℝ) * finrank (ZMod 2) D <
      (S.card:ℝ) - (S.image D.mkQ).card := by
  filter_upwards [gain] with s result
  intro G _ _ _ _ _ F signF S supp size
  obtain ⟨D,hD⟩ := result (coeff F) S supp size (boolean_corr (by rwa [inversion]))
  refine ⟨D,?_,hD⟩
  intro zero
  have inj : Function.Injective D.mkQ := by
    intro x y eq
    have mem : x-y ∈ D := (Submodule.Quotient.mk_eq_zero D).mp
      (show D.mkQ (x-y) = 0 from by rw [map_sub,eq,sub_self])
    rw [zero,Submodule.mem_bot] at mem
    exact sub_eq_zero.mp mem
  rw [card_image_of_injective S inj,sub_self] at hD
  exact hD.not_ge (by positivity)

end
end FourierDim
