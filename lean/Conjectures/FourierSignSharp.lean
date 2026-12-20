import Conjectures.FourierSignInvert
import Conjectures.FourierAddressResult

/-! Matching examples for every address length, using the same transform
as the upper bound. -/

namespace FourierDim
open Module Project

theorem sign_sharp (m : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Module (ZMod 2) G) (_ : Fintype G)
      (_ : DecidableEq G) (_ : Fintype (Input G)) (F : Input G → ℝ),
      (∀ x, F x = 1 ∨ F x = -1) ∧ (Pairs.support (coeff F)).card = 4^m ∧
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support (coeff F) : Set G)) =
        2^m + m := by
  obtain ⟨G,ag,modG,fg,dg,f,h,card,rank⟩ := address m
  let _ := inputs G
  exact ⟨G,ag,modG,fg,dg,inputs G,eval f,h,by rwa [recover],by rwa [recover]⟩

end FourierDim
