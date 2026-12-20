import Conjectures.FourierAddressSpan
import Conjectures.FourierAddressEval
import Conjectures.FourierProjectLaw

namespace FourierDim
open Module

/-- Sharpness of the dimension bound. The address sign on m address
bits and 2^m data bits has 4^m nonzero coefficients, of full span. -/
theorem address (m : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Module (ZMod 2) G) (_ : Fintype G)
      (_ : DecidableEq G) (f : G → ℝ), (∀ x, Project.eval f x = 1 ∨ Project.eval f x = -1) ∧
      (Pairs.support f).card = 4^m ∧
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support f : Set G)) = 2^m + m := by
  classical
  let A := Fin m → ZMod 2
  let _ := Project.inputs A
  refine ⟨Address.Space A,inferInstance,inferInstance,inferInstance,inferInstance,
    Address.coeff,Address.boolean,?_⟩
  have card : Fintype.card A = 2^m := by
    simp [A,ZMod.card]
  have dim : finrank (ZMod 2) A = m := by
    rw [finrank_pi,Fintype.card_fin]
  rw [Address.count,Address.rank,card,dim,← pow_mul,mul_comm m, pow_mul]
  norm_num

end FourierDim
