import Conjectures.BinomialSidonEquation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The two sides pair positions reflected across the middle of the binomial row. -/
namespace BinomialSidon

set_option maxHeartbeats 1500000 in
def splitSix : Split 6 six where
  left := ![0,4,2]
  right := ![5,1,3]
  cover := by decide
  combine := by
    intro x y
    refine ⟨![x 0,y 1,x 2,y 2,x 1,y 0],?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl
  equation := by
    intro x
    rw [← Int.ofNat_inj]
    norm_num [form,Equation,Fin.sum_univ_succ,next,six,binary,Nat.choose]
    constructor <;> intro h <;> linarith

set_option maxHeartbeats 1500000 in
def splitTen : Split 10 ten where
  left := ![0,8,2,6,4]
  right := ![9,1,7,3,5]
  cover := by decide
  combine := by
    intro x y
    refine ⟨![x 0,y 1,x 2,y 3,x 4,y 4,x 3,y 2,x 1,y 0],?_,?_⟩ <;>
      funext i <;> fin_cases i <;> rfl
  equation := by
    intro x
    rw [← Int.ofNat_inj]
    norm_num [form,Equation,Fin.sum_univ_succ,next,ten,binary,Nat.choose]
    constructor <;> intro h <;> linarith

end BinomialSidon
