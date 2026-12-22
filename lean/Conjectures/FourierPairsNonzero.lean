import Conjectures.FourierPairsUnique

/-! The six pair frequencies of a four-set are distinct when its sum is nonzero. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]
variable {a b c d : G}

omit [Module (ZMod 2) G] [DecidableEq G] in
private theorem share (z b : G) (h : a ≠ c) : z+a+b ≠ z+b+c := by
  rw [swap z b c]
  exact fun e => h (add_left_cancel (add_right_cancel e))

omit [DecidableEq G] in
private theorem opposite (z : G) (h : a+b+c+d ≠ 0) : z+a+b ≠ z+c+d := by
  intro e
  apply h
  rw [← difference z a b c d,e,twice]

theorem sum_six (z : G) (sep : separate (a,b,c,d)) (h : a+b+c+d ≠ 0) (f : G → ℝ) :
    (∑ i ∈ six z a b c d, f i) =
    f (z+a+b) + (f (z+a+c) + (f (z+a+d) + (f (z+b+c) + (f (z+b+d) + f (z+c+d))))) := by
  change a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d at sep
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := sep
  have h₂ : a+c+b+d ≠ 0 := by rwa [swap a c b]
  have h₃ : a+d+b+c ≠ 0 := by rwa [swap a d b,swap (a+b) d c]
  simp [six,sum_insert,ab,ac,bc,bd,cd,share z b ac,share z b ad,share z c ad,
    share z c bd,opposite z h,opposite z h₂,opposite z h₃]

end
end FourierDim.Pairs
