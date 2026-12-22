import Conjectures.Erdos1032JoinRepeat

/-! At each scale, taking at least 2C copies makes the combined interval long enough to absorb the remainder modulo N−1. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {C h k : ℕ}

theorem at_scale (c : 1 ≤ C) (ph : 2 ≤ h)
    (room : (2*C*C)*(2^h*h) ≤ k)
    (witness : ∃ N W : ℕ, 2^h*h ≤ N ∧ N ≤ C*(2^h*h) ∧ 2^h*h ≤ 2*W ∧
      ∀ j : ℕ, j ≤ W → Available (2^h) (N+j)) :
    Available (2^h) (k+1) := by
  obtain ⟨N,W,lo,hi,width,base⟩ := witness
  have pm : 4 ≤ 2^h := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ph
  have pn : 2 ≤ N := ph.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2^h)).trans lo)
  have first : ∀ j ≤ W, Available (2^h) (N-1+j+1) := by
    intro j hj
    rw [show N-1+j+1=N+j by omega]
    exact base _ hj
  have budget : N-1 ≤ 2*C*W :=
    (Nat.sub_le _ _).trans (hi.trans ((Nat.mul_le_mul_left C width).trans_eq (by ring)))
  have enough : 2*C*(N-1) ≤ k :=
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hi)).trans (by rwa [← mul_assoc])
  exact fill first pm (by omega) (by omega) budget enough

end
end Erdos1032.Join
