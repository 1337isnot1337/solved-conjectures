import Conjectures.Erdos1032JoinFin

/-! Join t copies whose orders range over one interval. Each copy can contribute between zero and W additional vertices. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {m s k t W : ℕ}

theorem repeat_interval (base : ∀ j ≤ W, Available m (s+j+1)) (large : 4 ≤ m)
    (positive : 0 < t) (lim : k ≤ t*W) :
    Available m (t*s+k+1) := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    rw [Nat.succ_mul] at lim ⊢
    by_cases z : t = 0
    · subst t
      simp only [zero_mul,zero_add] at lim ⊢
      exact base _ lim
    have prev := ih (by omega) (show k-W ≤ t*W by omega)
    have last := base (min k W) (min_le_right _ _)
    have joined := prev.add last large
    rwa [show t*s+(k-W)+(s+min k W)+1 = t*s+s+k+1 by omega] at joined

theorem fill (base : ∀ j ≤ W, Available m (s+j+1)) (large : 4 ≤ m)
    (ps : 0 < s) (pt : 0 < t) (wide : s ≤ t*W)
    (room : t*s ≤ k) : Available m (k+1) := by
  have lo : t ≤ k/s := (Nat.le_div_iff_mul_le ps).mpr room
  have rem : k%s ≤ k/s*W :=
    (Nat.mod_lt _ ps).le.trans (wide.trans (Nat.mul_le_mul_right _ lo))
  have a := repeat_interval base large (pt.trans_le lo) rem
  rwa [mul_comm (k/s),Nat.div_add_mod] at a

end
end Erdos1032.Join
