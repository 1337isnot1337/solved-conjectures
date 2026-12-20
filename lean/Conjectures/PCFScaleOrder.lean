import Conjectures.PCFScaleTime

/-! The last processed slot comes after both benchmark times. -/

namespace PCF
open Real Filter

namespace Parameters

variable {q m r R : ℕ} {α ε : ℝ}

theorem time_order (hp : 0 < R) (h : 1-(r:ℝ)/R ≤ 1-(q:ℝ)/R) : q ≤ r := by
  have pos : (0:ℝ) < R := by exact_mod_cast hp
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right pos).mp (by linarith))

theorem order (ha : 0 < α) (hs : α ≤ 1/10000)
    (hp : 0 < R) (hq : 1-(q:ℝ)/R = 1/10000)
    (hm : 1-(m:ℝ)/R = α^3/1000) (hr : 1-(r:ℝ)/R = α^1024) :
    q ≤ r ∧ m ≤ r := by
  have a1 : α ≤ 1 := by linarith
  have a4 : α^1024 ≤ α^4 := pow_le_pow_of_le_one ha.le a1 (by decide)
  have c : α^4 ≤ α^3/1000 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show α ≤ 1/1000 by linarith)
      (pow_nonneg ha.le 3)]
  constructor
  · apply time_order hp
    rw [hr,hq]
    exact (pow_le_of_le_one ha.le a1 (by decide : 1024 ≠ 0)).trans hs
  apply time_order hp
  rw [hr,hm]
  exact a4.trans c

end Parameters
end PCF
