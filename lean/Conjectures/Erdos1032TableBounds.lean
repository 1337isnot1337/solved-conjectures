import Conjectures.Erdos1032TableCard
import Mathlib.Tactic.Ring

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

def leastOrder (k H R m a : ℕ) :=
  Fintype.card (Lamp k) + ((panelCount * H * R * m + panelCount * H * R * m) +
    (blockCount * H * a + blockCount * H * m))

def multiplier (C : ℕ) := 1 + (C + ((panelCount * C * C + panelCount * C * C) +
  (blockCount * C + blockCount * C)))

theorem blockCount_pos : 1 ≤ blockCount := by
  unfold blockCount
  exact Nat.mul_pos Fintype.card_pos Fintype.card_pos

theorem base_le {h : ℕ} (hh : h ≤ H) : m*h ≤ blockCount*H*m := by
  rw [mul_comm m]
  exact Nat.mul_le_mul_right _ (hh.trans (Nat.le_mul_of_pos_left H blockCount_pos))

theorem leastOrder_lower {h a : ℕ} (hh : h ≤ H) : m*h ≤ leastOrder k H R m a := by
  unfold leastOrder
  exact (base_le hh).trans ((Nat.le_add_left _ _).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

theorem leastOrder_upper {h a C : ℕ} (hm : 0 < m) (am : a ≤ m) (rc : R ≤ C)
    (hc : H ≤ C*h) (light : Fintype.card (Lamp k) ≤ H) :
    leastOrder k H R m a ≤ multiplier C * (m*h) := by
  have lamp : Fintype.card (Lamp k) ≤ C*(m*h) :=
    (light.trans hc).trans (Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ hm))
  have panel : panelCount * H * R * m ≤ panelCount * C * C * (m*h) :=
    (Nat.mul_le_mul_right m (Nat.mul_le_mul (Nat.mul_le_mul_left panelCount hc) rc)).trans_eq
      (by ring)
  have block : blockCount * H * m ≤ blockCount * C * (m*h) :=
    (Nat.mul_le_mul_right m (Nat.mul_le_mul_left blockCount hc)).trans_eq (by ring)
  have small := (Nat.mul_le_mul_left (blockCount * H) am).trans block
  unfold leastOrder multiplier
  refine (Nat.add_le_add lamp (Nat.add_le_add (Nat.add_le_add panel panel)
    (Nat.add_le_add small block))).trans ?_
  simp only [Nat.add_mul]
  exact Nat.le_add_left _ _

end
end Erdos1032
