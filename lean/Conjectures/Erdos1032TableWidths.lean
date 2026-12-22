import Conjectures.Erdos1032TableWidth
import Conjectures.Erdos1032TableBounds

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

private theorem add_width (l p a b j : ℕ) :
    l + (p + (a + j + b)) = l + (p + (a + b)) + j := by omega

theorem widths (C : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {h k H R : ℕ}, 1 ≤ h → h ≤ H → 0 < R → R ≤ C →
      H ≤ C*h → Fintype.card (Lamp k) ≤ H →
      ∃ N W : ℕ, 2^h*h ≤ N ∧ N ≤ K*(2^h*h) ∧ 2^h*h ≤ 2*W ∧
        ∀ j : ℕ, j ≤ W → ∃ w : Width H (2^h), Fintype.card (Vertex k R w) = N+j := by
  refine ⟨multiplier C,Nat.le_add_right _ _,?_⟩
  intro h k H R hp hh _ rc hc light
  let a := 2^(h-1)
  have em : 2^h = 2*a := by
    unfold a
    rw [← pow_succ',Nat.sub_add_cancel hp]
  have pa : 0 < a := Nat.pow_pos (by decide)
  have pm : 0 < 2^h := Nat.pow_pos (by decide)
  have am : a ≤ 2^h := by rw [em]; omega
  refine ⟨leastOrder k H R (2^h) a,blockCount*H*a,leastOrder_lower hh,
    leastOrder_upper pm am rc hc light,?_,?_⟩
  · exact (base_le hh).trans_eq (by rw [em]; ring)
  intro j hj
  obtain ⟨w,hw⟩ := fill_width pa em hj
  refine ⟨w,?_⟩
  rw [vertex_size,hw]
  unfold leastOrder
  exact add_width _ _ _ _ _

end
end Erdos1032
