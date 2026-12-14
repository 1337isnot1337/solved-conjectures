import Conjectures.FerayWordExitWeights

/-! Character growth in terms of the least number of marked letters and
the cycle count. Both orientations and all cycle types are included. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem support_character_bound (i : IrredChar (S n)) (g : S n)
    (hn : 4 * supportSize i ≤ n) (hr : 0 < supportSize i) :
    ‖i.val g‖ ≤ ((8 * (supportSize i + cycleCount g + 1)^4) ^ supportSize i : ℕ) := by
  let r := supportSize i
  let P := r + cycleCount g + 1
  let W := (4*P^3)^r
  have hd : Module.finrank ℂ i.rep ≤ (2*r)^r * n.choose r :=
    (support_dimension_upper i).trans (label_cost (a := 0) hn hr (Nat.zero_le r) le_rfl)
  have hc : Module.finrank ℂ i.rep * W ≤ n.choose r * (8*P^4)^r := by
    have h : 2*r * (4*P^3) ≤ 8*P^4 :=
      (Nat.mul_le_mul_right (4*P^3) (Nat.mul_le_mul_left 2
        (show r ≤ P by unfold P; omega))).trans_eq (by ring)
    apply (Nat.mul_le_mul_right W hd).trans
    unfold W
    rw [mul_comm ((2*r)^r), mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h r)
  have hp : (0 : ℝ) < n.choose r := by
    exact_mod_cast Nat.choose_pos (show r ≤ n by unfold r; omega)
  apply le_of_mul_le_mul_left _ hp
  apply (support_trace_bound i g).trans
  apply (mul_le_mul_of_nonneg_left (run_weight_sum g hn hr) (Nat.cast_nonneg _)).trans
  exact_mod_cast hc


end
end FerayConjugatePowerWord.Mixture
