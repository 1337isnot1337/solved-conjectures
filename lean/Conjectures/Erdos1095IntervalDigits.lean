-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/IntervalDigits.lean
-- Lean 4.35 package port.

import Init

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- The verifier's upper bound for the residues of an integer interval. -/
def intervalResidueUpper (base lower upper : Nat) : Nat :=
  if lower / base = upper / base then upper % base else base - 1

/-- Every residue in the interval is bounded by the value computed from its endpoints. -/
theorem mod_le_intervalResidueUpper {base lower upper value : Nat}
    (hbase : 0 < base) (hlower : lower ≤ value) (hupper : value ≤ upper) :
    value % base ≤ intervalResidueUpper base lower upper := by
  unfold intervalResidueUpper
  split
  next hsame =>
    have hleft : lower / base ≤ value / base := Nat.div_le_div_right hlower
    have hright : value / base ≤ upper / base := Nat.div_le_div_right hupper
    have hquot : value / base = upper / base := by omega
    have hvalue := Nat.mod_add_div value base
    rw [hquot] at hvalue
    have hend := Nat.mod_add_div upper base
    omega
  next =>
    have hrem := Nat.mod_lt value hbase
    omega

/-- Apply the interval bound at any base-`base` digit position. -/
theorem digit_le_intervalResidueUpper {base lower upper value : Nat}
    (hbase : 0 < base) (hlower : lower ≤ value) (hupper : value ≤ upper)
    (position : Nat) :
    (value / base ^ position) % base ≤
      intervalResidueUpper base (lower / base ^ position) (upper / base ^ position) :=
  mod_le_intervalResidueUpper hbase (Nat.div_le_div_right hlower) (Nat.div_le_div_right hupper)

private def lcmThrough (k : Nat) : Nat := (List.range' 1 k).foldl Nat.lcm 1

private def firstIntervalNumerator : Nat := 13 * lcmThrough 22 * (2 * 3 * 5 * 7)

/-- The first certificate row with more than one index is `B 20 22 7 13 13`. -/
def firstIntervalWitness : Nat := firstIntervalNumerator / (13 * 17 * 19) - 1

theorem firstIntervalWitness_bounds :
    firstIntervalNumerator % (13 * 17 * 19) = 0 ∧
    22 + 1 < firstIntervalWitness ∧ firstIntervalWitness < lcmThrough 20 := by
  decide

private theorem firstIntervalEndpointTest : ∀ (base : Fin 23) (position : Fin 5),
    base.val ∈ [2, 3, 5, 7, 11, 13, 17, 19] →
      intervalResidueUpper base.val (20 / base.val ^ position.val)
          (22 / base.val ^ position.val) ≤
        (firstIntervalWitness / base.val ^ position.val) % base.val := by
  decide

/-- The first interval witness dominates every digit in the listed bases for every index
in `[20, 22]`. Positions from five onward give zero digits for the interval. -/
theorem firstIntervalWitness_digits {base position k : Nat}
    (hbase : base ∈ [2, 3, 5, 7, 11, 13, 17, 19]) (hlo : 20 ≤ k) (hhi : k ≤ 22) :
    (k / base ^ position) % base ≤ (firstIntervalWitness / base ^ position) % base := by
  have hbaseMin : 2 ≤ base := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    omega
  have hbaseMax : base < 23 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    omega
  by_cases hposition : position < 5
  · exact Nat.le_trans (digit_le_intervalResidueUpper (by omega) hlo hhi position)
      (firstIntervalEndpointTest ⟨base, hbaseMax⟩ ⟨position, hposition⟩ hbase)
  · have hpow : 32 ≤ base ^ position :=
      Nat.le_trans (Nat.pow_le_pow_left hbaseMin 5) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt (show k < base ^ position by omega), Nat.zero_mod]
    exact Nat.zero_le _

/-- Truncating at a power of the base preserves lower digits and clears the others. -/
theorem truncatedDigit_le (n p fuel position : Nat) (hp : 0 < p) :
    ((n % p ^ fuel) / p ^ position) % p ≤ (n / p ^ position) % p := by
  by_cases hj : position < fuel
  · have hsplit : p ^ fuel = p ^ position * p ^ (fuel - position) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    have hdvd : p ∣ p ^ (fuel - position) := by
      have hexp : fuel - position = (fuel - position - 1) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    rw [hsplit, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd]
    exact Nat.le_refl _
  · have hsmall : n % p ^ fuel < p ^ position :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos hp)) (Nat.pow_le_pow_right hp (by omega))
    rw [Nat.div_eq_of_lt hsmall, Nat.zero_mod]
    exact Nat.zero_le _

end ErdosSelfridgeInterval
