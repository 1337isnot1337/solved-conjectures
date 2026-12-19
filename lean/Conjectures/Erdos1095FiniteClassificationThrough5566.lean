-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/FiniteClassificationThrough10247.lean
-- Lean 4.35 package port of the first 160 rows.

import Conjectures.Erdos1095FiniteClassification
import Conjectures.Erdos1095CompactRows101To128
import Conjectures.Erdos1095CompactRows129To160

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Compact

private def Covers (start stop : Nat) : Prop :=
  ∀ k : Nat, start ≤ k → k < stop → ∃ n, IsWitness k n

private theorem Covers.join {start mid stop : Nat}
    (left : Covers start mid) (right : Covers mid stop) : Covers start stop := by
  intro k hlo hhi
  by_cases hk : k < mid
  · exact left k hlo hk
  · exact right k (Nat.le_of_not_gt hk) hhi

private theorem covers_batch {start stop : Nat} {data : Batch}
    (h : checkBatch start stop data = true) : Covers start stop :=
  fun _ hlo hhi => checkBatch_sound h hlo hhi

private theorem rows101To128_cover : Covers 1608 3063 := by
  have covered1779 : Covers 1608 1779 := covers_batch rows101To104_check
  have covered1962 : Covers 1608 1962 := Covers.join covered1779 (covers_batch rows105To108_check)
  have covered2157 : Covers 1608 2157 := Covers.join covered1962 (covers_batch rows109To112_check)
  have covered2364 : Covers 1608 2364 := Covers.join covered2157 (covers_batch rows113To116_check)
  have covered2584 : Covers 1608 2584 := Covers.join covered2364 (covers_batch rows117To120_check)
  have covered2817 : Covers 1608 2817 := Covers.join covered2584 (covers_batch rows121To124_check)
  have covered3063 : Covers 1608 3063 := Covers.join covered2817 (covers_batch rows125To128_check)
  exact covered3063

private theorem rows129To160_cover : Covers 3063 5567 := by
  have covered3324 : Covers 3063 3324 := covers_batch rows129To132_check
  have covered3598 : Covers 3063 3598 := Covers.join covered3324 (covers_batch rows133To136_check)
  have covered3888 : Covers 3063 3888 := Covers.join covered3598 (covers_batch rows137To140_check)
  have covered4194 : Covers 3063 4194 := Covers.join covered3888 (covers_batch rows141To144_check)
  have covered4513 : Covers 3063 4513 := Covers.join covered4194 (covers_batch rows145To148_check)
  have covered4847 : Covers 3063 4847 := Covers.join covered4513 (covers_batch rows149To152_check)
  have covered5197 : Covers 3063 5197 := Covers.join covered4847 (covers_batch rows153To156_check)
  have covered5567 : Covers 3063 5567 := Covers.join covered5197 (covers_batch rows157To160_check)
  exact covered5567

/-- Witnesses from the original certificate at each index from 1608 through 5566. -/
theorem witness_from_1608_through_5566 {k : Nat} (hlo : 1608 ≤ k) (hhi : k ≤ 5566) :
    ∃ n, IsWitness k n :=
  (Covers.join rows101To128_cover rows129To160_cover) k hlo (by omega)

/-- The exceptions to the strict bound from 2 through 5566 are exactly 2, 3 and 6. -/
theorem witness_through_5566_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 5566) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 1607
  · exact witness_through_1607_iff hlo hk
  constructor
  · intro _
    omega
  · intro _
    exact witness_from_1608_through_5566 (by omega) hhi

end ErdosSelfridgeInterval.Compact
