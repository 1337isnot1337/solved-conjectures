import FiniteClassification
import CompactRows101To128
import CompactRows129To160
import CompactRows161To200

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

private theorem rows161To200_cover : Covers 5567 10248 := by
  have covered5953 : Covers 5567 5953 := covers_batch rows161To164_check
  have covered6355 : Covers 5567 6355 := Covers.join covered5953 (covers_batch rows165To168_check)
  have covered6776 : Covers 5567 6776 := Covers.join covered6355 (covers_batch rows169To172_check)
  have covered7214 : Covers 5567 7214 := Covers.join covered6776 (covers_batch rows173To176_check)
  have covered7672 : Covers 5567 7672 := Covers.join covered7214 (covers_batch rows177To180_check)
  have covered8148 : Covers 5567 8148 := Covers.join covered7672 (covers_batch rows181To184_check)
  have covered8643 : Covers 5567 8643 := Covers.join covered8148 (covers_batch rows185To188_check)
  have covered9158 : Covers 5567 9158 := Covers.join covered8643 (covers_batch rows189To192_check)
  have covered9693 : Covers 5567 9693 := Covers.join covered9158 (covers_batch rows193To196_check)
  have covered10248 : Covers 5567 10248 := Covers.join covered9693 (covers_batch rows197To200_check)
  exact covered10248

/-- Witnesses from the original certificate at each index from 1608 through 10247. -/
theorem witness_from_1608_through_10247 {k : Nat} (hlo : 1608 ≤ k) (hhi : k ≤ 10247) :
    ∃ n, IsWitness k n :=
  (Covers.join (Covers.join rows101To128_cover rows129To160_cover) rows161To200_cover) k hlo (by omega)

/-- The exceptions to the strict bound from 2 through 10247 are exactly 2, 3 and 6. -/
theorem witness_through_10247_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 10247) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 1607
  · exact witness_through_1607_iff hlo hk
  constructor
  · intro _
    omega
  · intro _
    exact witness_from_1608_through_10247 (by omega) hhi

end ErdosSelfridgeInterval.Compact
