-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/CertificateRows.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095CompactCertificateSoundness

namespace ErdosSelfridgeInterval
open Compact

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows1To7_check :
    checkBatch 7 14 (readCompactCertificate from 1 take 7) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows8To14_check :
    checkBatch 14 23 (readCompactCertificate from 8 take 7) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows15To18_check :
    checkBatch 23 36 (readCompactCertificate from 15 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows19To22_check :
    checkBatch 36 52 (readCompactCertificate from 19 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows23To26_check :
    checkBatch 52 72 (readCompactCertificate from 23 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows27To30_check :
    checkBatch 72 97 (readCompactCertificate from 27 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows31To34_check :
    checkBatch 97 126 (readCompactCertificate from 31 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows35To37_check :
    checkBatch 126 151 (readCompactCertificate from 35 take 3) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows38To40_check :
    checkBatch 151 179 (readCompactCertificate from 38 take 3) = true := by
  decide +kernel

/-- Every index from 7 to 178 has a source witness from a checked row of `cert.txt`. -/
theorem witness_from_7_through_178 {k : Nat} (hlo : 7 ≤ k) (hhi : k ≤ 178) :
    ∃ n, IsWitness k n := by
  by_cases h₁ : k < 14
  · exact checkBatch_sound rows1To7_check hlo h₁
  by_cases h₂ : k < 23
  · exact checkBatch_sound rows8To14_check (by omega) h₂
  by_cases h₃ : k < 36
  · exact checkBatch_sound rows15To18_check (by omega) h₃
  by_cases h₄ : k < 52
  · exact checkBatch_sound rows19To22_check (by omega) h₄
  by_cases h₅ : k < 72
  · exact checkBatch_sound rows23To26_check (by omega) h₅
  by_cases h₆ : k < 97
  · exact checkBatch_sound rows27To30_check (by omega) h₆
  by_cases h₇ : k < 126
  · exact checkBatch_sound rows31To34_check (by omega) h₇
  by_cases h₈ : k < 151
  · exact checkBatch_sound rows35To37_check (by omega) h₈
  exact checkBatch_sound rows38To40_check (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows41To44_check :
    checkBatch 179 221 (readCompactCertificate from 41 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows45To48_check :
    checkBatch 221 269 (readCompactCertificate from 45 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows49To52_check :
    checkBatch 269 323 (readCompactCertificate from 49 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows53To56_check :
    checkBatch 323 384 (readCompactCertificate from 53 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows57To60_check :
    checkBatch 384 452 (readCompactCertificate from 57 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows61To64_check :
    checkBatch 452 528 (readCompactCertificate from 61 take 4) = true := by
  decide +kernel

/-- Every index from 7 to 527 has a source witness from a checked row of `cert.txt`. -/
theorem witness_from_7_through_527 {k : Nat} (hlo : 7 ≤ k) (hhi : k ≤ 527) :
    ∃ n, IsWitness k n := by
  by_cases h₀ : k < 179
  · exact witness_from_7_through_178 hlo (by omega)
  by_cases h₁ : k < 221
  · exact checkBatch_sound rows41To44_check (by omega) h₁
  by_cases h₂ : k < 269
  · exact checkBatch_sound rows45To48_check (by omega) h₂
  by_cases h₃ : k < 323
  · exact checkBatch_sound rows49To52_check (by omega) h₃
  by_cases h₄ : k < 384
  · exact checkBatch_sound rows53To56_check (by omega) h₄
  by_cases h₅ : k < 452
  · exact checkBatch_sound rows57To60_check (by omega) h₅
  exact checkBatch_sound rows61To64_check (by omega) (by omega)

/-- The first 14 rows cover all indices from 7 to 22. -/
theorem witness_from_7_through_22 {k : Nat} (hlo : 7 ≤ k) (hhi : k ≤ 22) :
    ∃ n, IsWitness k n :=
  witness_from_7_through_178 hlo (by omega)

end ErdosSelfridgeInterval
