-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/CompactRowsMore.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095CompactRows

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows81To84_check :
    checkBatch 913 1032 (readCompactCertificate from 81 take 4) = true := by
  decide +kernel

theorem rows85To88_check :
    checkBatch 1032 1160 (readCompactCertificate from 85 take 4) = true := by
  decide +kernel

theorem rows89To92_check :
    checkBatch 1160 1299 (readCompactCertificate from 89 take 4) = true := by
  decide +kernel

theorem rows93To96_check :
    checkBatch 1299 1448 (readCompactCertificate from 93 take 4) = true := by
  decide +kernel

theorem rows97To100_check :
    checkBatch 1448 1608 (readCompactCertificate from 97 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
