-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/CompactRows.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095CompactCertificateData

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows65To68_check :
    checkBatch 528 612 (readCompactCertificate from 65 take 4) = true := by
  decide +kernel

theorem rows69To72_check :
    checkBatch 612 704 (readCompactCertificate from 69 take 4) = true := by
  decide +kernel

theorem rows73To76_check :
    checkBatch 704 804 (readCompactCertificate from 73 take 4) = true := by
  decide +kernel

theorem rows77To80_check :
    checkBatch 804 913 (readCompactCertificate from 77 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
