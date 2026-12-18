-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/CompactRows101To128.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095CompactCertificateData

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows101To104_check :
    checkBatch 1608 1779 (readCompactCertificate from 101 take 4) = true := by
  decide +kernel

theorem rows105To108_check :
    checkBatch 1779 1962 (readCompactCertificate from 105 take 4) = true := by
  decide +kernel

theorem rows109To112_check :
    checkBatch 1962 2157 (readCompactCertificate from 109 take 4) = true := by
  decide +kernel

theorem rows113To116_check :
    checkBatch 2157 2364 (readCompactCertificate from 113 take 4) = true := by
  decide +kernel

theorem rows117To120_check :
    checkBatch 2364 2584 (readCompactCertificate from 117 take 4) = true := by
  decide +kernel

theorem rows121To124_check :
    checkBatch 2584 2817 (readCompactCertificate from 121 take 4) = true := by
  decide +kernel

theorem rows125To128_check :
    checkBatch 2817 3063 (readCompactCertificate from 125 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
