import CompactRows

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows81To84_check :
    checkBatch 913 1032 (readCompactCertificate "cert.txt" from 81 take 4) = true := by
  decide +kernel

theorem rows85To88_check :
    checkBatch 1032 1160 (readCompactCertificate "cert.txt" from 85 take 4) = true := by
  decide +kernel

theorem rows89To92_check :
    checkBatch 1160 1299 (readCompactCertificate "cert.txt" from 89 take 4) = true := by
  decide +kernel

theorem rows93To96_check :
    checkBatch 1299 1448 (readCompactCertificate "cert.txt" from 93 take 4) = true := by
  decide +kernel

theorem rows97To100_check :
    checkBatch 1448 1608 (readCompactCertificate "cert.txt" from 97 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
