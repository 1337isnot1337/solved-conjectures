import CompactCertificateData

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows65To68_check :
    checkBatch 528 612 (readCompactCertificate "cert.txt" from 65 take 4) = true := by
  decide +kernel

theorem rows69To72_check :
    checkBatch 612 704 (readCompactCertificate "cert.txt" from 69 take 4) = true := by
  decide +kernel

theorem rows73To76_check :
    checkBatch 704 804 (readCompactCertificate "cert.txt" from 73 take 4) = true := by
  decide +kernel

theorem rows77To80_check :
    checkBatch 804 913 (readCompactCertificate "cert.txt" from 77 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
