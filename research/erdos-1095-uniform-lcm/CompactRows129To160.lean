import CompactCertificateData

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows129To132_check :
    checkBatch 3063 3324 (readCompactCertificate "cert.txt" from 129 take 4) = true := by
  decide +kernel

theorem rows133To136_check :
    checkBatch 3324 3598 (readCompactCertificate "cert.txt" from 133 take 4) = true := by
  decide +kernel

theorem rows137To140_check :
    checkBatch 3598 3888 (readCompactCertificate "cert.txt" from 137 take 4) = true := by
  decide +kernel

theorem rows141To144_check :
    checkBatch 3888 4194 (readCompactCertificate "cert.txt" from 141 take 4) = true := by
  decide +kernel

theorem rows145To148_check :
    checkBatch 4194 4513 (readCompactCertificate "cert.txt" from 145 take 4) = true := by
  decide +kernel

theorem rows149To152_check :
    checkBatch 4513 4847 (readCompactCertificate "cert.txt" from 149 take 4) = true := by
  decide +kernel

theorem rows153To156_check :
    checkBatch 4847 5197 (readCompactCertificate "cert.txt" from 153 take 4) = true := by
  decide +kernel

theorem rows157To160_check :
    checkBatch 5197 5567 (readCompactCertificate "cert.txt" from 157 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
