import CompactCertificateData

namespace ErdosSelfridgeInterval.Compact

section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem rows161To164_check :
    checkBatch 5567 5953
      (readCompactCertificate "cert.txt" from 161 take 4) = true := by
  decide +kernel

theorem rows165To168_check :
    checkBatch 5953 6355
      (readCompactCertificate "cert.txt" from 165 take 4) = true := by
  decide +kernel

theorem rows169To172_check :
    checkBatch 6355 6776
      (readCompactCertificate "cert.txt" from 169 take 4) = true := by
  decide +kernel

theorem rows173To176_check :
    checkBatch 6776 7214
      (readCompactCertificate "cert.txt" from 173 take 4) = true := by
  decide +kernel

theorem rows177To180_check :
    checkBatch 7214 7672
      (readCompactCertificate "cert.txt" from 177 take 4) = true := by
  decide +kernel

theorem rows181To184_check :
    checkBatch 7672 8148
      (readCompactCertificate "cert.txt" from 181 take 4) = true := by
  decide +kernel

theorem rows185To188_check :
    checkBatch 8148 8643
      (readCompactCertificate "cert.txt" from 185 take 4) = true := by
  decide +kernel

theorem rows189To192_check :
    checkBatch 8643 9158
      (readCompactCertificate "cert.txt" from 189 take 4) = true := by
  decide +kernel

theorem rows193To196_check :
    checkBatch 9158 9693
      (readCompactCertificate "cert.txt" from 193 take 4) = true := by
  decide +kernel

theorem rows197To200_check :
    checkBatch 9693 10248
      (readCompactCertificate "cert.txt" from 197 take 4) = true := by
  decide +kernel

end

end ErdosSelfridgeInterval.Compact
