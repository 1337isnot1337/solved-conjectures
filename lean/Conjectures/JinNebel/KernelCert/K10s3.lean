import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `945 ≤ ρ < 1260`
-/

namespace JinNebel.KB

theorem ebCheck10_s3 : ebCheckSlice 10 2520 123 Ebd10 945 315 = true := by decide +kernel

end JinNebel.KB
