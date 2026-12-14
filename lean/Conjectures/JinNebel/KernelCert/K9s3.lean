import Conjectures.JinNebel.KernelCert.K9Header

/-!
# §4, (B3) run: `b = 9` column slice `1260 ≤ ρ < 1680`
-/

namespace JinNebel.KB

theorem ebCheck9_s3 : ebCheckSlice 9 2520 110 Ebd9 1260 420 = true := by decide +kernel

end JinNebel.KB
