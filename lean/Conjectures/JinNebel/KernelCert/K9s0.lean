import Conjectures.JinNebel.KernelCert.K9Header

/-!
# §4, (B3) run: `b = 9` column slice `0 ≤ ρ < 420`
-/

namespace JinNebel.KB

theorem ebCheck9_s0 : ebCheckSlice 9 2520 110 Ebd9 0 420 = true := by decide +kernel

end JinNebel.KB
