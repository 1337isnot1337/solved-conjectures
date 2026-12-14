import Conjectures.JinNebel.KernelCert.K9Header

/-!
# §4, (B3) run: `b = 9` column slice `420 ≤ ρ < 840`
-/

namespace JinNebel.KB

theorem ebCheck9_s1 : ebCheckSlice 9 2520 110 Ebd9 420 420 = true := by decide +kernel

end JinNebel.KB
