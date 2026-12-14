import Conjectures.JinNebel.KernelCert.K9Header

/-!
# §4, (B3) run: `b = 9` column slice `2100 ≤ ρ < 2520`
-/

namespace JinNebel.KB

theorem ebCheck9_s5 : ebCheckSlice 9 2520 110 Ebd9 2100 420 = true := by decide +kernel

end JinNebel.KB
