import Conjectures.JinNebel.KernelCert.K9Header

/-!
# §4, (B3) run: `b = 9` column slice `1680 ≤ ρ < 2100`
-/

namespace JinNebel.KB

theorem ebCheck9_s4 : ebCheckSlice 9 2520 110 Ebd9 1680 420 = true := by decide +kernel

end JinNebel.KB
