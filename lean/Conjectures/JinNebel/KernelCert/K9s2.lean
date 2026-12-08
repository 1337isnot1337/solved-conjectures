import Conjectures.JinNebel.KernelCert.K9Header

/-!
# §4, (B3) run: `b = 9` column slice `840 ≤ ρ < 1260`
-/

namespace JinNebel.KB

theorem ebCheck9_s2 : ebCheckSlice 9 2520 110 Ebd9 840 420 = true := by decide +kernel

end JinNebel.KB
