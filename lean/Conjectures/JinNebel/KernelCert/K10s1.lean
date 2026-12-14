import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `315 ≤ ρ < 630`
-/

namespace JinNebel.KB

theorem ebCheck10_s1 : ebCheckSlice 10 2520 123 Ebd10 315 315 = true := by decide +kernel

end JinNebel.KB
