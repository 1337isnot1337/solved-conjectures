import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `1575 ≤ ρ < 1890`
-/

namespace JinNebel.KB

theorem ebCheck10_s5 : ebCheckSlice 10 2520 123 Ebd10 1575 315 = true := by decide +kernel

end JinNebel.KB
