import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `0 ≤ ρ < 315`
-/

namespace JinNebel.KB

theorem ebCheck10_s0 : ebCheckSlice 10 2520 123 Ebd10 0 315 = true := by decide +kernel

end JinNebel.KB
