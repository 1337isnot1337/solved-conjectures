import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `2205 ≤ ρ < 2520`
-/

namespace JinNebel.KB

theorem ebCheck10_s7 : ebCheckSlice 10 2520 123 Ebd10 2205 315 = true := by decide +kernel

end JinNebel.KB
