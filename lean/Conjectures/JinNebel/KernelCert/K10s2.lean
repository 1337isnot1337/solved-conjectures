import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `630 ≤ ρ < 945`
-/

namespace JinNebel.KB

theorem ebCheck10_s2 : ebCheckSlice 10 2520 123 Ebd10 630 315 = true := by decide +kernel

end JinNebel.KB
