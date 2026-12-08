import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `1260 ≤ ρ < 1575`
-/

namespace JinNebel.KB

theorem ebCheck10_s4 : ebCheckSlice 10 2520 123 Ebd10 1260 315 = true := by decide +kernel

end JinNebel.KB
