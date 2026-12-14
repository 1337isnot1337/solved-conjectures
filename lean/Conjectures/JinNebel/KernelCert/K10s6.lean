import Conjectures.JinNebel.KernelCert.K10Header

/-!
# §4, (B3) run: `b = 10` column slice `1890 ≤ ρ < 2205`
-/

namespace JinNebel.KB

theorem ebCheck10_s6 : ebCheckSlice 10 2520 123 Ebd10 1890 315 = true := by decide +kernel

end JinNebel.KB
