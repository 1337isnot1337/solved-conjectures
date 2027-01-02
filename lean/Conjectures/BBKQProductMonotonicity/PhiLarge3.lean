import Conjectures.BBKQProductMonotonicity.PhiLarge2

/-!
# Kernel computation: the residues for `47 ≤ a ≤ 50` and `b ≥ 3 a`
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem phiQ_47 : phiQ 47 (3 * 47) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_48 : phiQ 48 (3 * 48) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_49 : phiQ 49 (3 * 49) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_50 : phiQ 50 (3 * 50) ≤ 1 / 100000000 := by decide +kernel

end BBKQProductMonotonicity
