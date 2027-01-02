import Conjectures.BBKQProductMonotonicity.PhiLarge1

/-!
# Kernel computation: the residues for `42 ≤ a ≤ 46` and `b ≥ 3 a`
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem phiQ_42 : phiQ 42 (3 * 42) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_43 : phiQ 43 (3 * 43) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_44 : phiQ 44 (3 * 44) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_45 : phiQ 45 (3 * 45) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_46 : phiQ 46 (3 * 46) ≤ 1 / 100000000 := by decide +kernel

end BBKQProductMonotonicity
