import Conjectures.BBKQProductMonotonicity.PhiBound

/-!
# Kernel computation: the residues for `37 ≤ a ≤ 41` and `b ≥ 3 a`
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem phiQ_37 : phiQ 37 (3 * 37) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_38 : phiQ 38 (3 * 38) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_39 : phiQ 39 (3 * 39) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_40 : phiQ 40 (3 * 40) ≤ 1 / 100000000 := by decide +kernel

theorem phiQ_41 : phiQ 41 (3 * 41) ≤ 1 / 100000000 := by decide +kernel

end BBKQProductMonotonicity
