import Conjectures.EdgePolytopeEhrhart.Checker

/-!
# Kernel runs of the verified checker below `a = 320`

Each theorem is evaluated by kernel reduction. The range is cut into pieces to bound memory.
-/

namespace EdgePolytopeEhrhart

theorem checkC_15 : checkRange checkC 105 15 = true := by decide +kernel

theorem checkC_120 : checkRange checkC 50 120 = true := by decide +kernel

theorem checkC_170 : checkRange checkC 35 170 = true := by decide +kernel

theorem checkC_205 : checkRange checkC 30 205 = true := by decide +kernel

theorem checkC_235 : checkRange checkC 25 235 = true := by decide +kernel

theorem checkC_260 : checkRange checkC 20 260 = true := by decide +kernel

theorem checkC_280 : checkRange checkC 20 280 = true := by decide +kernel

theorem checkC_300 : checkRange checkC 20 300 = true := by decide +kernel

end EdgePolytopeEhrhart
