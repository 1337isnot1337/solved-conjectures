import Conjectures.EdgePolytopeEhrhart.Checker

/-!
# Kernel runs of the verified checker below `a = 320`

Each theorem is evaluated by kernel reduction. The range is cut into pieces to bound memory.
-/

namespace EdgePolytopeEhrhart

theorem checkD_14 : checkRange checkD 106 14 = true := by decide +kernel

theorem checkD_120 : checkRange checkD 50 120 = true := by decide +kernel

theorem checkD_170 : checkRange checkD 35 170 = true := by decide +kernel

theorem checkD_205 : checkRange checkD 30 205 = true := by decide +kernel

theorem checkD_235 : checkRange checkD 25 235 = true := by decide +kernel

theorem checkD_260 : checkRange checkD 20 260 = true := by decide +kernel

theorem checkD_280 : checkRange checkD 20 280 = true := by decide +kernel

theorem checkD_300 : checkRange checkD 20 300 = true := by decide +kernel

end EdgePolytopeEhrhart
