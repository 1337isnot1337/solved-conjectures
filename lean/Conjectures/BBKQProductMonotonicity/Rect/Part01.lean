import Conjectures.BBKQProductMonotonicity.Programs

/-!
# Kernel computation: lower half, part 1

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_16_0 : checkRange 76 16 262 247 = true := by decide +kernel

theorem rect_17_0 : checkRange 82 17 295 279 = true := by decide +kernel

theorem rect_18_0 : checkRange 89 18 331 314 = true := by decide +kernel

theorem rect_19_0 : checkRange 96 19 368 350 = true := by decide +kernel

theorem rect_20_0 : checkRange 103 20 408 389 = true := by decide +kernel

theorem rect_21_0 : checkRange 110 21 449 429 = true := by decide +kernel

theorem rect_22_0 : checkRange 117 22 493 472 = true := by decide +kernel

end BBKQProductMonotonicity
