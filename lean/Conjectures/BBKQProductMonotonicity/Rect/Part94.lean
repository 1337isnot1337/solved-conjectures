import Conjectures.BBKQProductMonotonicity.Rect.Part93

/-!
# Kernel computation: lower half, part 94

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_37_e : checkRange 129 37 178 34 = true := by decide +kernel

theorem rect_38_e : checkRange 130 38 174 26 = true := by decide +kernel

theorem rect_39_e : checkRange 131 39 169 17 = true := by decide +kernel

theorem rect_40_e : checkRange 133 40 165 9 = true := by decide +kernel

theorem rect_41_e : checkRange 134 41 161 1 = true := by decide +kernel

end BBKQProductMonotonicity
