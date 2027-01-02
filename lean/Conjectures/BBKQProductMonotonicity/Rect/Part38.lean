import Conjectures.BBKQProductMonotonicity.Rect.Part37

/-!
# Kernel computation: lower half, part 38

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_49_0 : checkRange 162 49 192 144 = true := by decide +kernel

theorem rect_50_0 : checkRange 165 50 196 147 = true := by decide +kernel

theorem rect_51_0 : checkRange 169 51 200 150 = true := by decide +kernel

theorem rect_52_0 : checkRange 172 52 204 153 = true := by decide +kernel

theorem rect_53_0 : checkRange 176 53 208 156 = true := by decide +kernel

end BBKQProductMonotonicity
