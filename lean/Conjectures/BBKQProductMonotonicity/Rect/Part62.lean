import Conjectures.BBKQProductMonotonicity.Rect.Part61

/-!
# Kernel computation: lower half, part 62

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_87_0 : checkRange 224 87 172 86 = true := by decide +kernel

theorem rect_88_0 : checkRange 227 88 174 87 = true := by decide +kernel

theorem rect_89_0 : checkRange 229 89 176 88 = true := by decide +kernel

end BBKQProductMonotonicity
