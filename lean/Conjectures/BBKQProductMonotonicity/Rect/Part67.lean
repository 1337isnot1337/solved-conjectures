import Conjectures.BBKQProductMonotonicity.Rect.Part66

/-!
# Kernel computation: lower half, part 67

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_98_0 : checkRange 254 98 194 97 = true := by decide +kernel

theorem rect_99_0 : checkRange 257 99 196 98 = true := by decide +kernel

end BBKQProductMonotonicity
