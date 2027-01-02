import Conjectures.BBKQProductMonotonicity.Rect.Part54

/-!
# Kernel computation: lower half, part 55

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_78_0 : checkRange 265 78 308 228 = true := by decide +kernel

end BBKQProductMonotonicity
