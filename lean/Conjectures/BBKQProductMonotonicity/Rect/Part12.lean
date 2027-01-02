import Conjectures.BBKQProductMonotonicity.Rect.Part11

/-!
# Kernel computation: lower half, part 12

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_31_0 : checkRange 184 31 974 263 = true := by decide +kernel

end BBKQProductMonotonicity
