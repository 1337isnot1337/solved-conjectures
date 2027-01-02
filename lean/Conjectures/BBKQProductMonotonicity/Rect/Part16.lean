import Conjectures.BBKQProductMonotonicity.Rect.Part15

/-!
# Kernel computation: lower half, part 16

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_32_1 : checkRange 181 32 819 334 = true := by decide +kernel

end BBKQProductMonotonicity
