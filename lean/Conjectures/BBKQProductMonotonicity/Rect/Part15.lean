import Conjectures.BBKQProductMonotonicity.Rect.Part14

/-!
# Kernel computation: lower half, part 15

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_32_0 : checkRange 192 32 1038 219 = true := by decide +kernel

end BBKQProductMonotonicity
