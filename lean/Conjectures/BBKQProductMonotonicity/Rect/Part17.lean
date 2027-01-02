import Conjectures.BBKQProductMonotonicity.Rect.Part16

/-!
# Kernel computation: lower half, part 17

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_32_2 : checkRange 158 32 485 454 = true := by decide +kernel

end BBKQProductMonotonicity
