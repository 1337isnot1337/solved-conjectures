import Conjectures.BBKQProductMonotonicity.Rect.Part05

/-!
# Kernel computation: lower half, part 6

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_28_0 : checkRange 161 28 796 527 = true := by decide +kernel

end BBKQProductMonotonicity
