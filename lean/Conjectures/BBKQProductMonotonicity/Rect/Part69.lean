import Conjectures.BBKQProductMonotonicity.Rect.Part68

/-!
# Kernel computation: lower half, part 69

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_101_0 : checkRange 262 101 200 100 = true := by decide +kernel

end BBKQProductMonotonicity
