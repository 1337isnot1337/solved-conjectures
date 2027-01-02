import Conjectures.BBKQProductMonotonicity.Rect.Part69

/-!
# Kernel computation: lower half, part 70

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_102_0 : checkRange 265 102 202 101 = true := by decide +kernel

end BBKQProductMonotonicity
