import Conjectures.BBKQProductMonotonicity.Rect.Part09

/-!
# Kernel computation: lower half, part 10

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_30_0 : checkRange 176 30 913 320 = true := by decide +kernel

end BBKQProductMonotonicity
