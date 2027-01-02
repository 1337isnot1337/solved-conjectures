import Conjectures.BBKQProductMonotonicity.Rect.Part02

/-!
# Kernel computation: lower half, part 3

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_25_0 : checkRange 139 25 635 611 = true := by decide +kernel

end BBKQProductMonotonicity
