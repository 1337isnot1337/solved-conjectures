import Conjectures.BBKQProductMonotonicity.Rect.Part24

/-!
# Kernel computation: lower half, part 25

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_34_3 : checkRange 172 34 549 516 = true := by decide +kernel

end BBKQProductMonotonicity
