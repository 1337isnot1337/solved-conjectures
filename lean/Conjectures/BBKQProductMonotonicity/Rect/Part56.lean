import Conjectures.BBKQProductMonotonicity.Rect.Part55

/-!
# Kernel computation: lower half, part 56

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_78_1 : checkRange 145 78 80 3 = true := by decide +kernel

end BBKQProductMonotonicity
