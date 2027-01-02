import Conjectures.BBKQProductMonotonicity.Rect.Part01

/-!
# Kernel computation: lower half, part 2

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_23_0 : checkRange 124 23 538 516 = true := by decide +kernel

theorem rect_24_0 : checkRange 131 24 586 563 = true := by decide +kernel

end BBKQProductMonotonicity
