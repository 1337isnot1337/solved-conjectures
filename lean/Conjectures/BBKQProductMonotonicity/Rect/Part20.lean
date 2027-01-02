import Conjectures.BBKQProductMonotonicity.Rect.Part19

/-!
# Kernel computation: lower half, part 20

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_33_2 : checkRange 177 33 668 509 = true := by decide +kernel

end BBKQProductMonotonicity
