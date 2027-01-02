import Conjectures.BBKQProductMonotonicity.Rect.Part04

/-!
# Kernel computation: lower half, part 5

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_27_0 : checkRange 154 27 740 714 = true := by decide +kernel

end BBKQProductMonotonicity
