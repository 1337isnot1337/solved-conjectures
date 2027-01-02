import Conjectures.BBKQProductMonotonicity.Rect.Part18

/-!
# Kernel computation: lower half, part 19

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_33_1 : checkRange 191 33 918 250 = true := by decide +kernel

end BBKQProductMonotonicity
