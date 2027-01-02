import Conjectures.BBKQProductMonotonicity.Rect.Part20

/-!
# Kernel computation: lower half, part 21

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_33_3 : checkRange 114 33 159 127 = true := by decide +kernel

end BBKQProductMonotonicity
