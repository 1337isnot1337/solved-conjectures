import Conjectures.BBKQProductMonotonicity.Rect.Part17

/-!
# Kernel computation: lower half, part 18

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_33_0 : checkRange 200 33 1103 185 = true := by decide +kernel

end BBKQProductMonotonicity
