import Conjectures.BBKQProductMonotonicity.Rect.Part25

/-!
# Kernel computation: lower half, part 26

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_35_0 : checkRange 215 35 1240 118 = true := by decide +kernel

end BBKQProductMonotonicity
