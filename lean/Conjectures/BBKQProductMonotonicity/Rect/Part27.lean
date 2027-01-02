import Conjectures.BBKQProductMonotonicity.Rect.Part26

/-!
# Kernel computation: lower half, part 27

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_35_1 : checkRange 210 35 1122 138 = true := by decide +kernel

end BBKQProductMonotonicity
