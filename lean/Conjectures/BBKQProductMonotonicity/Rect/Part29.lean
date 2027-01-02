import Conjectures.BBKQProductMonotonicity.Rect.Part28

/-!
# Kernel computation: lower half, part 29

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_35_3 : checkRange 195 35 816 230 = true := by decide +kernel

end BBKQProductMonotonicity
