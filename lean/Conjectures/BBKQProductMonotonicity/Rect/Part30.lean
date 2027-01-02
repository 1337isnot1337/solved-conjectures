import Conjectures.BBKQProductMonotonicity.Rect.Part29

/-!
# Kernel computation: lower half, part 30

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_35_4 : checkRange 179 35 586 552 = true := by decide +kernel

end BBKQProductMonotonicity
