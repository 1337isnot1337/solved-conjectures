import Conjectures.BBKQProductMonotonicity.Rect.Part23

/-!
# Kernel computation: lower half, part 24

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_34_2 : checkRange 191 34 828 279 = true := by decide +kernel

end BBKQProductMonotonicity
