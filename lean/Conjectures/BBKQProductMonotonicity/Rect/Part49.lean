import Conjectures.BBKQProductMonotonicity.Rect.Part48

/-!
# Kernel computation: lower half, part 49

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_72_0 : checkRange 244 72 284 213 = true := by decide +kernel

end BBKQProductMonotonicity
