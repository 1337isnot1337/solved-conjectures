import Conjectures.BBKQProductMonotonicity.Rect.Part62

/-!
# Kernel computation: lower half, part 63

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_90_0 : checkRange 232 90 178 89 = true := by decide +kernel

theorem rect_91_0 : checkRange 235 91 180 90 = true := by decide +kernel

end BBKQProductMonotonicity
