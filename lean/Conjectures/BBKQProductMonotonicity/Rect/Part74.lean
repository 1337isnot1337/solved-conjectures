import Conjectures.BBKQProductMonotonicity.Rect.Part73

/-!
# Kernel computation: lower half, part 74

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_106_0 : checkRange 276 106 210 105 = true := by decide +kernel

end BBKQProductMonotonicity
