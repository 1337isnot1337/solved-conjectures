import Conjectures.BBKQProductMonotonicity.Rect.Part81

/-!
# Kernel computation: lower half, part 82

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_114_0 : checkRange 298 114 226 113 = true := by decide +kernel

end BBKQProductMonotonicity
