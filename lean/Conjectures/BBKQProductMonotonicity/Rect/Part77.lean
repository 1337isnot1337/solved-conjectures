import Conjectures.BBKQProductMonotonicity.Rect.Part76

/-!
# Kernel computation: lower half, part 77

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_109_0 : checkRange 284 109 216 108 = true := by decide +kernel

end BBKQProductMonotonicity
