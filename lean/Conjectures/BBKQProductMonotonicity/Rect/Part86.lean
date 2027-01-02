import Conjectures.BBKQProductMonotonicity.Rect.Part85

/-!
# Kernel computation: lower half, part 86

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_117_0 : checkRange 306 117 232 101 = true := by decide +kernel

end BBKQProductMonotonicity
