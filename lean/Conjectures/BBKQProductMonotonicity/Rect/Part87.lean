import Conjectures.BBKQProductMonotonicity.Rect.Part86

/-!
# Kernel computation: lower half, part 87

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_117_1 : checkRange 233 117 131 15 = true := by decide +kernel

end BBKQProductMonotonicity
