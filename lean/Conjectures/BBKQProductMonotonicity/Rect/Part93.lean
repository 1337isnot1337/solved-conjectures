import Conjectures.BBKQProductMonotonicity.Rect.Part92

/-!
# Kernel computation: lower half, part 93

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_120_1 : checkRange 257 120 155 36 = true := by decide +kernel

end BBKQProductMonotonicity
