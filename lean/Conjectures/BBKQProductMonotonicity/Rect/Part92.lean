import Conjectures.BBKQProductMonotonicity.Rect.Part91

/-!
# Kernel computation: lower half, part 92

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_120_0 : checkRange 314 120 238 83 = true := by decide +kernel

end BBKQProductMonotonicity
