import Conjectures.BBKQProductMonotonicity.Rect.Part58

/-!
# Kernel computation: lower half, part 59

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_80_0 : checkRange 272 80 316 186 = true := by decide +kernel

end BBKQProductMonotonicity
