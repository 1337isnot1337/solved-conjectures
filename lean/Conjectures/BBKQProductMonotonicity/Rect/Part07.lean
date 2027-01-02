import Conjectures.BBKQProductMonotonicity.Rect.Part06

/-!
# Kernel computation: lower half, part 7

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_28_1 : checkRange 120 28 269 242 = true := by decide +kernel

end BBKQProductMonotonicity
