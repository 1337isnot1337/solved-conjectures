import Conjectures.BBKQProductMonotonicity.Rect.Part57

/-!
# Kernel computation: lower half, part 58

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_79_1 : checkRange 170 79 108 30 = true := by decide +kernel

end BBKQProductMonotonicity
