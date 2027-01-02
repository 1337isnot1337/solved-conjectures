import Conjectures.BBKQProductMonotonicity.Rect.Part08

/-!
# Kernel computation: lower half, part 9

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_29_1 : checkRange 144 29 455 427 = true := by decide +kernel

end BBKQProductMonotonicity
