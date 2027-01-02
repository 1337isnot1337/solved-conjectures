import Conjectures.BBKQProductMonotonicity.Rect.Part51

/-!
# Kernel computation: lower half, part 52

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_75_0 : checkRange 254 75 296 222 = true := by decide +kernel

end BBKQProductMonotonicity
