import Conjectures.BBKQProductMonotonicity.Rect.Part47

/-!
# Kernel computation: lower half, part 48

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_71_0 : checkRange 240 71 280 210 = true := by decide +kernel

end BBKQProductMonotonicity
