import Conjectures.BBKQProductMonotonicity.Rect.Part52

/-!
# Kernel computation: lower half, part 53

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_76_0 : checkRange 258 76 300 225 = true := by decide +kernel

end BBKQProductMonotonicity
