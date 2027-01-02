import Conjectures.BBKQProductMonotonicity.Rect.Part46

/-!
# Kernel computation: lower half, part 47

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_70_0 : checkRange 236 70 276 207 = true := by decide +kernel

end BBKQProductMonotonicity
