import Conjectures.BBKQProductMonotonicity.Rect.Part64

/-!
# Kernel computation: lower half, part 65

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_94_0 : checkRange 243 94 186 93 = true := by decide +kernel

theorem rect_95_0 : checkRange 246 95 188 94 = true := by decide +kernel

end BBKQProductMonotonicity
