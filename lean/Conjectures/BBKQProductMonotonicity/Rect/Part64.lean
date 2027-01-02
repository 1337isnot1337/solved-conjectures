import Conjectures.BBKQProductMonotonicity.Rect.Part63

/-!
# Kernel computation: lower half, part 64

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_92_0 : checkRange 238 92 182 91 = true := by decide +kernel

theorem rect_93_0 : checkRange 240 93 184 92 = true := by decide +kernel

end BBKQProductMonotonicity
