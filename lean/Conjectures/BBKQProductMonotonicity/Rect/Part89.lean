import Conjectures.BBKQProductMonotonicity.Rect.Part88

/-!
# Kernel computation: lower half, part 89

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_118_1 : checkRange 241 118 139 22 = true := by decide +kernel

end BBKQProductMonotonicity
