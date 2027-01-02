import Conjectures.BBKQProductMonotonicity.Rect.Part87

/-!
# Kernel computation: lower half, part 88

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_118_0 : checkRange 308 118 234 95 = true := by decide +kernel

end BBKQProductMonotonicity
