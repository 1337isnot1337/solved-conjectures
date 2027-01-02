import Conjectures.BBKQProductMonotonicity.Rect.Part75

/-!
# Kernel computation: lower half, part 76

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_108_0 : checkRange 281 108 214 107 = true := by decide +kernel

end BBKQProductMonotonicity
