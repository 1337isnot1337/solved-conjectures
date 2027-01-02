import Conjectures.BBKQProductMonotonicity.Rect.Part84

/-!
# Kernel computation: lower half, part 85

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_116_1 : checkRange 221 116 120 5 = true := by decide +kernel

end BBKQProductMonotonicity
