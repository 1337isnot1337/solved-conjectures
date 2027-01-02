import Conjectures.BBKQProductMonotonicity.Rect.Part79

/-!
# Kernel computation: lower half, part 80

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_112_0 : checkRange 292 112 222 111 = true := by decide +kernel

end BBKQProductMonotonicity
