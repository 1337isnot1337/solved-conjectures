import Conjectures.BBKQProductMonotonicity.Rect.Part78

/-!
# Kernel computation: lower half, part 79

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_111_0 : checkRange 289 111 220 110 = true := by decide +kernel

end BBKQProductMonotonicity
