import Conjectures.BBKQProductMonotonicity.Rect.Part74

/-!
# Kernel computation: lower half, part 75

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_107_0 : checkRange 278 107 212 106 = true := by decide +kernel

end BBKQProductMonotonicity
