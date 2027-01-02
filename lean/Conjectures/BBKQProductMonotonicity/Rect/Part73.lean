import Conjectures.BBKQProductMonotonicity.Rect.Part72

/-!
# Kernel computation: lower half, part 73

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_105_0 : checkRange 273 105 208 104 = true := by decide +kernel

end BBKQProductMonotonicity
