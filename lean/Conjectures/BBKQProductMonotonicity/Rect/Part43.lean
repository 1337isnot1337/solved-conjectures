import Conjectures.BBKQProductMonotonicity.Rect.Part42

/-!
# Kernel computation: lower half, part 43

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_65_0 : checkRange 219 65 256 192 = true := by decide +kernel

theorem rect_66_0 : checkRange 222 66 260 195 = true := by decide +kernel

end BBKQProductMonotonicity
