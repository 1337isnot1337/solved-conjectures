import Conjectures.BBKQProductMonotonicity.Rect.Part60

/-!
# Kernel computation: lower half, part 61

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_84_0 : checkRange 216 84 166 83 = true := by decide +kernel

theorem rect_85_0 : checkRange 218 85 168 84 = true := by decide +kernel

theorem rect_86_0 : checkRange 221 86 170 85 = true := by decide +kernel

end BBKQProductMonotonicity
