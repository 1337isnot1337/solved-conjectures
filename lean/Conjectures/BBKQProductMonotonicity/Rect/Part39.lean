import Conjectures.BBKQProductMonotonicity.Rect.Part38

/-!
# Kernel computation: lower half, part 39

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_54_0 : checkRange 179 54 212 159 = true := by decide +kernel

theorem rect_55_0 : checkRange 183 55 216 162 = true := by decide +kernel

theorem rect_56_0 : checkRange 187 56 220 165 = true := by decide +kernel

theorem rect_57_0 : checkRange 190 57 224 168 = true := by decide +kernel

end BBKQProductMonotonicity
