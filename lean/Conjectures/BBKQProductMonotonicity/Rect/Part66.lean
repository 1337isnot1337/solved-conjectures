import Conjectures.BBKQProductMonotonicity.Rect.Part65

/-!
# Kernel computation: lower half, part 66

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_96_0 : checkRange 248 96 190 95 = true := by decide +kernel

theorem rect_97_0 : checkRange 251 97 192 96 = true := by decide +kernel

end BBKQProductMonotonicity
