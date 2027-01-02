import Conjectures.BBKQProductMonotonicity.Rect.Part41

/-!
# Kernel computation: lower half, part 42

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_63_0 : checkRange 211 63 248 186 = true := by decide +kernel

theorem rect_64_0 : checkRange 215 64 252 189 = true := by decide +kernel

end BBKQProductMonotonicity
