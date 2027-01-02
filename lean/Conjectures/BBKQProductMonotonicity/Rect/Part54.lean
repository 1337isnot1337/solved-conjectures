import Conjectures.BBKQProductMonotonicity.Rect.Part53

/-!
# Kernel computation: lower half, part 54

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_77_0 : checkRange 261 77 304 228 = true := by decide +kernel

end BBKQProductMonotonicity
