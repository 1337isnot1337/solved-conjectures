import Conjectures.BBKQProductMonotonicity.Rect.Part77

/-!
# Kernel computation: lower half, part 78

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_110_0 : checkRange 287 110 218 109 = true := by decide +kernel

end BBKQProductMonotonicity
