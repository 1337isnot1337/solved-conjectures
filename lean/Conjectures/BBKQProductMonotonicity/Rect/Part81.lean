import Conjectures.BBKQProductMonotonicity.Rect.Part80

/-!
# Kernel computation: lower half, part 81

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_113_0 : checkRange 295 113 224 112 = true := by decide +kernel

end BBKQProductMonotonicity
