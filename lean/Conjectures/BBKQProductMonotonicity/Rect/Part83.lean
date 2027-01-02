import Conjectures.BBKQProductMonotonicity.Rect.Part82

/-!
# Kernel computation: lower half, part 83

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_115_0 : checkRange 300 115 228 114 = true := by decide +kernel

end BBKQProductMonotonicity
