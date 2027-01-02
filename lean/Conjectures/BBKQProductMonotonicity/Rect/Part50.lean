import Conjectures.BBKQProductMonotonicity.Rect.Part49

/-!
# Kernel computation: lower half, part 50

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_73_0 : checkRange 247 73 288 216 = true := by decide +kernel

end BBKQProductMonotonicity
