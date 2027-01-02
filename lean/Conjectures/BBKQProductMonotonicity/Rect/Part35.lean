import Conjectures.BBKQProductMonotonicity.Rect.Part34

/-!
# Kernel computation: lower half, part 35

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_36_4 : checkRange 199 36 801 221 = true := by decide +kernel

end BBKQProductMonotonicity
