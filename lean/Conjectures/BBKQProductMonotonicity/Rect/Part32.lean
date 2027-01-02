import Conjectures.BBKQProductMonotonicity.Rect.Part31

/-!
# Kernel computation: lower half, part 32

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_36_1 : checkRange 219 36 1211 114 = true := by decide +kernel

end BBKQProductMonotonicity
