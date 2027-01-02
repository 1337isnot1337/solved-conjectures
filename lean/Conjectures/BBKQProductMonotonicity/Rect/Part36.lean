import Conjectures.BBKQProductMonotonicity.Rect.Part35

/-!
# Kernel computation: lower half, part 36

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_36_5 : checkRange 183 36 580 545 = true := by decide +kernel

end BBKQProductMonotonicity
