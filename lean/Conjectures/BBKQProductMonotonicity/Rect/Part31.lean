import Conjectures.BBKQProductMonotonicity.Rect.Part30

/-!
# Kernel computation: lower half, part 31

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_36_0 : checkRange 223 36 1312 101 = true := by decide +kernel

end BBKQProductMonotonicity
