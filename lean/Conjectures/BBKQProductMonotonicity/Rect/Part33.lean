import Conjectures.BBKQProductMonotonicity.Rect.Part32

/-!
# Kernel computation: lower half, part 33

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_36_2 : checkRange 214 36 1097 133 = true := by decide +kernel

end BBKQProductMonotonicity
