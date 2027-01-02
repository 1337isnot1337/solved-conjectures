import Conjectures.BBKQProductMonotonicity.Rect.Part22

/-!
# Kernel computation: lower half, part 23

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_34_1 : checkRange 201 34 1023 195 = true := by decide +kernel

end BBKQProductMonotonicity
