import Conjectures.BBKQProductMonotonicity.Rect.Part13

/-!
# Kernel computation: lower half, part 14

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_31_2 : checkRange 116 31 192 162 = true := by decide +kernel

end BBKQProductMonotonicity
