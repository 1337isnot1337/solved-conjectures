import Conjectures.BBKQProductMonotonicity.Rect.Part21

/-!
# Kernel computation: lower half, part 22

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_34_0 : checkRange 207 34 1171 148 = true := by decide +kernel

end BBKQProductMonotonicity
