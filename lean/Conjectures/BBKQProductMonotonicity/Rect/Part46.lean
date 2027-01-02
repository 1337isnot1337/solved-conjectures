import Conjectures.BBKQProductMonotonicity.Rect.Part45

/-!
# Kernel computation: lower half, part 46

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_69_0 : checkRange 233 69 272 204 = true := by decide +kernel

end BBKQProductMonotonicity
