import Conjectures.BBKQProductMonotonicity.Rect.Part90

/-!
# Kernel computation: lower half, part 91

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_119_1 : checkRange 250 119 148 30 = true := by decide +kernel

end BBKQProductMonotonicity
