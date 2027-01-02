import Conjectures.BBKQProductMonotonicity.Rect.Part12

/-!
# Kernel computation: lower half, part 13

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_31_1 : checkRange 171 31 711 519 = true := by decide +kernel

end BBKQProductMonotonicity
