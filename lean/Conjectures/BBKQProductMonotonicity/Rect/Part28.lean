import Conjectures.BBKQProductMonotonicity.Rect.Part27

/-!
# Kernel computation: lower half, part 28

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_35_2 : checkRange 204 35 984 168 = true := by decide +kernel

end BBKQProductMonotonicity
