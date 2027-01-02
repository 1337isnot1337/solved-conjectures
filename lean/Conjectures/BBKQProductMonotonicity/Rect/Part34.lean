import Conjectures.BBKQProductMonotonicity.Rect.Part33

/-!
# Kernel computation: lower half, part 34

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_36_3 : checkRange 208 36 964 163 = true := by decide +kernel

end BBKQProductMonotonicity
