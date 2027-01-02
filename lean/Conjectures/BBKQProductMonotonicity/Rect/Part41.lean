import Conjectures.BBKQProductMonotonicity.Rect.Part40

/-!
# Kernel computation: lower half, part 41

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_61_0 : checkRange 204 61 240 180 = true := by decide +kernel

theorem rect_62_0 : checkRange 208 62 244 183 = true := by decide +kernel

end BBKQProductMonotonicity
