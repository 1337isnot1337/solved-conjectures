import Conjectures.BBKQProductMonotonicity.Rect.Part89

/-!
# Kernel computation: lower half, part 90

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_119_0 : checkRange 311 119 236 88 = true := by decide +kernel

end BBKQProductMonotonicity
