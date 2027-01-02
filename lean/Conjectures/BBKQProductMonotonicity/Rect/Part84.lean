import Conjectures.BBKQProductMonotonicity.Rect.Part83

/-!
# Kernel computation: lower half, part 84

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_116_0 : checkRange 303 116 230 110 = true := by decide +kernel

end BBKQProductMonotonicity
