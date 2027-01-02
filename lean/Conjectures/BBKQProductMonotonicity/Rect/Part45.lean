import Conjectures.BBKQProductMonotonicity.Rect.Part44

/-!
# Kernel computation: lower half, part 45

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_68_0 : checkRange 229 68 268 201 = true := by decide +kernel

end BBKQProductMonotonicity
