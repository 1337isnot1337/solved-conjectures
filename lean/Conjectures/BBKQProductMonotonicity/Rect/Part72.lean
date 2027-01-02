import Conjectures.BBKQProductMonotonicity.Rect.Part71

/-!
# Kernel computation: lower half, part 72

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_104_0 : checkRange 270 104 206 103 = true := by decide +kernel

end BBKQProductMonotonicity
