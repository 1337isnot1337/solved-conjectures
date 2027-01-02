import Conjectures.BBKQProductMonotonicity.Rect.Part70

/-!
# Kernel computation: lower half, part 71

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_103_0 : checkRange 267 103 204 102 = true := by decide +kernel

end BBKQProductMonotonicity
