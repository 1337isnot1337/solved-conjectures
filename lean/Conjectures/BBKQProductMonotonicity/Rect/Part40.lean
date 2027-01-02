import Conjectures.BBKQProductMonotonicity.Rect.Part39

/-!
# Kernel computation: lower half, part 40

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_58_0 : checkRange 194 58 228 171 = true := by decide +kernel

theorem rect_59_0 : checkRange 197 59 232 174 = true := by decide +kernel

theorem rect_60_0 : checkRange 201 60 236 177 = true := by decide +kernel

end BBKQProductMonotonicity
