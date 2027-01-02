import Conjectures.BBKQProductMonotonicity.Rect.Part59

/-!
# Kernel computation: lower half, part 60

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem rect_80_1 : checkRange 187 80 130 51 = true := by decide +kernel

theorem rect_81_0 : checkRange 208 81 160 80 = true := by decide +kernel

theorem rect_82_0 : checkRange 210 82 162 81 = true := by decide +kernel

theorem rect_83_0 : checkRange 213 83 164 82 = true := by decide +kernel

end BBKQProductMonotonicity
