import Conjectures.BBKQProductMonotonicity.Low.Part11

/-!
# Kernel computation: coefficients of low degree, part 12

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_102 : checkLow 182 6401 203 102 7 = true := by decide +kernel

end BBKQProductMonotonicity
