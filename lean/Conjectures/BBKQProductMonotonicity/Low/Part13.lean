import Conjectures.BBKQProductMonotonicity.Low.Part12

/-!
# Kernel computation: coefficients of low degree, part 13

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_109 : checkLow 183 6401 203 109 7 = true := by decide +kernel

end BBKQProductMonotonicity
