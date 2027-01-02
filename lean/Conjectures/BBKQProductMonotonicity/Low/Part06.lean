import Conjectures.BBKQProductMonotonicity.Low.Part05

/-!
# Kernel computation: coefficients of low degree, part 6

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_52 : checkLow 161 6401 321 52 7 = true := by decide +kernel

end BBKQProductMonotonicity
