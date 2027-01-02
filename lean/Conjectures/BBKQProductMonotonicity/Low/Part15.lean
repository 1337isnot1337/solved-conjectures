import Conjectures.BBKQProductMonotonicity.Low.Part14

/-!
# Kernel computation: coefficients of low degree, part 15

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_125 : checkLow 185 6401 193 125 10 = true := by decide +kernel

end BBKQProductMonotonicity
