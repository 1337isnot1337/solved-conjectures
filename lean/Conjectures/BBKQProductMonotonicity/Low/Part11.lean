import Conjectures.BBKQProductMonotonicity.Low.Part10

/-!
# Kernel computation: coefficients of low degree, part 11

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_96 : checkLow 180 6401 211 96 6 = true := by decide +kernel

end BBKQProductMonotonicity
