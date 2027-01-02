import Conjectures.BBKQProductMonotonicity.Low.Part04

/-!
# Kernel computation: coefficients of low degree, part 5

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_47 : checkLow 154 6401 352 47 5 = true := by decide +kernel

end BBKQProductMonotonicity
