import Conjectures.BBKQProductMonotonicity.Low.Part02

/-!
# Kernel computation: coefficients of low degree, part 3

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_40 : checkLow 143 6401 403 40 3 = true := by decide +kernel

end BBKQProductMonotonicity
