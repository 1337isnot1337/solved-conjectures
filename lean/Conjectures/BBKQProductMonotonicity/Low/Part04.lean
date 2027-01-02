import Conjectures.BBKQProductMonotonicity.Low.Part03

/-!
# Kernel computation: coefficients of low degree, part 4

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_43 : checkLow 149 6401 384 43 4 = true := by decide +kernel

end BBKQProductMonotonicity
