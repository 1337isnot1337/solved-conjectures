import Conjectures.BBKQProductMonotonicity.Low.Part08

/-!
# Kernel computation: coefficients of low degree, part 9

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_86 : checkLow 177 6401 227 86 5 = true := by decide +kernel

end BBKQProductMonotonicity
