import Conjectures.BBKQProductMonotonicity.Low.Part09

/-!
# Kernel computation: coefficients of low degree, part 10

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_91 : checkLow 179 6401 219 91 5 = true := by decide +kernel

end BBKQProductMonotonicity
