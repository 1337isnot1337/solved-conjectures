import Conjectures.BBKQProductMonotonicity.Low.Part01

/-!
# Kernel computation: coefficients of low degree, part 2

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_37 : checkLow 139 6401 423 37 3 = true := by decide +kernel

end BBKQProductMonotonicity
