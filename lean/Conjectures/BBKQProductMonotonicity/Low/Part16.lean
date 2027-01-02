import Conjectures.BBKQProductMonotonicity.Low.Part15

/-!
# Kernel computation: coefficients of low degree, part 16

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_135 : checkLow 186 6401 193 135 13 = true := by decide +kernel

end BBKQProductMonotonicity
