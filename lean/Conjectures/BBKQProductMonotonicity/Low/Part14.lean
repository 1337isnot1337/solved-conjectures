import Conjectures.BBKQProductMonotonicity.Low.Part13

/-!
# Kernel computation: coefficients of low degree, part 14

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_116 : checkLow 184 6401 193 116 9 = true := by decide +kernel

end BBKQProductMonotonicity
