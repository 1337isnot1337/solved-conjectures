import Conjectures.BBKQProductMonotonicity.Low.Part17

/-!
# Kernel computation: coefficients of low degree, part 18

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_166 : checkLow 188 6401 193 166 28 = true := by decide +kernel

end BBKQProductMonotonicity
