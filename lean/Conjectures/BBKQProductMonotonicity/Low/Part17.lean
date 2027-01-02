import Conjectures.BBKQProductMonotonicity.Low.Part16

/-!
# Kernel computation: coefficients of low degree, part 17

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_148 : checkLow 187 6401 193 148 18 = true := by decide +kernel

end BBKQProductMonotonicity
