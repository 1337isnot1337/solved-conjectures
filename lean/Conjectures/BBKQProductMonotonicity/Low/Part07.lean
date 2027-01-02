import Conjectures.BBKQProductMonotonicity.Low.Part06

/-!
# Kernel computation: coefficients of low degree, part 7

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_59 : checkLow 169 6401 284 59 13 = true := by decide +kernel

end BBKQProductMonotonicity
