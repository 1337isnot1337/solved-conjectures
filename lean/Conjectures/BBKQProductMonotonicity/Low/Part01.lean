import Conjectures.BBKQProductMonotonicity.LowPrograms

/-!
# Kernel computation: coefficients of low degree, part 1

Each part imports the previous one, so that the parts are built one after another: every part needs
about 4 GB of memory.
-/

set_option maxRecDepth 100000

namespace BBKQProductMonotonicity

theorem low_tail : checkTail 194 6401 37 79 = true := by decide +kernel

end BBKQProductMonotonicity
