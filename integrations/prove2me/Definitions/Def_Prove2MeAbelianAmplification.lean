import Mathlib

open scoped Classical

namespace Prove2MeAbelianAmplification

noncomputable def precisionScale (ε : ℝ) : ℝ :=
  ↑⌈Real.log (8 / ε) / Real.log 2⌉₊

end Prove2MeAbelianAmplification
