import Mathlib

namespace Prove2MeShiftedRunnerCertificates

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

end Prove2MeShiftedRunnerCertificates
