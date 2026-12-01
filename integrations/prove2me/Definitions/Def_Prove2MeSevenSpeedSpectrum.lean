import Mathlib

namespace Prove2MeSevenSpeedSpectrum

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

def Speeds {k : ℕ} (v : Fin k → ℕ) : Prop :=
  StrictMono v ∧ ∀ i, 0 < v i

noncomputable def loneliness {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range (fun i : Fin k => phaseDistance ((v i : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)

def BelowSpectrum (k : ℕ) (x : ℝ) : Prop :=
  x < 1/(k : ℝ) ∧ ∃ v : Fin k → ℕ, Speeds v ∧ loneliness v=x

end Prove2MeSevenSpeedSpectrum
