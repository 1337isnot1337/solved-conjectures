import Mathlib

namespace Prove2MeEightSpeedTightness

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

def Speeds {k : ℕ} (v : Fin k → ℕ) : Prop :=
  StrictMono v ∧ ∀ i, 0 < v i

noncomputable def loneliness {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range (fun i : Fin k => phaseDistance ((v i : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)

def Dilated (v : Fin 8 → ℕ) : Prop :=
  ∃ d : ℕ, 0<d ∧ ∀ i, v i=d*(i.val+1)

end Prove2MeEightSpeedTightness
