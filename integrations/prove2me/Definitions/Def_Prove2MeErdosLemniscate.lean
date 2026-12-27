import Mathlib

namespace Prove2MeErdosLemniscate

open MeasureTheory

def lemniscate (P : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖P.eval z‖ ≤ 1}

def Admissible (n : ℕ) (P : Polynomial ℂ) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ IsConnected (lemniscate P)

def HasIntegrableWeight (P : Polynomial ℂ) : Prop :=
  IntegrableOn (fun z : ℂ => ‖P.eval z‖) (lemniscate P) volume

noncomputable def weightedArea (P : Polynomial ℂ) : ℝ :=
  ∫ z in lemniscate P, ‖P.eval z‖ ∂volume

def weightedAreas (n : ℕ) : Set ℝ :=
  weightedArea '' {P : Polynomial ℂ | Admissible n P}

end Prove2MeErdosLemniscate
