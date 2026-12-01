import Mathlib

namespace Prove2MeIntrinsicVolumeCounterexamples

open MeasureTheory
open scoped BigOperators ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def ballVolume (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : E d) 1)).toReal

def parallelBody {d : ℕ} (K : Set (E d)) (r : ℝ) : Set (E d) :=
  {x | ∃ y ∈ K, ‖x-y‖ ≤ r}

def SteinerCoefficients {d : ℕ} (K : Set (E d)) (a : Fin (d+1) → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    (volume (parallelBody K r)).toReal =
      ∑ j : Fin (d+1), ballVolume (d-j.val)*a j*r^(d-j.val)

def FiniteSection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) {d : ℕ} (P : Set (E d)) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧
    ∃ (a : H) (f : E d →ₗᵢ[ℝ] H), (fun x => a+f x) '' P ⊆ K

noncomputable def intrinsicVolume {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (k : ℕ) : ℝ≥0∞ :=
  sSup {x | ∃ (d : ℕ) (i : Fin (d+1)) (P : Set (E d)) (a : Fin (d+1) → ℝ),
    i.val=k ∧ FiniteSection K P ∧ SteinerCoefficients P a ∧ x=ENNReal.ofReal (a i)}

noncomputable def factorialSequence (c : ℝ) (k : ℕ) : ℝ :=
  c^k/(k.factorial : ℝ)

end Prove2MeIntrinsicVolumeCounterexamples
