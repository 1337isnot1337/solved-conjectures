import Mathlib

namespace Prove2MeErdosSphericalCapDiscrepancy

abbrev SpherePoint := {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}

noncomputable def distanceProduct {n : ℕ} (X : Fin n → SpherePoint) (w : SpherePoint) : ℝ :=
  ∏ i : Fin n, ‖w.val - (X i).val‖

def IsProductMinimum (n : ℕ) (a : ℝ) : Prop :=
  IsLeast {m : ℝ | ∃ X : Fin n → SpherePoint, IsGreatest (Set.range (distanceProduct X)) m} a

def MeetsBudget {n : ℕ} (X : Fin n → SpherePoint) (a b : ℝ) : Prop :=
  ∀ w : SpherePoint, distanceProduct X w ≤ Real.exp b * a

noncomputable def capExcess {n : ℕ} (X : Fin n → SpherePoint) (p : SpherePoint) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n => ‖(X i).val - p.val‖ ^ 2 ≤ 4 * t)).card : ℝ) -
    (n : ℝ) * t

noncomputable def leadingTerm (n : ℕ) (b : ℝ) : ℝ :=
  (3 * b * (n : ℝ) ^ 2 / 2) ^ (1 / 3 : ℝ)

end Prove2MeErdosSphericalCapDiscrepancy
