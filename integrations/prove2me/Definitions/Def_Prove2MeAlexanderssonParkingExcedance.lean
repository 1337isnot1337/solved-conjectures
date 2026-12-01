import Mathlib

namespace Prove2MeAlexanderssonParkingExcedance

def Parking {n : ℕ} (a : Fin n → Fin n) : Prop := by
  classical
  exact ∀ i : Fin n, i.val+1 ≤ (Finset.univ.filter (fun j => a j ≤ i)).card

def excedances {n : ℕ} (a : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun i => i < a i)).card

noncomputable def excedancePolynomial (n : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ a : Fin n → Fin n, if Parking a then Polynomial.X^(excedances a) else 0

end Prove2MeAlexanderssonParkingExcedance
