import Mathlib

namespace Prove2MeRecurringTies

noncomputable def imbalance (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ f : Fin n → ↥S, (∏ i, p (f i)) *
    let z : ℤ := ∑ i, (f i : ℤ)
    if 0 < z then 1 else if z < 0 then -1 else 0

end Prove2MeRecurringTies
