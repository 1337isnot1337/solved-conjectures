import Mathlib

namespace Prove2MeThueMorseValuation

def thueSign (n : ℕ) : ℤ := (-1 : ℤ)^((Nat.digits 2 n).sum)

def coefficient : ℕ → ℕ → ℤ
  | 0, n => if n=0 then 1 else 0
  | m+1, n => ∑ j ∈ Finset.range (n+1), thueSign j * coefficient m (n-j)

noncomputable def valuation (x : ℤ) : ℕ := x.natAbs.factorization 2

end Prove2MeThueMorseValuation
