import Mathlib

namespace Prove2MeBatistaEgyptian

def Solution (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    (5 : ℚ)/k = 1/(t.1 : ℚ) + 1/(t.2.1 : ℚ) + 1/(t.2.2 : ℚ)

def LexLess (t u : ℕ × ℕ × ℕ) : Prop :=
  t.1 < u.1 ∨ (t.1 = u.1 ∧
    (t.2.1 < u.2.1 ∨ (t.2.1 = u.2.1 ∧ t.2.2 < u.2.2)))

end Prove2MeBatistaEgyptian
