import Conjectures.UlamOddPetals

namespace Ulam.Odd
open Finset Filter Real Duo
open scoped Classical

def Case (d : ℕ) (heavy : Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {A B : System (Fin n)} {m : ℕ} {t x : ℝ},
    Uniform (arity d) A → Uniform (arity d) B → A.card = m → B.card = m →
    0 < m → t = scale d n m → Middle d n t → 0 < x → x ≤ c →
    0 ∉ sizes B (arity d) ⌈x*t*log n/denom d n t⌉₊ →
    (∀ i, (degree A i:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*m*(log n)^2) →
    (if heavy then (∃ i, m*(log n)^(d+2)/t < degree B i)
      else (∀ i, (degree B i:ℝ) ≤ m*(log n)^(d+2)/t)) →
    Hit A B ⌈x*t*log n/denom d n t⌉₊

end Ulam.Odd
