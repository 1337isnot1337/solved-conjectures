import Conjectures.UlamLink

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

open Real Filter

def Middle (n : ℕ) (t : ℝ) :=
  (n:ℝ)^(1/3-1/1000:ℝ) ≤ t ∧ t^3 ≤ n*log n

def denom (n : ℕ) (t : ℝ) := 1+max 0 (log (n*log n/t^3))

def twoRate (n : ℕ) (t : ℝ) := 1+t^4/n+t*log n/denom n t

def SmallPairs : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin 2 → System (Fin n)}
    {t : ℝ}, Inputs H m → 0 < m → t = sqrt ((m:ℝ)/n) → Middle n t →
    (∀ v, (degree (H 1) v:ℝ) ≤ n*(log n)^2) →
    ∀ T : Finset (Fin n), (T.card:ℝ) ≤ 10*t*log n →
      m ≤ 2*((H 0).filter fun e => 2 ≤ (e ∩ T).card).card →
        ∃ G, Piece H G ∧ c*t*log n/denom n t ≤ G.card

theorem denom_one (n : ℕ) (t : ℝ) : 1 ≤ denom n t :=
  le_add_of_nonneg_right (le_max_left _ _)

end
end Ulam
