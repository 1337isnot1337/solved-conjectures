import Conjectures.UlamOddAlignInject
import Conjectures.UlamOddAlignMean

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

def clean (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (w : Fin n) (f : Fin n → Fin n) :=
  (tally A R {w} f).filter fun e =>
    CleanAt T e f ∧ ∀ b ∈ A.erase e, ¬ conflict R l {w} e {w} b f

def Good (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (U : Finset (Fin n)) (k : ℕ) (N : ℝ) (f : Fin n → Fin n) :=
  (n:ℝ)/N^20 ≤ ∑ w ∈ U, excess k (clean T A R l w f).card

end
end Ulam.Odd.Align
