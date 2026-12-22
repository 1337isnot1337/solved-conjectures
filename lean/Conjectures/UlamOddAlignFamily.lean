import Conjectures.UlamOddAlignScale
import Conjectures.UlamOddAlignLabel

namespace Ulam.Odd.Align
open Finset Function Real
open scoped Classical
noncomputable section

structure Row (d n : ℕ) (t N : ℝ) (A : System (Fin n)) : Prop where
  uniform : Uniform d A
  low : t^d ≤ N^6*A.card
  high : (A.card:ℝ) ≤ t^d
  cap : ∀ s : Finset (Fin n), s.card ≤ d →
    (codegree A s:ℝ) ≤ N^2*t^(d-s.card)

structure Rows (d n : ℕ) (C t N : ℝ) (Q : System (Fin n))
    (Y : Finset (Fin n)) (F : Fin n → System (Fin n)) (T : Finset (Fin n)) : Prop where
  row : ∀ y ∈ Y, Row d n t N (F y)
  src : ∀ y ∈ Y, F y ⊆ link Q y
  cols : ∀ y ∈ Y, ∀ e ∈ F y, e ⊆ T
  small : (T.card:ℝ) ≤ N^4 * t^(d+1)
  mass : t^(d+1) ≤ 4*C * ∑ y ∈ Y, ((F y).card:ℝ)

structure Spread (d n : ℕ) (C t z N E : ℝ) (R : System (Fin n))
    (U : Finset (Fin n)) (l : Finset (Fin n) → Finset (Fin n)) : Prop where
  uniform : Uniform (d+1) R
  labels : Labels d R l N
  base : (n:ℝ)^d * t^(d+1) ≤ C*z^2*E
  mass : E ≤ 4 * ∑ w ∈ U, (degree R w:ℝ)
  retained : ∀ w ∈ U, E ≤ 4*(n:ℝ)*degree R w
  cap : ∀ s : Finset (Fin n), 1 ≤ s.card → s.card ≤ d →
    (codegree R s:ℝ) ≤ E*(t/n)^s.card / N^1000

variable {d n K : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem Row.pos (a : Row d n t N A) (s : Scale d K n C t z N) :
    0 < (A.card:ℝ) :=
  pos_of_mul_pos_right ((pow_pos s.tpos d).trans_le a.low) (pow_nonneg s.pos.le _)

theorem Row.degree (a : Row d n t N A) (hd : 1 ≤ d) (x : Fin n) :
    (Ulam.degree A x:ℝ) ≤ N^2*t^(d-1) := by
  simpa [codegree,Ulam.degree] using a.cap {x} (by simpa using hd)

theorem Spread.pos (r : Spread d n C t z N E R U l) (s : Scale d K n C t z N) :
    0 < E := pos_of_mul_pos_right
      ((mul_pos (pow_pos s.npos _) (pow_pos s.tpos _)).trans_le r.base)
      (mul_nonneg s.cpos.le (sq_nonneg _))

end
end Ulam.Odd.Align
