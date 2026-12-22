import Conjectures.UlamOddLossLeft
import Conjectures.UlamOddLossRight
import Conjectures.UlamOddLossSmall

namespace Ulam.Odd.Low
open Finset Function Real Filter
open scoped Classical

theorem removals {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ {A B : System (Fin n)} {m : ℕ} {t : ℝ},
      Middle d n t → t = scale d n m → 0 < m → A.card = m → B.card = m →
      (∀ x, (degree A x:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*m*(log n)^2) →
      (∀ x, (degree B x:ℝ) ≤ m*(log n)^(d+2)/t) →
      ∀ W C : Finset (Fin n), W.card ≤ arity d * Align.height n t →
        petals d n * C.card ≤ 2*arity d * Align.height n t →
        (m ≤ 2*(Duo.avoid A W).card ∧ m ≤ 2*(Duo.avoid B C).card ∧
          rules (arity d) * n^d * (arity d * petals d n)^(d+1) < (Duo.avoid A W).card) := by
  filter_upwards [limits hd] with n lim
  intro A B m t mid ht _ a b u v W C w c
  have h := lim mid
  have left := left_half h a u w
  exact ⟨left,right_half h b v c,rules_below h ht left⟩

end Ulam.Odd.Low
