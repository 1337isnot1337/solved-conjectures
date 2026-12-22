import Conjectures.UlamOddAlignRisk
import Conjectures.UlamOddAlignLocal

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
variable {T : Finset (Fin n)}

def gone (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (w : Fin n) (f : Fin n → Fin n) :=
  A.filter fun e => hit R {w} e f ∧ e ∉ clean T A R l w f

def loss (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (U : Finset (Fin n)) (f : Fin n → Fin n) :=
  ∑ w ∈ U, ((gone T A R l w f).card:ℝ)

theorem loss_nn (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (U : Finset (Fin n)) (f : Fin n → Fin n) : 0 ≤ loss T A R l U f :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem avg_loss [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (small : (T.card:ℝ) ≤ N^4*t^(d+1)) :
    avg (loss T A R l U) ≤ 1/N^100 * total A R U := by
  unfold loss gone total
  rw [avg_sum,sum_product,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [avg_filter,mul_sum]
  exact sum_le_sum fun _ he => risk r s a small w he

theorem after_loss (T : Finset (Fin n)) (A R : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (U : Finset (Fin n)) (k : ℕ) (f : Fin n → Fin n) :
    Z A R U k f - loss T A R l U f ≤ ∑ w ∈ U, excess k (clean T A R l w f).card := by
  rw [Z,loss,← sum_sub_distrib]
  refine sum_le_sum fun w _ => ?_
  have hi : (clean T A R l w f).card ≤ H A R {w} f := card_le_card (filter_subset _ _)
  have eq : gone T A R l w f = tally A R {w} f \ clean T A R l w f := by
    ext
    simp [gone,tally,and_assoc]
  have sub : clean T A R l w f ⊆ tally A R {w} f := filter_subset _ _
  rw [eq,card_sdiff_of_subset sub,← show H A R {w} f = (tally A R {w} f).card from rfl,
    Nat.cast_sub hi]
  have b := (le_abs_self _).trans (excess_gap k (H A R {w} f) (clean T A R l w f).card)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))] at b
  exact sub_le_comm.mp b

end
end Ulam.Odd.Align
