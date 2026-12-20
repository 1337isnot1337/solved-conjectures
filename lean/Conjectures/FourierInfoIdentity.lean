import Conjectures.FourierInfoSum

/-! Information of a channel and decomposition relative to a reference law.
Rows of probability zero need no support assumption. -/

namespace FourierDim.Info
open Finset Real
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def mi (p : X → ℝ) (t : X → Y → ℝ) : ℝ :=
  ∑ i, p i * KL (t i) (mix p t)

variable {p : X → ℝ} {t : X → Y → ℝ} {q : Y → ℝ}

theorem mutual_nonneg (hp : Law p) (ht : ∀ i, Law (t i)) :
    0 ≤ mi p t := by
  apply sum_nonneg
  intro i _
  rcases (hp.nn i).eq_or_lt with e|a
  · simp [← e]
  exact mul_nonneg a.le (nonneg (ht i) (hp.mix_law ht) (fun _ => mix_pos hp ht a))

theorem avg_kl (hp : Law p) (ht : ∀ i, Law (t i)) (support : AC (mix p t) q) :
    ∑ i, p i * KL (t i) q = mi p t + KL (mix p t) q := by
  unfold mi KL
  rw [mix_avg p t (fun y => log (mix p t y / q y)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp.nn i).eq_or_lt with e|a
  · simp [← e]
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg (p i * ·) (sum_congr rfl fun y _ => ?_)
  exact split_term ((ht i).nn y) (mix_pos hp ht a) (fun b => support y (mix_pos hp ht a b))

theorem mutual_le (hp : Law p) (ht : ∀ i, Law (t i)) (hq : Law q)
    (support : AC (mix p t) q) :
    mi p t ≤ ∑ i, p i * KL (t i) q := by
  rw [avg_kl hp ht support]
  exact le_add_of_nonneg_right (nonneg (hp.mix_law ht) hq support)

end
end FourierDim.Info
