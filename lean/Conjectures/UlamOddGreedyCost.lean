import Conjectures.UlamOddGreedyForbid

namespace Ulam.Odd.Align.Greedy
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {Q R : System (Fin n)}
    {Y W T U B : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
    {F : Fin n → System (Fin n)} {f g : Fin n → Fin n} {y w : Fin n}
    {P : Batch (Fin n)}

theorem forbid_cost (s : Scale d K n C t z N) (a : Rows d n C t N Q Y F T)
    (r : Spread d n C t z N E R U l) (hy : y ∈ Y) (p : Within Q R l T W P g f)
    (low : P.card < height n t) :
    ((forbid R (F y) l P g f).card:ℝ) * height n t < n/N^20 := by
  have t' := s.tpos
  have n' := s.pos
  have hP := (Nat.cast_le (α := ℝ)).mpr low.le
  have v : 1 ≤ t^d*N^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ s.tge) (one_le_pow₀ s.ge)
  have u : 1+(F y).card*N^2 ≤ 2*t^d*N^2 := by
    linarith only [v,mul_le_mul_of_nonneg_right (a.row _ hy).high (sq_nonneg N)]
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ N*t*(2*t^d*N^2)*(N*t)*N^20 :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        ((forbid_size r p _).trans (mul_le_mul (hP.trans s.hi) u (by positivity)
          (by positivity))) s.hi (by positivity) (by positivity)) (by positivity)
    _ = t^(d+2)*(2*N^24) := by ring
    _ < t^(d+2)*N^9999 := mul_lt_mul_of_pos_left
      (by linarith only [s.room (by decide : 24 < 9999),pow_pos n' 24]) (by positivity)
    _ ≤ _ := s.short

theorem fresh_or_large {A : System (Fin n)}
    (good : Good T A R l U k N f) (hk : 1 ≤ k) {h : ℕ}
    (small : (B.card:ℝ)*h < n/N^20) :
    (∃ w, h ≤ (clean T A R l w f).card) ∨
      ∃ w ∉ B, k ≤ (clean T A R l w f).card := by
  by_contra! bad
  let v (w) := (clean T A R l w f).card
  apply small.not_ge
  refine le_trans good ?_
  have step (w) (_ : w ∈ U) : excess k (v w) ≤ if w ∈ B then (h:ℝ) else 0 := by
    unfold excess
    by_cases m : w ∈ B
    · rw [ite_eq_left m]
      have a : (v w:ℝ) < h := by exact_mod_cast bad.1 w
      have b : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact max_le (by positivity) (by linarith)
    rw [ite_eq_right m]
    have a : (v w:ℝ)+1 ≤ k := by exact_mod_cast bad.2 w m
    exact max_le le_rfl (by linarith)
  refine (sum_le_sum step).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (fun _ m => (mem_filter.mp m).2))) (by positivity)

end
end Ulam.Odd.Align.Greedy
