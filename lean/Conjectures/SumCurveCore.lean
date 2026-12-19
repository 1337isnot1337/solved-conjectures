import Conjectures.RohrbachPlacement
import Conjectures.RohrbachSmoothed

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

structure Profile (n : ℕ) (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  stop : ∀ i, n ≤ i → w i = 0

def capped (w : ℕ → ℝ) (j : ℕ) := min 1 (square w j / 2)

def score (n : ℕ) (w : ℕ → ℝ) := ∑ j ∈ range (2*n), capped w j

theorem Profile.sq_pos (h : Profile n w) (i : ℕ) : 0 ≤ square w i :=
  sum_nonneg fun _ _ => mul_nonneg (h.pos _) (h.pos _)

theorem Profile.score_pos (h : Profile n w) : 0 ≤ score n w :=
  sum_nonneg fun i _ => le_min zero_le_one (div_nonneg (h.sq_pos i) (by norm_num))

theorem score_upper (n : ℕ) (w : ℕ → ℝ) : score n w ≤ 2*(n:ℝ) := by
  have h := sum_le_sum (s:=range (2*n)) fun i _ => min_le_left (1:ℝ) (square w i / 2)
  simpa only [score,capped,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] using h

theorem Profile.representations (h : Profile n w) (t z : ℕ) :
    square w z * (t:ℝ)^2 ≤ 2*(num (edge (mark (n:=n) w t) z):ℝ) := by
  let f := mark (n:=n) w t
  have hl := (lower_count f z).trans (ordered_bound f z)
  rw [Rohrbach.square,sum_mul]
  refine le_trans ?_ (by exact_mod_cast hl :
    (↑(∑ i ∈ range (z+1), amount f i * (amount f (z-i)-1)):ℝ) ≤ 2*(num (edge f z):ℝ))
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i < n
  · by_cases hj : z-i < n
    · have h₁ := abundant (t:=t) w hi
      have h₂ := abundant (t:=t) w hj
      change (t:ℝ)*w i + 1 ≤ amount f i at h₁
      change (t:ℝ)*w (z-i) + 1 ≤ amount f (z-i) at h₂
      have h₃ : 0 ≤ (t:ℝ)*w (z-i) := mul_nonneg (Nat.cast_nonneg _) (h.pos _)
      have h₄ : 1 ≤ amount f (z-i) := by
        exact_mod_cast (by linarith : (1:ℝ) ≤ amount f (z-i))
      rw [Nat.cast_mul,Nat.cast_sub h₄,Nat.cast_one]
      rw [show w i*w (z-i)*(t:ℝ)^2 = t*w i*(t*w (z-i)) by ring]
      exact mul_le_mul (by linarith) (by linarith) h₃ (Nat.cast_nonneg _)
    rw [h.stop _ (by omega : n ≤ z-i),mul_zero,zero_mul]
    positivity
  rw [h.stop i (by omega),zero_mul,zero_mul]
  positivity

end
end SumCurve
