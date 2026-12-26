import TriangleResidualBounds

/-! Three exact choices of the nonincreasing weight in the residual test. -/

open Finset SimpleGraph
namespace TriangleFreeIndependenceRatio.Moves
open Thinning
noncomputable section

private def weights (a b d : ℕ) := if d ≤ 2 then a else if d = 3 then b else 0

private lemma falling {a b : ℕ} (le : b ≤ a) : Antitone (weights a b) := by
  intro i j h
  unfold weights
  split_ifs <;> omega

private lemma tail (d : ℕ) (hd : 9 ≤ d) :
    2600000*x + 2*526496 + 100000 * (d * price d) < 2*7270*(2:ℚ)^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [price, z, x]
  | succ d hd ih =>
    have h : (9 : ℚ) ≤ d := by exact_mod_cast hd
    have step : ((d:ℚ)+1) * price (d+1) ≤ 2 * d * price d := by
      calc
        _ ≤ ((d:ℚ)+1) * (6/5 * price d) :=
          mul_le_mul_of_nonneg_left (price_step d (by omega)) (by positivity)
        _ = (((d:ℚ)+1) * (6/5)) * price d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (price_nonneg d)
    rw [pow_succ, Nat.cast_succ]
    linarith [x_pos]

private lemma large {A B : ℚ} (a b D d : ℕ) (hd : 9 ≤ d)
    (lo : A ≤ 526496) (hi : 7270 ≤ B) : test D (weights a b) A B d := by
  have r : room (weights a b) D d = 0 := by
    simp [room, weights, show ¬ d ≤ 2 by omega, show d ≠ 3 by omega]
  have pos : (0 : ℚ) ≤ ↑(sendCost (weights a b) d) := by positivity
  have hh := mul_le_mul_of_nonneg_right hi (show (0:ℚ) ≤ 2 ^ d by positivity)
  unfold test
  rw [r, Nat.cast_zero]
  linarith only [pos, hh, x_pos, pow_pos z_pos d, lo, tail d hd]

private lemma at_29 (d : ℕ) : test 29 (weights 492 297) 526496 7296 d := by
  by_cases hd : 9 ≤ d
  · exact large _ _ _ _ hd le_rfl (by norm_num)
  interval_cases d <;> norm_num [test, weights, room, sendCost, branches, price, z, x]

private lemma at_30 (d : ℕ) : test 30 (weights 484 292) 526200 7288 d := by
  by_cases hd : 9 ≤ d
  · exact large _ _ _ _ hd (by norm_num) (by norm_num)
  interval_cases d <;> norm_num [test, weights, room, sendCost, branches, price, z, x]

private lemma at_32 (d : ℕ) : test 32 (weights 472 282) 525650 7270 d := by
  by_cases hd : 9 ≤ d
  · exact large _ _ _ _ hd (by norm_num) le_rfl
  interval_cases d <;> norm_num [test, weights, room, sendCost, branches, price, z, x]

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}

theorem linear_29 (ht : G.CliqueFree 3) :
    916896 * meanIndepSize G < 650000 * (G.indepNum : ℚ) +
      3648 * (Fintype.card V : ℚ) + 123 * (excess G 29 : ℚ) := by
  have h := criterion ht (falling (by decide)) at_29
  rw [show weights 492 297 0 = 492 by decide, Nat.cast_ofNat] at h
  linarith only [h]

theorem linear_30 (ht : G.CliqueFree 3) :
    916744 * meanIndepSize G < 650000 * (G.indepNum : ℚ) +
      3644 * (Fintype.card V : ℚ) + 121 * (excess G 30 : ℚ) := by
  have h := criterion ht (falling (by decide)) at_30
  rw [show weights 484 292 0 = 484 by decide, Nat.cast_ofNat] at h
  linarith only [h]

theorem linear_32 (ht : G.CliqueFree 3) :
    916460 * meanIndepSize G < 650000 * (G.indepNum : ℚ) +
      3635 * (Fintype.card V : ℚ) + 118 * (excess G 32 : ℚ) := by
  have h := criterion ht (falling (by decide)) at_32
  rw [show weights 472 282 0 = 472 by decide, Nat.cast_ofNat] at h
  linarith only [h]

end
end TriangleFreeIndependenceRatio.Moves
