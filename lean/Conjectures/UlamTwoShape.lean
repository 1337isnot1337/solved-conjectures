import Conjectures.UlamTwoBudget

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem transition_bound {x t a b j : ℝ} (hx : 1 < x) (ha : 1 ≤ a)
    (hl : 1 ≤ log x) (r : x ≤ 6*b*a) (hc : t ≤ 2*a) (op : rate 2 x * log x = x*t)
    (h : j ≤ 1500*a*log x + 1) :
    1/20000 * rate 2 x * j ≤ b*a^3 := by
  have z : 0 < x := by linarith
  have y : 0 < log x := by linarith
  have p : 0 < a := by linarith
  have pr : 0 ≤ rate 2 x := by simp only [rate,↓reduceIte]; positivity
  have f : j ≤ 1501*a*log x := by linarith only [h,one_le_mul_of_one_le_of_one_le ha hl]
  have s := mul_le_mul_of_nonneg_left f pr
  have d := mul_le_mul_of_nonneg_left hc (show 0 ≤ x*a by positivity)
  have v := mul_le_mul_of_nonneg_right r (sq_nonneg a)
  linarith only [s,d,v,congrArg (fun z => z*a) op,show 0 ≤ x*a^2 by positivity]

theorem many_pairs {b : ℕ} (hn : 8 ≤ n) (room : 3*b*a ≤ n) (cap : 16*a^2 ≤ n) :
    2*(b*a^3) ≤ (n-1).choose 2 := by
  have r : 3*(b:ℝ)*a ≤ n := by exact_mod_cast room
  have s : 16*(a:ℝ)^2 ≤ n := by exact_mod_cast cap
  have t := pairs_size (n := n) (by omega)
  have e : 2*((b:ℝ)*a^3) ≤ ((n-1).choose 2:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg (a:ℝ)),
      mul_le_mul_of_nonneg_left s (Nat.cast_nonneg n), t,
      show (0:ℝ) ≤ b*(a:ℝ)^3 by positivity]
  exact_mod_cast e

end Examples
end
end Ulam
