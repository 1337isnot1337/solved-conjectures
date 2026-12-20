import Conjectures.UlamExamplesLow
import Conjectures.UlamSmallExample

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem low_range {b : ℕ} {x : ℝ} (hn : 16 ≤ n) (hl : 1 ≤ log n)
    (hm : 2*m ≤ (n-1).choose 2) (he : x = max 1 (sqrt ((m:ℝ)/n)))
    (hs : 3*a ≤ n) (room : 3*b*a ≤ n) (enough : m ≤ b*a^3) (ha : (a:ℝ) ≤ 4*x) :
    ∃ u : ℕ, Witness n m u ∧ (u:ℝ) ≤ 200000*twoRate n (sqrt ((m:ℝ)/n)) := by
  have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have z : 0 < (n:ℝ) := by linarith
  have hx : 1 ≤ x := he.symm ▸ le_max_left _ _
  have px : 0 < x := by linarith
  have tx : sqrt ((m:ℝ)/n) ≤ x := he.symm ▸ le_max_right _ _
  have scale : (m:ℝ) ≤ n*x^2 := by
    rw [← div_le_iff₀' z]
    exact (sq_sqrt (by positivity : 0 ≤ (m:ℝ)/n)).symm.trans_le
      (pow_le_pow_left₀ (sqrt_nonneg _) tx 2)
  have ht : 0 < (n-1).choose 2 := Nat.choose_pos (by omega)
  have h : 0 < twoRate n x := lt_of_lt_of_le (by norm_num) (rate_bounds hl px.le).1
  let u := ⌈50000*twoRate n x⌉₊
  have hu : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have ceil : 50000*twoRate n x ≤ (u:ℝ) := Nat.le_ceil _
  have ex := small (by omega) hs room enough hu ht hm (sparse_space p hl hx ha ceil)
    ((sparse_mean hn hl hx ha scale).trans ceil)
  refine ⟨u,ex,?_⟩
  have lim : (u:ℝ) < 50000*twoRate n x + 1 := Nat.ceil_lt_add_one (by positivity)
  have t := rate_max (t := sqrt ((m:ℝ)/n)) p hl (sqrt_nonneg _)
  rw [← he] at t
  linarith only [t,lim,(rate_bounds hl (sqrt_nonneg ((m:ℝ)/n))).1]

end Examples
end
end Ulam
