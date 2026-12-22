import Conjectures.UlamOddMeans
import Conjectures.UlamOddLarge
import Conjectures.UlamOddSpace

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem high (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (size : 2*arity d ≤ n) (cost : Margin d n)
    (large : (n-d).choose (d+1) < 2*m) (sparse : 2*m ≤ n.choose (arity d)) :
    ∃ u, Witness d n m u ∧ (u:ℝ) ≤ (budget d (arity d)+1+2)*twoRate d n m := by
  obtain ⟨s,hs,b,A,ta,ca,f⟩ := large_host hm (show m ≤ n.choose (arity d) by omega)
  have j := (rate_bounds hn hm hl d).2.1
  refine tail (q := arity d) (z := 1) (by omega) ta ca f (by omega) hs hn hm hl
    sparse (budget_pos _ _).le zero_le_one zero_lt_one ?_ ?_
  · rw [one_mul,mul_one]
    exact (large_space hn hl size cost large b).trans j
  refine mean_bound hn (by omega) b ?_
  rw [← sq]
  linarith only [mul_le_mul_of_nonneg_left exp_one_lt_three.le
    (show 0 ≤ (m:ℝ)^2/n^(arity d) by positivity),j,(rate_bounds hn hm hl d).1]

theorem dense (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (size : 2*arity d ≤ n) (big : n.choose (arity d) < 2*m) (fit : m ≤ n.choose (arity d)) :
    ∃ u, Witness d n m u ∧ (u:ℝ) ≤ 2*loss (arity d)*twoRate d n m := by
  refine ⟨m,trivial_witness d fit,?_⟩
  have v : (n:ℝ)^(arity d) ≤ 2*(loss (arity d):ℝ)*m := by
    exact_mod_cast (volume_full size).trans ((Nat.mul_le_mul_left _ big.le).trans_eq (by ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_bounds hn hm hl d).2.1
    (by positivity : (0:ℝ) ≤ 2*loss (arity d)))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg m)]

end
end Ulam.Odd.Construction
