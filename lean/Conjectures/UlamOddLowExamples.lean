import Conjectures.UlamOddMeans
import Conjectures.UlamOddSmall

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem low_cost (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (small : 2*m ≤ (n-d).choose (d+1)) (he : x = max 1 (scale d n m)) :
    x^(d+1)*m/n^(d+1)*exp (denom d n x/2) ≤ 6*twoRate d n m := by
  have a := (small_scale hn hm small he).1
  refine le_trans ?_ (rate_exp hn hm hl he)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hx : 1 ≤ x := he.symm ▸ le_max_left _ _
  have px : 0 < x := by linarith
  calc
    _ ≤ x^(d+1)*(n^d*x^(d+1))/n^(d+1) := by gcongr
    _ = x*x^(arity d)/n := by
      have e : x^(d+1)*x^(d+1) = x*x^(arity d) := by
        rw [← pow_add,← pow_succ',show d+1+(d+1) = arity d+1 by unfold arity; omega]
      rw [← e,pow_succ (n:ℝ)]
      field_simp

theorem low (hd : 2 ≤ d) (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (size : 2*arity d ≤ n) (big : (2*factor d^2)^3 ≤ (n:ℝ))
    (small : 2*m ≤ (n-d).choose (d+1)) :
    ∃ u, Witness d n m u ∧ (u:ℝ) ≤ (budget d (d+1)+2*factor d+2)*twoRate d n m := by
  let x := max 1 (scale d n m)
  obtain ⟨s,hs,a,A,ta,ca,f⟩ := small_host hd hn hm small (x := x) rfl big
  have h : 0 < denom d n x := lt_of_lt_of_le zero_lt_one (denom_one ..)
  have j : 0 ≤ factor d := zero_le_one.trans (factor_one d)
  have t := (div_le_iff₀ h).mp (max_bounds hn hm hl (x := x) rfl).2
  have eq : arity d = d+(d+1) := by unfold arity; omega
  rw [eq] at size
  refine tail eq ta ca f (by omega) hs hn hm hl small (budget_pos _ _).le
    (by positivity) (half_pos h) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ log n),
      mul_le_mul_of_nonneg_left t j]
  refine mean_bound hn size ?_ (low_cost hn hm hl small (x := x) rfl)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) a _

end
end Ulam.Odd.Construction
