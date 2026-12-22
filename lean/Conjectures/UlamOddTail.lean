import Conjectures.UlamOddLinkSample
import Conjectures.UlamOddExponent

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

/-- The two regimes share an entropy bound and a mean bound. -/
theorem tail (eq : arity d = h+q) (ta : Uniform (arity d) A) (ha : m ≤ A.card)
    (conf : Confined A h s) (hh : h ≤ n) (hs : s ≤ n)
    (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n) (sparse : 2*m ≤ (n-h).choose q)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hz : 0 < z)
    (space : (s:ℝ)*log n ≤ E*twoRate d n m*z)
    (mean : 3*(s:ℝ)^q*(2*m/((n-h).choose q:ℝ))*exp z ≤ D*twoRate d n m) :
    ∃ u, Witness d n m u ∧ (u:ℝ) ≤ (D+E+2)*twoRate d n m := by
  have r := (rate_bounds hn hm hl d).1
  have p : 0 < twoRate d n m := by linarith only [r]
  let u := ⌈(D+E+1)*twoRate d n m⌉₊
  have hu : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have lo : (D+E+1)*twoRate d n m ≤ (u:ℝ) := Nat.le_ceil _
  have hi : (u:ℝ) < (D+E+1)*twoRate d n m + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨u, sample (z := z) eq ta ha conf hh hs hu (by omega) sparse ?_ ?_,by linarith only [hi,r]⟩
  · rw [← exp_log (by positivity : (0:ℝ)<n),← exp_nat_mul,exp_lt_exp]
    have l : E*twoRate d n m < (u:ℝ) := lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by linarith only [hD]) p) lo
    exact lt_of_le_of_lt space (mul_lt_mul_of_pos_right l hz)
  exact mean.trans ((mul_le_mul_of_nonneg_right (show D ≤ D+E+1 by linarith only [hE]) p.le).trans lo)

end
end Ulam.Odd.Construction
