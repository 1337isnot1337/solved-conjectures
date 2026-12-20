import Conjectures.UlamLowScale

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

theorem good (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, 0 < m → Window k n m → Good k n m := by
  obtain ⟨pa,pb,ba,gap,_,_,_⟩ := margins hk
  filter_upwards [eventually_gt_atTop 1,log_large,window_power hk,
    Moment.log_growth 1 (show (0:ℝ) < 1/100 by norm_num) zero_lt_one,
    Moment.log_growth 1 pa zero_lt_one, Moment.log_growth (2*k+1) pa zero_lt_one]
    with n big hl pow lc small large
  intro m hm win
  have hn : 1 < (n:ℝ) := by exact_mod_cast big
  have pn : 0 < (n:ℝ) := by linarith
  have l := log_pos hn
  obtain ⟨lo,hi⟩ := pow win
  rw [one_mul,pow_one] at lc small
  rw [one_mul] at large
  refine ⟨hk,hn,hm,hl,hi.trans (rpow_le_one_of_one_le_of_nonpos hn.le (by linarith)),
    ?_,one_margin hk hn lo hi lc,?_⟩
  · calc
      _ ≤ (n:ℝ)^(1-3*a k)*(n:ℝ)^(a k)*(n:ℝ)^b k :=
        mul_le_mul_of_nonneg_right (mul_le_mul (Moment.size_cap hk hn hi) small l.le
          (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← rpow_add pn,← rpow_add pn]
        exact rpow_le_self_of_one_le hn.le (by linarith)
  refine le_trans ?_ (win.alignment hk hn hl hm).1
  rw [rpow_neg pn.le,rpow_neg l.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ (by positivity),show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast; rfl,
    rpow_natCast,mul_comm,← pow_succ]
  exact large

variable (g : Good k n m)
include g

theorem Good.pn : 0 < (n:ℝ) := zero_lt_one.trans g.nn
theorem Good.pl : 0 < log n := log_pos g.nn
theorem Good.ps : 0 < s m := s_pos g.pm
theorem Good.pp : 0 < p n m := by
  have u := g.pm
  have v := g.pn
  unfold p
  positivity

theorem Good.nb : 1 ≤ (n:ℝ)^b k := one_le_rpow g.nn.le (margins g.hk).2.1.le
theorem Good.na : (n:ℝ)^(-a k) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos g.nn.le (neg_nonpos.mpr (margins g.hk).1.le)

end
end Ulam.Low
