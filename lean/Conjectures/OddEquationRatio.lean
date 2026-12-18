import Conjectures.OddEquationError
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

namespace OddEquation
open Finset
noncomputable section

open Filter

theorem eventually_mul {x : ℝ} (hx : 0 < x) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < x*n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (C/x)
  exact (eventually_ge_atTop k).mono fun n hn =>
    (div_lt_iff₀' hx).mp (hk.trans_le (by exact_mod_cast hn))

theorem Err.nonneg {C a : ℝ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, 1 ≤ n → Err n C (f n) a) : 0 ≤ a := by
  by_contra! hneg
  obtain ⟨n,hn,hb⟩ := ((eventually_ge_atTop 1).and
    (eventually_mul (sub_pos.mpr hneg) C)).exists
  exact (hf n).not_gt ((h n hn).below hn hb)

theorem Err.large {C a : ℝ} {f : ℕ → ℝ} (ha : 0 < a)
    (h : ∀ n, 1 ≤ n → Err n C (f n) a) : ∀ᶠ n : ℕ in atTop, a/2 ≤ f n := by
  apply ((eventually_ge_atTop 1).and (eventually_mul (show 0 < a-a/2 by linarith) C)).mono
  exact fun n hn => ((h n hn.1).above hn.1 hn.2).le

theorem Err.ratio {n : ℕ} {C D a b x y t K : ℝ}
    (h : Err n C x a) (k : Err n D y b) (hb : 0 < b) (hy : b/2 ≤ y)
    (ht : t*b = a) (hk : |t| ≤ K) : Err n ((C+K*D)/(b/2)) (x/y) t := by
  have hp := half_pos hb
  have hpy := hp.trans_le hy
  have hs := h.add (k.smul (-t))
  rw [neg_mul,neg_mul,ht,add_neg_cancel,Err,sub_zero,abs_neg] at hs
  rw [Err,div_sub' hpy.ne',mul_comm y,abs_div,abs_of_pos hpy,div_mul_eq_mul_div,sub_eq_add_neg]
  have hd : 0 ≤ D := le_trans (by positivity : 0 ≤ |y-b| * (n:ℝ)) k
  have hs' := hs.trans (add_le_add_right (mul_le_mul_of_nonneg_right hk hd) C)
  exact div_le_div₀ (le_trans (by positivity) hs') hs' hp hy

end
end OddEquation
