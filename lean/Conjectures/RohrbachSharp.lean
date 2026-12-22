import Conjectures.RohrbachRecovery
import Conjectures.RohrbachNormalized

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem Recovery.upper (h : Recovery C) (p : Grids a c) (hc : 0 < c) :
    C*c ≤ 2*a^2 := by
  let l := a * Real.sqrt (2/c)
  have hl : Tendsto (fun Q : ℕ => l + 1/(Q:ℝ)) atTop (𝓝 l) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=l)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have ht := ((small 8).pow 2).mul (hl.pow 2)
  rw [one_pow,one_mul] at ht
  have hu : C ≤ l^2 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    obtain ⟨n,k,w,hn,hk,hw,ha,hm⟩ := pick_grid p hc Q (threshold 2 Q) hQ
    have hv : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (h hn hQ hk hw ha).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (div_le_iff₀ hv).mpr
    have ho := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) hm 2
    rw [mul_pow,Real.sq_sqrt hv.le] at ho
    exact ho
  apply (mul_le_mul_of_nonneg_right hu hc.le).trans
  rw [show l^2 = a^2 * (2/c) by unfold l;rw [mul_pow,Real.sq_sqrt (by positivity)],
    mul_assoc,div_mul_cancel₀ _ hc.ne',mul_comm]

end
end Rohrbach
