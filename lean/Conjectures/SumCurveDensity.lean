import Conjectures.SumCurveMaximum
import Conjectures.SumCurveRealize

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

def freq (k : ℕ → ℕ) (N : ℕ) : ℝ := (k N:ℝ)/Real.sqrt N

structure Density (k : ℕ → ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  tends : Tendsto (freq k) atTop (𝓝 c)

def lower (k : ℕ → ℕ) := liminf (fun N => ratio N (k N)) atTop

variable {k : ℕ → ℕ}

theorem lower_bound (k : ℕ → ℕ) : 0 ≤ lower k :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x:=(2:ℝ))
    (fun N => ratio_upper N (k N))) (Eventually.of_forall fun N => ratio_nonneg N (k N))

theorem root_large : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem Density.fits (h : Density k c) : ∀ᶠ N in atTop, k N ≤ N := by
  filter_upwards [h.tends.eventually (gt_mem_nhds (show c < c+1 by linarith)),
    root_large.eventually (eventually_ge_atTop (c+1)),eventually_gt_atTop 0] with N hu hl hp
  have hz : 0 < Real.sqrt N := by positivity
  have hm := (div_le_iff₀ hz).mp (show (k N:ℝ)/Real.sqrt N ≤ Real.sqrt N from hu.le.trans hl)
  rw [← sq,Real.sq_sqrt (by positivity)] at hm
  exact_mod_cast hm

theorem Built.below (h : Built n Q w a x) (hx : 0 < x)
    (hN : (n+6)*x^2 ≤ N) (hk : k N ≤ N)
    (hfit : overhead Q*a < freq k N * Real.sqrt (n+6:ℝ)) :
    kept n Q w * (x:ℝ)^2 ≤ maximum N (k N) := by
  obtain ⟨A,hi,hA,hb⟩ := h
  have hN' : 0 < N := (mul_pos (by omega) (pow_pos hx 2)).trans_le hN
  have hr : Real.sqrt (n+6:ℝ)*x ≤ Real.sqrt N := by
    have hl : (n+6:ℝ)*(x:ℝ)^2 ≤ N := by exact_mod_cast hN
    simpa only [Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ)+6),
      Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) x)] using Real.sqrt_le_sqrt hl
  have hf : 0 ≤ freq k N := by unfold freq;positivity
  have ht : (A.card:ℝ) ≤ k N := by
    apply hA.trans
    apply (mul_le_mul_of_nonneg_right hfit.le (Nat.cast_nonneg _)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hr hf).trans
    rw [freq,div_mul_cancel₀ _ (by positivity)]
  have hs : Inside N A := hi.trans (Icc_subset_Icc_right (by exact_mod_cast hN))
  exact hb.trans (Nat.cast_le.mpr (extend hs (by exact_mod_cast ht) hk))

end
end SumCurve
