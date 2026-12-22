import Conjectures.CliqueFreePackingSharpVariance
import Conjectures.CliqueFreePackingPowers

/-! Bound the costs of the three residual ranges by r^(7/4).
The common base r^(1/48) leaves room for the coefficients of the
load bound and the finite sums. -/

namespace CliqueFreePacking.Sharp
open Real Filter
open Drift (PowerBound)
noncomputable section

variable {r R : ℝ}

private theorem scale_cost {z : ℝ} (hz : 1000 ≤ z) (hr : 0 < r)
    (he : z = r ^ (1/48:ℝ)) (hR : 0 ≤ R) (hu : R ≤ z*r) :
    residualCost R (r^5)⁻¹ (r^(1/4:ℝ)) r⁻¹ (r^(1/3:ℝ)) ≤ r^(7/4:ℝ) ∧
    r^(1/4:ℝ) < r^(1/3:ℝ) ∧ R ≤ (r^5)⁻¹*r^8 := by
  have ep (i : ℤ) : z^i = r ^ ((1/48:ℝ)*i) := by
    rw [he,← rpow_intCast,← rpow_mul hr.le]
  have h1 : 1 ≤ z := by linarith
  have hs : 0 < z := by linarith
  have er : z^(48:ℤ) = r := by rw [ep]; norm_num
  have er' : z^(-48:ℤ) = r⁻¹ := by rw [zpow_neg,er]
  have eg : z^(12:ℤ) = r^(1/4:ℝ) := by rw [ep]; norm_num
  have et : z^(16:ℤ) = r^(1/3:ℝ) := by rw [ep]; norm_num
  have ew : z^(84:ℤ) = r^(7/4:ℝ) := by rw [ep]; norm_num
  have e5 : z^(-240:ℤ) = (r^5)⁻¹ := by
    rw [zpow_neg,show (240:ℤ) = 48*(5:ℕ) by norm_num,zpow_mul,zpow_natCast,er]
  have eh : 1 ≤ r^(1/3:ℝ)-r^(1/4:ℝ) := by
    rw [← et,← eg]
    have hp := zpow_le_zpow_right₀ h1 (show (13:ℤ) ≤ 16 by decide)
    rw [show (13:ℤ) = 12+1 by decide,zpow_add₀ hs.ne',zpow_one] at hp
    have hg : 1 ≤ z^(12:ℤ) := one_le_zpow₀ h1 (by decide)
    nlinarith only [hp,hg,hz]
  have bR : PowerBound z 49 R := ⟨hz,hR,hu.trans_eq (by
    rw [show (49:ℤ) = 1+48 by decide,zpow_add₀ hs.ne',zpow_one,er])⟩
  have ep' : PowerBound z (-240) (r^5)⁻¹ := e5 ▸ PowerBound.exact_pow hz _
  have ed : PowerBound z (-48) r⁻¹ := er' ▸ PowerBound.exact_pow hz _
  have eδ : PowerBound z 48 r := ⟨hz,hr.le,er.ge⟩
  have g : PowerBound z 12 (r^(1/4:ℝ)) := eg ▸ PowerBound.exact_pow hz _
  have t : PowerBound z 16 (r^(1/3:ℝ)) := et ▸ PowerBound.exact_pow hz _
  have hlow := ed.mul (bR.pow 2)
  have hmid := t.mul ((g.mul bR).add (ep'.mul ((bR.pow 2).mul eδ)))
  have hhigh := bR.mul (bR.mul ((ep'.mul bR).div eh))
  refine ⟨?_,by linarith only [eh],?_⟩
  · rw [residualCost,div_inv_eq_mul]
    exact ((hlow.add hmid).add hhigh).lower ew.le (by decide)
  have e8 : z^(384:ℤ) = r^8 := by
    rw [show (384:ℤ) = 48*(8:ℕ) by norm_num,zpow_mul,zpow_natCast,er]
  exact bR.lower (Drift.lower_mul hz e5.le e8.le) (by decide)

structure GroupScale (r R : ℝ) : Prop where
  large : 1 ≤ r
  threshold : r^(1/4:ℝ) < r^(1/3:ℝ)
  support : R ≤ (r^5)⁻¹*r^8
  variance : residualCost R (r^5)⁻¹ (r^(1/4:ℝ)) r⁻¹ (r^(1/3:ℝ)) ≤ r^(7/4:ℝ)

theorem group_scale (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ R : ℝ, 0 ≤ R → R ≤ C*r → GroupScale r R := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/48)).eventually_ge_atTop (max 1000 C)]
      with r hr hx R hR hu
  obtain ⟨hz,hc⟩ := max_le_iff.mp hx
  have hp := zero_lt_one.trans_le hr
  obtain ⟨hv,ht,hs⟩ := scale_cost hz hp rfl hR (hu.trans (mul_le_mul_of_nonneg_right hc hp.le))
  exact ⟨hr,ht,hs,hv⟩

theorem Groups.variance_bound {I : Type} [DecidableEq I] {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} (h : Groups N x (r^5)⁻¹ (r^(1/4:ℝ)) F)
    (hs : ∀ i j, j ∈ N i → i ∈ N j) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, mass x (N i) ≤ R) (sc : GroupScale r R)
    (i : I) {B : Finset I} (hb : Disjoint B (covered F)) :
    ∑ z ∈ B, x z * (mass x (N i ∩ N z))^2 ≤
      2*r^(7/4:ℝ) + 2*R^2*load N x i (covered F) := by
  have hp := zero_lt_one.trans_le sc.large
  exact (h.variance hs hx hr (by positivity) (by positivity)
    (by positivity : 0 < r⁻¹) sc.threshold i hb).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left sc.variance (by norm_num)) _)

end
end CliqueFreePacking.Sharp
