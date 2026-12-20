import Conjectures.TenCycleSample

/-! A single choice of exponential parameter, r⁻⁴⁰, suffices for the
number of retained lines, the degrees, and the two-step routes. -/
namespace DukeErdosRodlTenCycles.Sample
noncomputable section

structure Bounds (r D s : ℕ) (p T d : ℝ) : Prop where
  pos : 0 ≤ p
  unit : p ≤ 1
  density : (s:ℝ)*p = D
  size : 0 < T
  scale : 1 ≤ T
  line : (r:ℝ) ≤ T
  card : (s:ℝ) ≤ T*d
  var : 2*(s:ℝ)*r^2 ≤ T*d
  margin : (r:ℝ)*T ≤ d
  gap : 4*d ≤ D
  avg : ((s:ℝ)*r)*p^2 + 2*d ≤ (D:ℝ)/r^12

theorem bounds {r D s : ℕ} (hr : 2 ≤ r) (hd : r^60 ≤ D) (hs : s = D*r^20) :
    Bounds r D s (1/(r:ℝ)^20) ((r:ℝ)^40) ((D:ℝ)/r^14) := by
  have hr₂ : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₁ : 1 ≤ (r:ℝ) := by linarith
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hD : 0 ≤ (D:ℝ) := by positivity
  have hd' : (r:ℝ)^60 ≤ D := by exact_mod_cast hd
  have hs' : (s:ℝ) = D*(r:ℝ)^20 := by exact_mod_cast hs
  have h : (r:ℝ)^40 * (D/r^14 : ℝ) = D*(r:ℝ)^26 := by
    field_simp
  have hr₄ : 4 ≤ (r:ℝ)^2 := by nlinarith
  have mono {a b : ℕ} (hab : a ≤ b) : (r:ℝ)^a ≤ (r:ℝ)^b :=
    pow_le_pow_right₀ hr₁ hab
  constructor
  · positivity
  · exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hr₁) |>.trans_eq one_div_one
  · rw [hs']
    field_simp
  · positivity
  · exact one_le_pow₀ hr₁
  · simpa using mono (show 1 ≤ 40 by decide)
  · rw [h, hs']
    exact mul_le_mul_of_nonneg_left (mono (by decide)) hD
  · rw [h, hs', show 2 * ((D:ℝ)*r^20) * r^2 = D * (2 * (r:ℝ)^22) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hD
    calc
      _ ≤ (r:ℝ)*r^22 := by gcongr
      _ = (r:ℝ)^23 := by ring
      _ ≤ _ := mono (by decide)
  · rw [le_div_iff₀ (by positivity : 0 < (r:ℝ)^14),
      show (r:ℝ)*r^40*r^14 = (r:ℝ)^55 by ring]
    exact (mono (by decide)).trans hd'
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (r:ℝ)^14), mul_comm 4]
    exact mul_le_mul_of_nonneg_left (hr₄.trans (mono (by decide))) hD
  · rw [hs']
    have h₁ : ((D:ℝ)*r^20*r)*(1/(r:ℝ)^20)^2 = (D:ℝ)/r^19 := by
      field_simp
    have h₂ := div_le_div_of_nonneg_left hD (by positivity : 0 < (r:ℝ)^14)
      (mono (show 14 ≤ 19 by decide))
    rw [h₁]
    refine le_trans (b := 3*((D:ℝ)/r^14)) (by linarith only [h₂]) ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      show (D:ℝ)*r^14 = (r:ℝ)^2*(D*r^12 : ℝ) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr₄]) (by positivity)

end
end DukeErdosRodlTenCycles.Sample
