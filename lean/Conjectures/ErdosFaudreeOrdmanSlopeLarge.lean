import Conjectures.ErdosFaudreeOrdmanSlopeScales

/-! One fixed choice of the three scales covers every large group. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
noncomputable section

private theorem lower (b : ℝ) :
    2023/2000*b-6901/24000 ≤ scale (4/5) (2/3) (3/2) (501/1000) b := by
  unfold scale μ ν
  linarith only [gain_lower (4/5*b),gain_lower (2/3*b),gain_lower (3/2*b)]

theorem large_plan {A : ℝ} (ha : 4 ≤ A) : Plan A := by
  have rule : Rule (scale (4/5) (2/3) (3/2) (501/1000)) (2*(501/1000)/(3/2)^2) (μ/(4/5)) :=
    Rule.atom (by norm_num) (by unfold ν; norm_num) (by norm_num) (by norm_num)
      (by unfold μ ν; norm_num)
  have lim : limit ≤ 82843/100000 := by unfold limit; linarith [threshold.1]
  have base := lower A
  have mul := mul_le_mul_of_nonneg_right threshold.1.le
    (show 0 ≤ scale (4/5) (2/3) (3/2) (501/1000) A by linarith only [base,ha])
  refine ⟨_,_,_,rule,?_,?_,?_⟩
  · unfold μ
    linarith only [lim,threshold.1,base,mul,ha]
  · linarith only [threshold.1,base,ha,mul_le_mul_of_nonneg_right lim (by linarith : 0 ≤ A)]
  intro b hb _
  linarith only [threshold.1,base,mul,ha,lower b,hb,mul_le_mul_of_nonneg_right lim hb]

end
end ErdosFaudreeOrdmanRectangle.Slope
