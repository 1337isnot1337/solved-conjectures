import Conjectures.ErdosFaudreeOrdmanSlopeScales

/-! Lists with each group mean at most one have quadratic gain. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
open Matching
noncomputable section

variable {A : ℝ}

private theorem square_plan {t v : ℝ} (ht : 0 < t) (hv : 2*ν ≤ v)
    (ta : t*A ≤ 1) (va : v*A ≤ 1) (balance : μ*t+ν*v=1)
    (loss : limit*(μ/t) ≤ κ*A^2+κ) : Plan A := by
  have hv' : 0 < v := lt_of_lt_of_le (by linarith [ν_pos]) hv
  refine ⟨_,_,_,Rule.atom ht hv zero_lt_one le_rfl (by linarith),?_⟩
  have eq (b : ℝ) (hb : b ≤ A) : scale t v 1 0 b = b^2 := by
    rw [scale,gain_small ((mul_le_mul_of_nonneg_left hb ht.le).trans ta),
      gain_small ((mul_le_mul_of_nonneg_left hb hv'.le).trans va)]
    calc
      _ = (μ*t+ν*v)*b^2 := by field_simp; ring
      _ = _ := by rw [balance,one_mul]
  rw [eq A le_rfl]
  refine ⟨by simpa using loss,?_,?_⟩
  · rw [limit_eq,κ]
    linarith [sq_nonneg (A-c)]
  intro b _ hb
  rw [eq b hb,limit_eq,κ]
  linarith [sq_nonneg (b-c),mul_nonneg (sq_nonneg c) (sq_nonneg A)]

private theorem medium_plan (hl : 271/400 ≤ A) (hu : A ≤ 47/50) : Plan A := by
  have ha : 0 < A := by linarith
  have ht : 0 < 1/A := by positivity
  have hv : 2*ν ≤ 1/A := by rw [le_div_iff₀ ha]; unfold ν; linarith
  have budget : μ*(1/A)+ν*(1/A)+0 ≤ 1 := by
    rw [add_zero,← add_mul,mul_one_div,div_le_iff₀ ha]
    unfold μ ν
    linarith
  have formula (b : ℝ) (hb : b ≤ A) : scale (1/A) (1/A) 1 0 b = 271/400*b^2/A := by
    have h1 : 1/A*b ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ ha]
      linarith
    rw [scale,gain_small h1]
    unfold μ ν
    field_simp
    ring
  refine ⟨_,_,_,Rule.atom ht hv zero_lt_one le_rfl budget,?_⟩
  have eq : scale (1/A) (1/A) 1 0 A = 271/400*A := by rw [formula _ le_rfl]; field_simp
  rw [eq]
  have lower := threshold.1.le
  have prod := mul_le_mul_of_nonneg_right lower ha.le
  have lim : limit ≤ 82843/100000 := by unfold limit; linarith
  have limA := mul_le_mul_of_nonneg_right lim ha.le
  refine ⟨?_,?_,?_⟩
  · rw [div_div_eq_mul_div,div_one,μ]
    linarith only [lower,prod,limA,hu]
  · linarith only [lower,limA,hu]
  intro b _ hb
  rw [formula _ hb,limit_eq]
  have cb : 2*c*b ≤ 271/400*b^2/A+κ*A/(271/400) := by
    rw [κ]
    field_simp
    linarith only [sq_nonneg (271*b-400*c*A)]
  have hκ : κ*A/(271/400) ≤ κ*(271/400*A)+κ := by
    linarith only [mul_le_mul_of_nonneg_left hu κ_pos.le,κ_pos]
  linarith only [cb,hκ]

theorem small_plan (hu : A ≤ 47/50) : Plan A := by
  have lim : limit ≤ 82843/100000 := by unfold limit; linarith [threshold.1]
  rcases le_total A (1/2) with h|h
  · apply square_plan (t:=2) (v:=116/129) (by norm_num) (by unfold ν; norm_num)
      (by linarith) (by linarith) (by unfold μ ν; norm_num)
    unfold μ
    linarith only [lim,threshold.1,mul_nonneg κ_pos.le (sq_nonneg A)]
  rcases le_total A (271/400) with u|u
  · apply square_plan (t:=400/271) (v:=400/271) (by norm_num) (by unfold ν; norm_num)
      (by linarith) (by linarith) (by unfold μ ν; norm_num)
    unfold μ
    have aa : 1/4 ≤ A^2 := by nlinarith
    linarith only [lim,threshold.1,mul_le_mul_of_nonneg_left aa κ_pos.le]
  exact medium_plan u hu

end
end ErdosFaudreeOrdmanRectangle.Slope
