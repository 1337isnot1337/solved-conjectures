import Conjectures.ErdosFaudreeOrdmanSlopeScales

/-! For a group with mass from 0.94 to 4, normalize each list length
by that mass. A linear lower bound for the second group's gain suffices
with the mixtures below. This reduces each interval to four affine tests. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
open Matching
noncomputable section

variable {A h s z d e h' s' z' d' e' : ℝ}

private def Summary (A h s z d e : ℝ) :=
  ∃ F : ℝ → ℝ, Rule F (A*d) (A*e) ∧ F A = A*h ∧ ∀ b, s*b-A*z ≤ F b

private theorem Summary.mix (p : Summary A h s z d e) (q : Summary A h' s' z' d' e')
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Summary A (a*h+b*h') (a*s+b*s') (a*z+b*z') (a*d+b*d') (a*e+b*e') := by
  obtain ⟨F,p,hf,lf⟩ := p
  obtain ⟨G,q,hg,lg⟩ := q
  have r := p.mix q ha hb hab
  rw [show a*(A*d)+b*(A*d')=A*(a*d+b*d') by ring,
    show a*(A*e)+b*(A*e')=A*(a*e+b*e') by ring] at r
  refine ⟨_,r,by rw [hf,hg]; ring,?_⟩
  intro x
  linarith only [mul_le_mul_of_nonneg_left (lf x) ha,mul_le_mul_of_nonneg_left (lg x) hb]

private theorem trial (ha : 0 < A) (u v w : ℝ) (hu : 0 < u) (hv : 2*ν*A ≤ v)
    (hw : 0 < w) (hp : μ*u + ν*v ≤ A) :
    Summary A (μ/u*gain u + ν/v*gain v + (A-μ*u-ν*v)/w^2*gain w)
      (μ+ν+(A-μ*u-ν*v)/w) ((μ/u+ν/v+(A-μ*u-ν*v)/w^2)/4)
      (2*(A-μ*u-ν*v)/w^2) (μ/u) := by
  have vp := lt_of_lt_of_le (show 0 < 2*ν*A by have := ν_pos; positivity) hv
  let g := (A-μ*u-ν*v)/A
  have hg : 0 ≤ g := div_nonneg (by linarith) ha.le
  have key : μ*(u/A)+ν*(v/A)+g ≤ 1 := by
    unfold g
    field_simp
    linarith
  have rule := Rule.atom (div_pos hu ha) ((le_div_iff₀ ha).mpr hv) (div_pos hw ha) hg key
  have ee : μ/(u/A) = A*(μ/u) := by field_simp
  have dd : 2*g/(w/A)^2 = A*(2*(A-μ*u-ν*v)/w^2) := by unfold g; field_simp
  rw [ee,dd] at rule
  refine ⟨_,rule,?_,?_⟩
  · unfold scale
    rw [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ ha.ne']
    unfold g
    field_simp
  intro b
  have k1 := mul_le_mul_of_nonneg_left (gain_lower (u/A*b))
    (div_nonneg μ_pos.le (div_pos hu ha).le)
  have k2 := mul_le_mul_of_nonneg_left (gain_lower (v/A*b))
    (div_nonneg ν_pos.le (div_pos vp ha).le)
  have k3 := mul_le_mul_of_nonneg_left (gain_lower (w/A*b))
    (div_nonneg hg (sq_nonneg (w/A)))
  refine le_trans ?_ (add_le_add (add_le_add k1 k2) k3)
  unfold g
  exact le_of_eq (by field_simp; ring)

private theorem Summary.finish (p : Summary A h s z d e) (ha : 0 < A) (m : ℝ) (hm : 0 < m)
    (z0 : 82843/100000*e ≤ 17157/100000*h+17157/100000*(2/m-A/m^2)-d)
    (z1 : 82843/100000 ≤ h+17157/100000*(2/m-A/m^2)-d)
    (b0 : z ≤ 17157/100000*h+17157/100000*(2/m-A/m^2)-d)
    (b1 : z+82843/100000 ≤ 17157/100000*h+17157/100000*(2/m-A/m^2)-d+s) : Plan A := by
  obtain ⟨F,r,hf,lf⟩ := p
  have hq : A*(17157/100000*(2/m-A/m^2)) ≤ κ := by
    refine le_trans ?_ threshold.1.le
    field_simp
    linarith only [sq_nonneg (m-A)]
  have ah := mul_le_mul_of_nonneg_right threshold.1.le (r.nn A).1
  have lim : limit ≤ 82843/100000 := by unfold limit; linarith [threshold.1]
  rw [hf] at ah
  refine ⟨_,_,_,r,?_,?_,?_⟩
  · rw [hf]
    linarith only [ah,hq,mul_le_mul_of_nonneg_left z0 ha.le,
      mul_le_mul_of_nonneg_right lim (r.nn A).2]
  · rw [hf]
    linarith only [hq,mul_le_mul_of_nonneg_left z1 ha.le,mul_le_mul_of_nonneg_right lim ha.le]
  intro b hb hba
  rw [hf]
  linarith only [ah,hq,lf b,mul_le_mul_of_nonneg_right lim hb,
    mul_le_mul_of_nonneg_left b0 (sub_nonneg.mpr hba),mul_le_mul_of_nonneg_left b1 hb]

private theorem g1 : gain 1 = 1 := by
  rw [gain,show ⌊(1 : ℝ)⌋₊ = 1 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g2 : gain 2 = 2 := by
  rw [gain,show ⌊(2 : ℝ)⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g3 : gain 3 = 3 := by
  rw [gain,show ⌊(3 : ℝ)⌋₊ = 3 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g4 : gain 4 = 4 := by
  rw [gain,show ⌊(4 : ℝ)⌋₊ = 4 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g5 : gain 5 = 5 := by
  rw [gain,show ⌊(5 : ℝ)⌋₊ = 5 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g6 : gain 6 = 6 := by
  rw [gain,show ⌊(6 : ℝ)⌋₊ = 6 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g7 : gain 7 = 7 := by
  rw [gain,show ⌊(7 : ℝ)⌋₊ = 7 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g675 : gain (675/1000) = (675/1000-0)^2 + 0 := by
  rw [gain,show ⌊((675/1000) : ℝ)⌋₊ = 0 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem g1060 : gain (1060/1000) = (1060/1000-1)^2 + 1 := by
  rw [gain,show ⌊((1060/1000) : ℝ)⌋₊ = 1 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)]
  norm_num

private theorem row940 (l : 940/1000 ≤ A) (r : A ≤ 1040/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 1 1 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 2 (675/1000) 4 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (750/1000) (250/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (1980/2000) (by norm_num)
  all_goals simp only [g1,g5,g2,g675,g4]; norm_num [μ,ν]; linarith only [l,r]

private theorem row1040 (l : 1040/1000 ≤ A) (r : A ≤ 1550/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 2 1 4 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply r0.finish
    ha (2590/2000) (by norm_num)
  all_goals simp only [g2,g1,g4]; norm_num [μ,ν]; linarith only [l,r]

private theorem row1550 (l : 1550/1000 ≤ A) (r : A ≤ 1640/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 1 (1060/1000) 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 2 (1060/1000) 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (202/1000) (798/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (3190/2000) (by norm_num)
  all_goals simp only [g1,g1060,g5,g2]; norm_num [μ,ν]; linarith only [l,r]

private theorem row1640 (l : 1640/1000 ≤ A) (r : A ≤ 1730/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 1 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 2 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (308/1000) (692/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (3370/2000) (by norm_num)
  all_goals simp only [g1,g2,g5]; norm_num [μ,ν]; linarith only [l,r]

private theorem row1730 (l : 1730/1000 ≤ A) (r : A ≤ 1865/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 1 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 2 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (217/1000) (783/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (3595/2000) (by norm_num)
  all_goals simp only [g1,g2,g5]; norm_num [μ,ν]; linarith only [l,r]

private theorem row1865 (l : 1865/1000 ≤ A) (r : A ≤ 2000/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 1 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 2 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (113/1000) (887/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (3865/2000) (by norm_num)
  all_goals simp only [g1,g2,g5]; norm_num [μ,ν]; linarith only [l,r]

private theorem row2000 (l : 2000/1000 ≤ A) (r : A ≤ 2500/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 2 2 5 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 2 2 6 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (24/1000) (976/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (4500/2000) (by norm_num)
  all_goals simp only [g2,g5,g6]; norm_num [μ,ν]; linarith only [l,r]

private theorem row2500 (l : 2500/1000 ≤ A) (r : A ≤ 3100/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 2 2 7 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 3 2 7 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (579/1000) (421/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (5600/2000) (by norm_num)
  all_goals simp only [g2,g7,g3]; norm_num [μ,ν]; linarith only [l,r]

private theorem row3100 (l : 3100/1000 ≤ A) (r : A ≤ 4000/1000) : Plan A := by
  have ha : 0 < A := by linarith
  have r0 := trial ha 2 3 7 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  have r1 := trial ha 3 3 7 (by norm_num) (by unfold ν; linarith)
    (by norm_num) (by unfold μ ν; linarith)
  apply (r0.mix r1 (174/1000) (826/1000) (by norm_num) (by norm_num) (by norm_num)).finish
    ha (7100/2000) (by norm_num)
  all_goals simp only [g2,g3,g7]; norm_num [μ,ν]; linarith only [l,r]

theorem middle_plan (lo : 47/50 ≤ A) (hi : A ≤ 4) : Plan A := by
  have l : 940/1000 ≤ A := by linarith
  rcases le_total A (1040/1000) with r|l'
  · exact row940 l r
  have l := l'
  rcases le_total A (1550/1000) with r|l'
  · exact row1040 l r
  have l := l'
  rcases le_total A (1640/1000) with r|l'
  · exact row1550 l r
  have l := l'
  rcases le_total A (1730/1000) with r|l'
  · exact row1640 l r
  have l := l'
  rcases le_total A (1865/1000) with r|l'
  · exact row1730 l r
  have l := l'
  rcases le_total A (2000/1000) with r|l'
  · exact row1865 l r
  have l := l'
  rcases le_total A (2500/1000) with r|l'
  · exact row2000 l r
  have l := l'
  rcases le_total A (3100/1000) with r|l'
  · exact row2500 l r
  have l := l'
  exact row3100 l (by linarith)

end
end ErdosFaudreeOrdmanRectangle.Slope
