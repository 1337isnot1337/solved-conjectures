import Conjectures.DoubleAngleEdges

/-! A positive triangle has ray count one inside, zero outside. -/

namespace DoubleAngle
noncomputable section

def Correct (A B C r : ℝ) : Prop :=
  (0 ≤ r ∧ r ≤ 1) ∧ (0 < r → 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C) ∧
    (0 < A → 0 < B → 0 < C → r = 1)

private theorem back {A B C r : ℝ} (h : Correct B C A r) : Correct A B C r :=
  ⟨h.1,fun hr => ⟨(h.2.1 hr).2.2,(h.2.1 hr).1,(h.2.1 hr).2.1⟩,
    fun a b c => h.2.2 b c a⟩

private theorem low {x y z A B C : ℝ}
    (hx : x ≤ 0) (hy : 0 < y) (hz : 0 < z) (D : 0 < A+B+C)
    (t : x*A+y*B+z*C = 0) :
    Correct A B C ((if 0 < C then 1 else 0) + 0 + if B < 0 then -1 else 0) := by
  have bad : B < 0 → 0 < C := by
    intro hb
    by_contra! hc
    linarith [mul_nonpos_of_nonpos_of_nonneg hx D.le,
      mul_neg_of_pos_of_neg (sub_pos.mpr (hx.trans_lt hy)) hb,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.trans hz.le)) hc]
  by_cases hb : B < 0
  · have hc := bad hb
    simp [Correct,hc,hb,show ¬0 < B from not_lt.mpr hb.le]
  rw [ite_eq_right hb]
  by_cases hc : 0 < C
  · have b := le_of_not_gt hb
    have a : 0 ≤ A := by
      by_contra! ha
      linarith [mul_nonneg_of_nonpos_of_nonpos hx ha.le,mul_nonneg hy.le b,mul_pos hz hc]
    simp [Correct,hc,a,b,hc.le]
  simp [Correct,hc]

private theorem high {x y z A B C : ℝ}
    (hx : x ≤ 0) (hy : y ≤ 0) (hz : 0 < z) (D : 0 < A+B+C)
    (t : x*A+y*B+z*C = 0) :
    Correct A B C (0 + (if 0 < A then 1 else 0) + if B < 0 then -1 else 0) := by
  have bad : B < 0 → 0 < A := by
    intro hb
    by_contra! ha
    linarith [mul_pos hz D,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hy.trans hz.le)) hb.le,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx.trans hz.le)) ha]
  by_cases hb : B < 0
  · have ha := bad hb
    simp [Correct,ha,hb,show ¬0 < B from not_lt.mpr hb.le]
  rw [ite_eq_right hb]
  by_cases ha : 0 < A
  · have b := le_of_not_gt hb
    have c : 0 ≤ C := by
      by_contra! hc
      linarith [mul_nonpos_of_nonpos_of_nonneg hx ha.le,
        mul_nonpos_of_nonpos_of_nonneg hy b,mul_neg_of_pos_of_neg hz hc]
    simp [Correct,ha,b,c,ha.le]
  simp [Correct,ha]

def valid (a b c p : P) : Prop :=
  Correct (det b c p) (det c a p) (det a b p) (face (ray p) a b c)

private theorem rot {a b c p : P} (h : valid b c a p) : valid a b c p := by
  unfold valid
  rw [rotate (ray p) a b c]
  exact back h

theorem area_add (a b c p : P) : det a b c = det b c p + det c a p + det a b p := by
  unfold det
  ring

private theorem balance (a b c p : P) :
    (a.2-p.2)*det b c p+(b.2-p.2)*det c a p+(c.2-p.2)*det a b p = 0 := by
  unfold det
  ring

private theorem one_low {a b c p : P} (d : 0 < det a b c)
    (l : a.2 ≤ p.2) (m : p.2 < b.2) (n : p.2 < c.2) : valid a b c p := by
  rw [area_add a b c p] at d
  unfold valid face
  rw [up p a b l m, same p b c (iff_of_true m n),down p c a n l]
  exact low (sub_nonpos.mpr l) (sub_pos.mpr m) (sub_pos.mpr n) d (balance a b c p)

private theorem one_high {a b c p : P} (d : 0 < det a b c)
    (l : a.2 ≤ p.2) (m : b.2 ≤ p.2) (n : p.2 < c.2) : valid a b c p := by
  rw [area_add a b c p] at d
  unfold valid face
  rw [same p a b (iff_of_false (not_lt.mpr l) (not_lt.mpr m)),up p b c m n,down p c a n l]
  exact high (sub_nonpos.mpr l) (sub_nonpos.mpr m) (sub_pos.mpr n) d (balance a b c p)

theorem correct {a b c : P} (d : 0 < det a b c) (p : P) : valid a b c p := by
  have d' : 0 < det b c a := by rwa [← cyc]
  have d'' : 0 < det c a b := by rwa [← cyc]
  rcases lt_or_ge p.2 a.2 with x|x <;> rcases lt_or_ge p.2 b.2 with y|y <;>
    rcases lt_or_ge p.2 c.2 with z|z
  · unfold valid face
    rw [same p a b (iff_of_true x y),same p b c (iff_of_true y z),same p c a (iff_of_true z x)]
    refine ⟨by norm_num,by norm_num,fun ha hb hc => ?_⟩
    linarith [balance a b c p,mul_pos (sub_pos.mpr x) ha,
      mul_pos (sub_pos.mpr y) hb,mul_pos (sub_pos.mpr z) hc]
  · exact rot (rot (one_low d'' z x y))
  · exact rot (one_low d' y z x)
  · exact rot (one_high d' y z x)
  · exact one_low d x y z
  · exact rot (rot (one_high d'' z x y))
  · exact one_high d x y z
  · unfold valid face
    have ax := not_lt.mpr x
    have by' := not_lt.mpr y
    have cz := not_lt.mpr z
    rw [same p a b (iff_of_false ax by'),same p b c (iff_of_false by' cz),
      same p c a (iff_of_false cz ax)]
    refine ⟨by norm_num,by norm_num,fun ha hb hc => ?_⟩
    have t := balance a b c p
    have a' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr x) ha.le
    have b' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr y) hb.le
    have c' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) hc.le
    have ea : a.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (a.2-p.2)*det b c p = 0 by linarith)).resolve_right ha.ne')
    have eb : b.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (b.2-p.2)*det c a p = 0 by linarith)).resolve_right hb.ne')
    have ec : c.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (c.2-p.2)*det a b p = 0 by linarith)).resolve_right hc.ne')
    simp [det,ea,eb,ec] at d

end
end DoubleAngle
