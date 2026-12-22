import Conjectures.ErdosFaudreeOrdmanFiveHighBase

/-! Fix the more favorable of the two slack formulas at the right
endpoint. The choice will be kept fixed when the center penalty moves. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

def pick (s R h : ℝ) : Shape :=
  if R ≤ lower s ∧ slack s R h .big < slack s R h .extra then .extra else .big

def bonus (s R h : ℝ) := slack s R h (pick s R h)

def selected (s R h : ℝ) (a : Shape) : Prop :=
  a = .small ∨ a = pick s R h

variable {s t R T A D h : ℝ} {a b : Shape}

theorem valid_of_selected (e : selected s R h a) : valid s R a := by
  rcases e with rfl|rfl
  · simp [valid]
  unfold pick
  split
  · next h => exact fun _ => h.1
  simp [valid]

theorem pick_value (s R h : ℝ) : value s R h (pick s R h) = big s R h := by
  unfold pick
  split <;> rfl

theorem bonus_ge (s R h : ℝ) : slack s R h .big ≤ bonus s R h := by
  unfold bonus pick
  split
  · next e => exact e.2.le
  exact le_rfl

theorem bonus_extra (e : R ≤ lower s) (h : ℝ) : slack s R h .extra ≤ bonus s R h := by
  unfold bonus pick
  split
  · exact le_rfl
  next u => exact le_of_not_gt (fun v => u ⟨e,v⟩)

theorem Good.bonus_nn (gs : Good s R) (hs : s ≤ h) : 0 ≤ bonus s R h :=
  le_trans (le_min (sub_nonneg.mpr (gs.big_le hs))
    (mul_nonneg (by norm_num) (gs.big_pos hs).le)) (bonus_ge s R h)

theorem Good.value_nn (gs : Good s R) (hs : s ≤ h) (a : Shape) : 0 ≤ value s R h a := by
  unfold value
  split
  · exact (gs.small_pos hs).le
  exact (gs.big_pos hs).le

private theorem start_estimate (gs : Good s R) (gt : Good t T) :
    Real.sqrt (1+s) * Real.sqrt (1+t) ≤ 3/2 * pay s t (start s t) := by
  have sp := gs.param
  have tp := gt.param
  have u := gs.hi
  have v := gt.hi
  have hv : 0 ≤ pay s t (start s t) :=
    le_trans (by linarith only [sp,tp]) (le_max_left _ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ 1+s),Real.sq_sqrt (by linarith : 0 ≤ 1+t)]
  have m := le_max_right ((s+t)/2) (1+s+t-start s t)
  change 1+s+t-start s t ≤ pay s t (start s t) at m
  by_cases e : start s t = s
  · have z : 1+t ≤ pay s t (start s t) := by linarith
    have f : 1+s ≤ 9/4*(1+t) := by linarith
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1+t) z 2,
      mul_le_mul_of_nonneg_right f (by linarith : 0 ≤ 1+t)]
  by_cases d : start s t = t
  · have z : 1+s ≤ pay s t (start s t) := by linarith
    have f : 1+t ≤ 9/4*(1+s) := by linarith
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1+s) z 2,
      mul_le_mul_of_nonneg_right f (by linarith : 0 ≤ 1+s)]
  have l : start s t ≤ 1/3 := by
    unfold start lower at *
    simp only [max_def] at e d ⊢
    split_ifs at e d ⊢ <;> first | contradiction | linarith
  have z : 1+(s+t)/2 ≤ 3/2 * pay s t (start s t) := by linarith
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1+(s+t)/2) z 2,sq_nonneg (s-t)]

theorem start_check (gs : Good s R) (gt : Good t T) (pa : 3/2 ≤ A) (pd : 0 ≤ D)
    (a b : Shape) : check s R t T A D (start s t) a b := by
  have ls : s ≤ start s t := (le_max_left _ _).trans (le_max_left _ _)
  have lt : t ≤ start s t := (le_max_left _ _).trans (le_max_right _ _)
  have nn : 0 ≤ pay s t (start s t) :=
    le_trans (by linarith only [gs.param,gt.param]) (le_max_left _ _)
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg pd (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  exact (mul_le_mul (Real.sqrt_le_sqrt (gs.value_le ls a)) (Real.sqrt_le_sqrt (gt.value_le lt b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
    ((start_estimate gs gt).trans (mul_le_mul_of_nonneg_right pa nn))

end
end ErdosFaudreeOrdmanRectangle.Five.High
