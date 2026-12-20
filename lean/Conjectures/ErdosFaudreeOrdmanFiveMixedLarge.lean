import Conjectures.ErdosFaudreeOrdmanFiveMixedData

/-! For the other low penalties, bound the square root by a line of
prescribed slope and its exact intercept. Applying this twice gives
the minimum in (8). -/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
noncomputable section

theorem maximum_nn {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) : 0 ≤ maximum u w := by
  unfold maximum
  split <;> positivity

private theorem intercept {p u n v : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hn : 0 ≤ n) (hv : 0 < v) (hl : p-u ≤ n) :
    Real.sqrt (42/1000*p) ≤ v*n + Real.sqrt (maximum u (v^2)) := by
  rw [maximum]
  split
  next h =>
    have d : 42/1000 ≤ 2*v*Real.sqrt (42/1000*u) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith only [h]
    rcases le_total p u with he|he
    · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by norm_num))).trans
        (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hl hv.le) _)
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (mul_nonneg hv.le (sub_nonneg.mpr he)) (Real.sqrt_nonneg _),?_⟩
    rw [add_sq,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right d (sub_nonneg.mpr he),sq_nonneg (v*(p-u))]
  have ev : Real.sqrt ((42/1000+4*u*v^2)^2/(16*v^2)) =
      (42/1000+4*u*v^2)/(4*v) := by
    rw [← Real.sqrt_sq (show 0 ≤ (42/1000+4*u*v^2)/(4*v) by positivity),div_pow]
    ring_nf
  rw [ev]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hl hv.le) _)
  rw [show v*(p-u)+(42/1000+4*u*v^2)/(4*v) = (42/1000+4*p*v^2)/(4*v)
    by field_simp; ring]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (42/1000-4*p*v^2)]

def cap (q h : ℝ) := min (maximum (1-q) (scale q h))
    (maximum ((1-2*q+h)/2) (4*scale q h))

theorem cap_nn {q h : ℝ} (hq : 0 < q) (hi : q ≤ 1) (hh : 0 < h) (hl : 2*q-1 ≤ h) :
    0 ≤ cap q h := by
  have hv : 0 < scale q h := by unfold scale; positivity
  exact le_min (maximum_nn (by linarith) hv) (maximum_nn (by linarith) (by positivity))

private theorem line {p q n h : ℝ} (hq : 0 < q) (hi : q ≤ 1)
    (hh : 0 < h) (hl : 2*q-1 ≤ h) (hp : 0 ≤ p) (hn : 0 ≤ n)
    (h1 : q+p-1 ≤ n) (h2 : 2*q+2*p-1-h ≤ n) :
    Real.sqrt (42/1000*p) ≤ Real.sqrt (scale q h)*n + Real.sqrt (cap q h) := by
  have hv : 0 < scale q h := by unfold scale; positivity
  have hvs := Real.sqrt_pos.mpr hv
  unfold cap
  rcases min_choice (maximum (1-q) (scale q h))
      (maximum ((1-2*q+h)/2) (4*scale q h)) with he|he <;> rw [he]
  · have ev := intercept (u:=1-q) hp (by linarith) hn hvs (by linarith)
    rwa [Real.sq_sqrt hv.le] at ev
  have ev := intercept (u:=(1-2*q+h)/2) hp (by linarith)
    (show 0 ≤ n/2 by linarith) (show 0 < 2*Real.sqrt (scale q h) by positivity) (by linarith)
  rwa [show 2*Real.sqrt (scale q h)*(n/2) = Real.sqrt (scale q h)*n by ring,
    mul_pow,Real.sq_sqrt hv.le,show (2:ℝ)^2 = 4 by norm_num] at ev

theorem large_bound {h k p q n U V D : ℝ} (hh : 1/6 ≤ h) (hk : 0 ≤ k) (hk' : k ≤ 2)
    (hp : 0 ≤ p) (hp' : p ≤ 501/1000) (hq : 0 < q) (hi : q ≤ 1) (hl : 2*q-1 ≤ h)
    (hn : 0 ≤ n) (hu : 0 ≤ U) (hu' : U ≤ 2*q) (hv : 0 ≤ V) (hd : 0 ≤ D)
    (h1 : q+p-1 ≤ n) (h2 : 2*q+2*p-1-h ≤ n)
    (budget : U*cap q h ≤ D^2*V*(h-42/1000*(501/1000))) :
    Real.sqrt U * Real.sqrt (42/1000*p*k/h) ≤
      153/100*n + D*(Real.sqrt V * Real.sqrt (k - 42/1000*p*k/h)) := by
  have hh' : 0 < h := by linarith only [hh]
  let t := Real.sqrt (U*k/h)
  have th : t * Real.sqrt (scale q h) ≤ 153/100 := by
    unfold t scale
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu' hk,mul_le_mul_of_nonneg_left hk' hq.le]
  have te : Real.sqrt U * Real.sqrt (42/1000*p*k/h) = t*Real.sqrt (42/1000*p) := by
    dsimp only [t]
    rw [← Real.sqrt_mul hu,← Real.sqrt_mul (show 0 ≤ U*k/h by positivity)]
    congr 1
    ring
  have kl : 0 ≤ k - 42/1000*p*k/h := by
    rw [sub_nonneg,div_le_iff₀ hh']
    linarith only [mul_le_mul_of_nonneg_right (show 42/1000*p ≤ h by linarith only [hp',hh]) hk]
  have cost : t * Real.sqrt (cap q h) ≤ D*(Real.sqrt V *
      Real.sqrt (k - 42/1000*p*k/h)) := by
    apply le_of_sq_le_sq _ (by positivity)
    dsimp only [t]
    rw [mul_pow,mul_pow,mul_pow (Real.sqrt V),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (cap_nn hq hi hh' hl),Real.sq_sqrt hv,Real.sq_sqrt kl]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right budget hk,
      mul_le_mul_of_nonneg_left hp' (show 0 ≤ D^2*V*k by positivity)]
  rw [te]
  calc
    _ ≤ t*(Real.sqrt (scale q h)*n + Real.sqrt (cap q h)) :=
      mul_le_mul_of_nonneg_left (line hq hi hh' hl hp hn h1 h2) (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_add,← mul_assoc]; exact add_le_add (mul_le_mul_of_nonneg_right th hn) cost

end
end ErdosFaudreeOrdmanRectangle.Five.Mixed
