import Conjectures.ErdosFaudreeOrdmanSlopeScore

/-! Scalar rules for mixing three list lengths. The last coefficient
can be smaller than the available budget, in particular zero. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
open Matching
noncomputable section

def μ : ℝ := 71/200
def ν : ℝ := 129/400

theorem μ_pos : 0 < μ := by unfold μ; norm_num
theorem ν_pos : 0 < ν := by unfold ν; norm_num
theorem balance : μ+2*ν = 1 := by unfold μ ν; norm_num

def scale (t v w g a : ℝ) := μ/t*gain (t*a) + ν/v*gain (v*a) + g/w^2*gain (w*a)

inductive Rule : (ℝ → ℝ) → ℝ → ℝ → Prop
  | atom {t v w g : ℝ} (ht : 0 < t) (hv : 2*ν ≤ v) (hw : 0 < w)
      (hg : 0 ≤ g) (hb : μ*t+ν*v+g ≤ 1) :
      Rule (scale t v w g) (2*g/w^2) (μ/t)
  | mix {F G : ℝ → ℝ} {D E D' E' u v : ℝ} (a : Rule F D E) (b : Rule G D' E')
      (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
      Rule (fun x => u*F x+v*G x) (u*D+v*D') (u*E+v*E')

variable {F : ℝ → ℝ} {D E A b d e W L : ℝ}

theorem Rule.nn (r : Rule F D E) (x : ℝ) : 0 ≤ F x ∧ 0 ≤ E := by
  induction r with
  | @atom t v w g ht hv hw hg _ =>
    have hv' : 0 < v := lt_of_lt_of_le (by linarith [ν_pos]) hv
    have hm := μ_pos
    have hn := ν_pos
    exact ⟨add_nonneg (add_nonneg (mul_nonneg (by positivity) (gain_nn _))
      (mul_nonneg (by positivity) (gain_nn _))) (mul_nonneg (by positivity) (gain_nn _)),
      by positivity⟩
  | mix _ _ hu hv _ a b =>
    exact ⟨add_nonneg (mul_nonneg hu a.1) (mul_nonneg hv b.1),
      add_nonneg (mul_nonneg hu a.2) (mul_nonneg hv b.2)⟩

def Plan (A : ℝ) :=
  ∃ (F : ℝ → ℝ) (D E : ℝ), Rule F D E ∧
    limit*E ≤ κ*F A+κ-D ∧
    limit*A ≤ F A+κ-D ∧
    ∀ b, 0 ≤ b → b ≤ A → limit*b ≤ κ*F A+F b+κ-D

theorem Plan.apply (p : Plan A) (hb : 0 ≤ b) (hba : b ≤ A)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hw : d+e ≤ W) (hw' : W ≤ limit)
    (h : ∀ (F : ℝ → ℝ) (D E : ℝ), Rule F D E →
      (κ+d)*F A + (κ+e)*F b - D - E*(limit-W) ≤ L) :
    A*d + b*e ≤ L+κ := by
  obtain ⟨F,D,E,r,zero,first,second⟩ := p
  have hh := h F D E r
  have aux := mul_nonneg κ_pos.le (r.nn b).1
  have z : limit*E ≤ κ*F A+κ*F b+κ-D := by linarith only [zero,aux]
  have f : limit*A ≤ F A+κ*F b+κ-D := by linarith only [first,aux]
  have g := second b hb hba
  have k : κ + limit = 1 := by unfold limit; ring
  have l : (κ+d)*F A + (κ+e)*F b - D - E*(limit-(d+e)) ≤ L := by
    linarith only [hh,mul_le_mul_of_nonneg_left hw (r.nn b).2]
  apply le_of_mul_le_mul_left _ limit_pos
  linarith only [mul_le_mul_of_nonneg_left l limit_pos.le,
    mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (hw.trans hw')),
    mul_le_mul_of_nonneg_left f hd,mul_le_mul_of_nonneg_left g he,
    congrArg (· * (d*F A+e*F b)) k]

theorem gain_lower (y : ℝ) : y-1/4 ≤ gain y := by
  unfold gain
  linarith only [sq_nonneg (y-(⌊y⌋₊:ℝ)-1/2)]

theorem gain_small {y : ℝ} (hy : y ≤ 1) : gain y = y^2 := by
  rcases hy.eq_or_lt with h|h
  · rw [h]; norm_num [gain]
  rw [gain,Nat.floor_eq_zero.mpr h]
  push_cast
  ring

end
end ErdosFaudreeOrdmanRectangle.Slope
