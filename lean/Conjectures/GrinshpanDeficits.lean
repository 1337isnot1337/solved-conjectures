import Conjectures.GrinshpanThirdDifference
import Conjectures.GrinshpanRotatedRoot
import Conjectures.GrinshpanFirstShift

/-!
# Deficits of rotated direct coefficients

The direct equation supplies a reciprocal-root error satisfying all
hypotheses of the third-difference estimate. Its coefficients are
indexed from zero, so test index i in c² corresponds to degree i+1 in f.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {F : ℝ → Series} {z r : ℂ} {m i : ℕ} {β L : ℝ}

def direction (f : Series) (r : ℂ) (m : ℕ) := r^(m-1) * coeff m f
def debt (f : Series) (r z : ℂ) (m : ℕ) := (m:ℝ) - (z * direction f r m).re
def delta (f : Series) := 2 - ‖coeff 2 f‖

theorem delta_nonneg (hf : Major f koebe) : 0 ≤ delta f := by
  rw [delta,sub_nonneg]
  simpa using direct_bound hf 2

theorem direction_norm (hf : Major f koebe) (hr : ‖r‖ = 1) (m : ℕ) :
    ‖direction f r m‖ ≤ m := by
  rw [direction,norm_mul,norm_pow,hr,one_pow,one_mul]
  exact direct_bound hf m

theorem debt_nonneg (hf : Major f koebe) (hr : ‖r‖ = 1) (hz : ‖z‖ = 1) (m : ℕ) :
    0 ≤ debt f r z m := by
  rw [debt,sub_nonneg]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,hz,one_mul]
  exact direction_norm hf hr m

theorem debt_eq (f : Series) (r z : ℂ) (hm : 0 < m) :
    debt f r z m = m * loss (z * part f r m) := by
  rw [debt,loss,part,← mul_div_assoc,Complex.div_natCast_re,direction]
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  field_simp

structure ErrorData (f : Series) (r : ℂ) (c e : Series) : Prop where
  robertson : Root.Prefix c
  direct : Major (c^2) kernel
  equation : (1-X+X*e)*c = 1
  weighted : Weighted e (delta f)
  real : ∀ j, |(coeff j e).re| ≤ ((j:ℝ)+1/2)*delta f
  rotated : ∀ j, coeff j (c^2) = direction f r (j+1)

theorem error_data (h : DirectFlow F) (hr : ‖r‖ = 1)
    (he : r*coeff 2 (F 0) = (‖coeff 2 (F 0)‖:ℂ)) :
    ∃ c e, ErrorData (F 0) r c e := by
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  let c := rescale r (root (F 0))
  let e : Series := mk (centered r (F 0))
  have hc := h.estimates le_rfl
  have hv : 1-X+X*e = rescale r (reciprocal (F 0)) := by
    ext j
    rw [coeff_rescale]
    cases j with
    | zero => simp [reciprocal_zero h₀ h₁]
    | succ j =>
      rw [map_add,map_sub,coeff_succ_X_mul,coeff_one,ite_eq_right (by omega),
        coeff_X,show e = mk (centered r (F 0)) from rfl,coeff_mk,centered,inverseCoeff]
      simp only [Nat.succ.injEq]
      split <;> ring
  refine ⟨c,e,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro n
    simp only [c,coeff_rescale,norm_mul,norm_pow,hr,one_pow,one_mul]
    exact hc.robertson n
  · intro n
    rw [show c^2 = rescale r (root (F 0)^2) by rw [map_pow],coeff_rescale,
      norm_mul,norm_pow,hr,one_pow,one_mul]
    exact hc.direct n
  · rw [hv,show c = rescale r (root (F 0)) from rfl,← map_mul,reciprocal_mul h₀ h₁,map_one]
  · intro n
    simpa only [e,coeff_mk,he,Complex.ofReal_re,delta] using h.centered_area hr n
  · intro j
    simpa only [e,coeff_mk,he,Complex.ofReal_re,delta] using h.real_part hr j
  · intro j
    rw [show c^2 = rescale r (root (F 0)^2) by rw [map_pow],
      coeff_rescale,root_sq h₁,quotient,coeff_mk,direction,Nat.add_sub_cancel]

def third (f : Series) (r z : ℂ) (m : ℕ) :=
  debt f r z m - 3*debt f r z (m-1) + 3*debt f r z (m-2) - debt f r z (m-3)

theorem third_control (h : DirectFlow F) (hr : ‖r‖ = 1)
    (he : r*coeff 2 (F 0) = (‖coeff 2 (F 0)‖:ℂ)) (hz : ‖z‖ = 1)
    (hm : 5 ≤ m) (hi : m-1 ≤ i) (hi' : 16*(i-1) ≤ 9*(2*m-3))
    (hb : 1/10 ≤ β) (hl : Real.sqrt (delta (F 0)) * m ≤ L) :
    |third (F 0) r z m| ≤ β*debt (F 0) r z i +
      (3*((m:ℝ)-4)+11+3/2*((i:ℝ)-1)+L*((m:ℝ)-3)/2)*delta (F 0) := by
  obtain ⟨c,e,hd⟩ := error_data h hr he
  have hh (j : ℕ) : Milin.gap c z j = debt (F 0) r z (j+1) := by
    rw [Milin.gap,debt,hd.rotated,Nat.cast_succ]
  obtain ⟨q,rfl⟩ : ∃ q, m = q+4 := ⟨m-4,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  rw [Nat.cast_add,Nat.cast_ofNat] at hl
  have ht := third_difference hd.weighted hd.robertson hd.direct hd.equation hz
    (hd.real (q+2)) (by omega) (show q+2 ≤ k by omega) (by omega) hb hl
  simp only [hh] at ht
  rw [third,show q+4-1=q+3 by omega,show q+4-2=q+2 by omega,show q+4-3=q+1 by omega]
  push_cast
  convert ht using 1
  ring

end
end Grinshpan.Linear
