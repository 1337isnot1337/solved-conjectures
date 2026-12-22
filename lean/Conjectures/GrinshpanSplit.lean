import Conjectures.GrinshpanShortBases

/-!
# One-part bounds and the two base ranges

At m ≤ 10 the single-part multiplier is at least two. At m = 10 it
equals two exactly, so the quadratic base range must include that index
when the single-part estimate is derived from the quadratic inequality.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {m : ℕ}

def Single (f : Series) (m : ℕ) :=
  ‖coeff 2 f*((m:ℂ)+17)*coeff m (f^2) - 3*((m:ℂ)-1)*coeff m f‖ ≤
    2*((m:ℝ)+17)*coeff m (koebe^2) - 3*((m:ℝ)-1)*coeff m koebe

theorem koebe_first (m : ℕ) : coeff m koebe = m := by
  cases m with
  | zero => simp [koebe_zero]
  | succ m =>
    rw [show koebe = X * kernel from rfl,coeff_succ_X_mul,kernel_coeff,Nat.cast_succ]

theorem real_two (hm : 1 < m) :
    coeff m (remainder koebe inverse 2 1) = 2*coeff m (koebe^2)-coeff m koebe := by
  have h := congrArg (coeff m) (Grinshpan.adjacent (by decide : 1 ≤ 1))
  have he := reflected_power (by decide : 0 < 1) (by decide : 1 ≤ 2)
  norm_num [reflected,Nat.factorial] at he
  rw [map_add,coeff_C_mul,pow_one,he,real_leading (by decide),pow_one,pow_one,
    map_sub,coeff_X,ite_eq_right hm.ne',sub_zero] at h
  exact eq_sub_of_add_eq h

theorem real_three (hm : 1 < m) :
    coeff m (remainder koebe inverse 3 1) =
      5*coeff m (koebe^3) - 2*coeff m (koebe^2) + coeff m koebe := by
  have h := congrArg (coeff m) (Grinshpan.adjacent (by decide : 1 ≤ 2))
  have he := reflected_power (by decide : 0 < 1) (by decide : 1 ≤ 3)
  norm_num [reflected,Nat.factorial] at he
  rw [map_add,coeff_C_mul,pow_one,he,real_two hm] at h
  linear_combination h

theorem two_diag (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) : Bound f 2 2 := by
  rw [Bound,quadratic_coeff h₀ h₁ (by decide),power_diag h₀,h₁,one_pow,mul_one,
    sub_self,norm_zero,explicit (by decide) (by decide),ite_eq_right (by decide)]

theorem single_of_two (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1)
    (hf : Major f koebe) (hm : 2 ≤ m) (hm' : m ≤ 10) (hq : Bound f 2 m) : Single f m := by
  have hh : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh' : (m:ℝ) ≤ 10 := by exact_mod_cast hm'
  have hp : 0 ≤ 3*((m:ℝ)-1) := by linarith
  have hb : 0 ≤ 20-2*(m:ℝ) := by linarith
  have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
  have hu : ‖coeff 2 f * coeff m (f^2)‖ ≤ 2*coeff m (koebe^2) := by
    rw [norm_mul]
    exact mul_le_mul ha (hf.pow _ _) (norm_nonneg _) (by norm_num)
  rw [Bound,quadratic_coeff h₀ h₁ hm,real_two hm] at hq
  have hi (a u v : ℂ) : a*((m:ℂ)+17)*u - 3*((m:ℂ)-1)*v =
      ((3*((m:ℝ)-1):ℝ):ℂ)*(a*u-v) + ((20-2*(m:ℝ):ℝ):ℂ)*(a*u) := by
    push_cast
    ring
  rw [Single,hi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul ((↑(20-2*(m:ℝ)) : ℂ)),Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp,Real.norm_of_nonneg hb]
  linarith only [mul_le_mul_of_nonneg_left hq hp,mul_le_mul_of_nonneg_left hu hb]

/-- The only remaining estimates after the two small-index calculations. -/
structure Remaining (f : Series) : Prop where
  quadratic : ∀ m, 5 ≤ m → m ≤ 10 → Bound f 2 m
  cubic : ∀ m, 6 ≤ m → m < 24 → Bound f 3 m
  single : ∀ m, 11 ≤ m → Single f m

theorem reduce {F : ℝ → Series} (h : DirectFlow F) (hr : Remaining (F 0)) :
    Split (F 0) ∧ Bases (F 0) := by
  obtain ⟨⟨h₃,h₄⟩,h₄',h₅⟩ := small_bases h
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  have hq (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 10) : Bound (F 0) 2 m := by
    have hh : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
    rcases hh with rfl|rfl|rfl|hl
    · exact two_diag h₀ h₁
    · exact h₃
    · exact h₄'
    · exact hr.quadratic _ hl hm'
  refine ⟨fun m hm => ?_,fun m hm hm' => hq m (by omega) (by omega),fun m hm hm' => ?_⟩
  · rcases lt_or_ge m 11 with ht|ht
    · exact single_of_two h₀ h₁ (direct_major h) hm (by omega) (hq _ hm (by omega))
    · exact hr.single _ ht
  have hh : m = 4 ∨ m = 5 ∨ 6 ≤ m := by omega
  rcases hh with rfl|rfl|hl
  · exact h₄
  · exact h₅
  · exact hr.cubic _ hl hm'

end
end Grinshpan.Linear
