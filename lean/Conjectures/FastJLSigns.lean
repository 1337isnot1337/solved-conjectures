import Conjectures.FastJLBlocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Finite independent uniform signs and a quantitative two-sided sign tail. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

abbrev Signs (I : Type) := I → Bool
def sgn (a : Bool) : ℝ := if a then 1 else -1
@[simp] theorem sgn_sq (a : Bool) : sgn a ^ 2 = 1 := by cases a <;> norm_num [sgn]
@[simp] theorem abs_sgn (a : Bool) : |sgn a| = 1 := by cases a <;> norm_num [sgn]
variable {I : Type} [Fintype I]

def flip (a : Signs I) : Rotation I where
  act := scale (fun i => sgn (a i))
  rev := scale (fun i => sgn (a i))
  cost := Fintype.card I
  forward := Ops.scale _
  backward := Ops.scale _
  adj x y := by simp only [ip,scale,mul_assoc,mul_left_comm]
  keep x := by simp [en,scale,mul_pow]
  back x := by simp [en,scale,mul_pow]

@[simp] theorem flip_at (a : Signs I) (x : V I) (i : I) :
    (flip a).act x i = sgn (a i) * x i := rfl
@[simp] theorem flip_abs (a : Signs I) (x : V I) (i : I) :
    |(flip a).act x i| = |x i| := by simp

def tossed (x : V I) (a : Signs I) := ∑ i, sgn (a i) * x i

theorem moment_id (x : V I) (t : ℝ) :
    avg (fun a => exp (t * tossed x a)) = ∏ i, cosh (t * x i) := by
  have h (i : I) :
      cosh (t * x i) = (2:ℝ)⁻¹ * ∑ b, exp (t * (sgn b * x i)) := by
    rw [cosh_eq,Fintype.sum_bool]
    simp [sgn,div_eq_inv_mul]
  simp_rw [h,prod_mul_distrib,Fintype.prod_sum,avg,tossed,mul_sum,exp_sum]
  simp [prod_const,Signs]

theorem moment_le (x : V I) (t : ℝ) :
    avg (fun a => exp (t * tossed x a)) ≤ exp (t^2 * en x / 2) := by
  rw [moment_id, en, mul_sum,div_eq_mul_inv,sum_mul,exp_sum]
  refine prod_le_prod₀ (fun i _ => (cosh_pos _).le) fun i _ => ?_
  simpa only [mul_pow,div_eq_mul_inv] using cosh_le_exp_half_sq (t * x i)

theorem sign_tail (x : V I) {v u : ℝ} (hv : 0 < v) (hx : en x ≤ v) (hu : 0 ≤ u) :
    avg (fun a => hit (u < |tossed x a|)) ≤ 2 * exp (-(u^2/(2*v))) := by
  let t := u / v
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ (a : Signs I) :
      hit (u < |tossed x a|) * exp (t*u) ≤ exp (t*tossed x a) + exp (-t*tossed x a) := by
    by_cases h : u < |tossed x a|
    · rw [hit_true h,one_mul]
      exact pot_ge ht h.le
    rw [hit_false h,zero_mul]
    positivity
  apply le_of_mul_le_mul_right _ (exp_pos (t*u))
  rw [← avg_mul]
  refine (avg_mono h₁).trans ?_
  rw [avg_add]
  refine (add_le_add (moment_le x t) (moment_le x (-t))).trans ?_
  rw [neg_sq,← two_mul,mul_assoc (2:ℝ),← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  calc
    _ ≤ t^2 * v / 2 := by gcongr
    _ = _ := by unfold t; field_simp; ring

end
end FastJL
