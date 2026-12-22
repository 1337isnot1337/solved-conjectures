import Conjectures.PCFIdealExpose
import Conjectures.PCFProbExp

/-! The exponential moment increases by a bounded factor at each
exposure. The linear term sums to zero on every preceding fiber. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {Ω V D : Type} [Fintype Ω] {F : Ω → V → Option D}
  {S T : Finset V} {ω ν : Ω}

theorem exposure_point {z y t : ℝ} (h : |z-y| ≤ 4) (ht : 0 ≤ t) (small : t*4 ≤ 1) :
    exp (t*z) ≤ exp (t*y) * exp (16*t^2) + (t*exp (t*y))*z - (t*exp (t*y))*y := by
  have b : |t*(z-y)| ≤ t*4 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h ht
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at v
  have lim := (abs_le.mp (abs_exp_sub_one_sub_id_le (b.trans small))).2
  have a : exp (t*(z-y)) ≤ exp (16*t^2) + t*(z-y) := by
    linarith only [v,lim,add_one_le_exp (16*t^2)]
  have fin := mul_le_mul_of_nonneg_left a (exp_pos (t*y)).le
  rw [← exp_add, show t*y+t*(z-y) = t*z by ring] at fin
  exact fin.trans_eq (by ring)

theorem exposure_step {f : Ω → ℝ} (sub : S ⊆ T)
    (h : ∀ ω, |exposed F T f ω - exposed F S f ω| ≤ 4) {t : ℝ} (ht : 0 ≤ t)
    (small : t*4 ≤ 1) :
    avg (fun ω => exp (t*exposed F T f ω)) ≤
    avg (fun ω => exp (t*exposed F S f ω)) * exp (16*t^2) := by
  let w (ω : Ω) := t*exp (t*exposed F S f ω)
  have hw (ρ ν : Ω) (eq : Agrees F S ρ ν) : w ρ = w ν := by
    unfold w; rw [eq.exposed_eq]
  have hw' (ρ ν : Ω) (eq : Agrees F T ρ ν) : w ρ = w ν :=
    hw _ _ (fun i hi => eq i (sub hi))
  rw [avg_eq,avg_eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (s:=univ) fun ω _ => exposure_point (h ω) ht small).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,exposed_sum f w hw',exposed_sum f w hw,
    add_sub_cancel_right]

end
end PCF
