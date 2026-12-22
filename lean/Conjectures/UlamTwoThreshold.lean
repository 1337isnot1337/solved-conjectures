import Conjectures.UlamTwoScale
import Conjectures.UlamGain

/-! Normalize the edge count at n times the square of the transition value. The sixth root u of this ratio satisfies t = u³ times the transition value. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m : ℕ} {H : Fin 2 → System (Fin n)} {F : System (Fin n)}
  {t x u c : ℝ}
open Examples


def pivot (n : ℕ) := (n:ℝ)*(twoRoot n)^2

theorem amounts (pn : 1 < (n:ℝ)) : 0 < pivot n ∧ 0 < rate 2 n := by
  have nn : 0 < (n:ℝ) := by linarith
  have pl := log_pos pn
  have pr : 0 < twoRoot n := by unfold twoRoot; positivity
  refine ⟨by unfold pivot; positivity,?_⟩
  exact pos_of_mul_pos_left (show 0 < rate 2 n*log n by rw [two_rate pn]; positivity) pl.le

theorem scaled (pn : 1 < (n:ℝ)) (hm : 0 < m)
    (eq : t = sqrt ((m:ℝ)/n)) :
    ∃ u : ℝ, 0 < u ∧
      need m (pivot n) (rate 2 n) = t*log n*u^3*max u u⁻¹ ∧
      t^4/n = t*log n*u^9 ∧ n*log n/t^3 = (u⁻¹)^9 := by
  have nn : 0 < (n:ℝ) := by linarith
  have pl := log_pos pn
  have pt : 0 < t := by rw [eq]; positivity
  have pr : 0 < twoRoot n := by unfold twoRoot; positivity
  obtain ⟨pv,pp⟩ := amounts pn
  let u := ((m:ℝ)/pivot n)^(1/6:ℝ)
  have pu : 0 < u := by unfold u; positivity
  have tsq : t^2 = (m:ℝ)/n := by rw [eq,sq_sqrt (by positivity)]
  have sixth : (u^3)^2 = (t/twoRoot n)^2 := by
    rw [div_pow,tsq,div_div,← pow_mul]
    unfold u
    exact root_sixth (by positivity : 0 ≤ (m:ℝ)/pivot n)
  have e : u^3 = t/twoRoot n := (sq_eq_sq₀ (by positivity) (by positivity)).mp sixth
  have tr : u^3*twoRoot n = t := (eq_div_iff pr.ne').mp e
  have cube : t^3 = u^9*(n*log n) := by
    rw [← tr,mul_pow,← pow_mul,two_cube pn.le]
  refine ⟨u,pu,?_,?_,?_⟩
  · change (m:ℝ)/rate 2 n*max u u⁻¹ = _
    have line : (m:ℝ)/rate 2 n = t*log n*u^3 := by
      rw [div_eq_iff pp.ne',show t*log n*u^3*rate 2 n =
        t*u^3*(rate 2 n*log n) by ring,two_rate pn]
      calc
        _ = n*t^2 := by rw [tsq,mul_div_cancel₀ _ nn.ne']
        _ = _ := by linarith only [congrArg (fun y : ℝ => n*t*y) tr]
    rw [line]
  · rw [show t^4 = t*t^3 by ring,cube]
    field_simp
  rw [cube,inv_pow]
  field_simp

end
end Ulam.Duo
