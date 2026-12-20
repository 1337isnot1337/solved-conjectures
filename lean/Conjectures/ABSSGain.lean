import Conjectures.ABSSPot
import Conjectures.ABSSMix

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem gain_lower {a : Cell V} (v : S.allowed a) :
    (1+A.θ*A.hz a)*pot A.K (S.w a) - 2*(A.θ*A.hz a)*S.w a/Real.log A.K ≤
      pot A.K (A.clip a) := by
  refine le_trans (pot_mul A.k1 (A.weight v).1 (A.cost v).1 ?_) (pot_cut A.k1)
  exact (A.cost v).2.trans (A.tiny.trans (by norm_num))

theorem line_gain {a : Cell V} (v : S.allowed a) (b : Bool) :
    (1-A.θ)*pot A.K (S.w a) - 2*A.θ/Real.log A.K*(S.w a*A.hz a) - 2*A.delta^2*A.K ≤
      pot A.K (A.clip a)*clear A.P A.θ (lineTest G b a) := by
  let E := lineTest G b a
  have p := (pot_bounds A.k1 (A.entry a v).1 (A.entry a v).2)
  have w := p.2.trans (A.weight v).2
  have fee := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (A.cost v).1) (A.weight v).1)
    (zero_le_one.trans A.kh)
  have cost := mul_le_mul_of_nonneg_left (A.clear_unit E) fee
  have low : 1 - A.θ - A.θ*A.hz a ≤ clear A.P A.θ E := by
    have e := mul_le_mul_of_nonneg_left (A.line_test v b) A.ht.le
    linarith only [e,(clear_bounds A.prop_pos E).1]
  have err := mul_le_mul (A.cost v).2 (add_le_add (show A.θ ≤ A.delta from A.th) (A.cost v).2)
    (add_nonneg A.ht.le (A.cost v).1) A.dpos.le
  have ratio : 1-A.θ - 2*A.delta^2 ≤ (1+A.θ*A.hz a)*clear A.P A.θ E := by
    linarith only [mul_le_mul_of_nonneg_left low
      (add_nonneg zero_le_one (A.cost v).1),err]
  have main := mul_le_mul_of_nonneg_right ratio p.1
  have rem := mul_le_mul_of_nonneg_left w (sq_nonneg A.delta)
  have full := mul_le_mul_of_nonneg_right (A.gain_lower v) (clear_nonneg A.prop_pos E)
  simp only [div_eq_mul_inv] at cost full ⊢
  linarith only [cost,main,rem,full]

end Round

end
end ABSS
