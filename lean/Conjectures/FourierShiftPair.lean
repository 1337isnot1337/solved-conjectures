import Conjectures.FourierShiftTranslate
import Conjectures.FourierShiftTerms
import Conjectures.FourierShiftSplit

/-! Pairing a point with its translate converts the increase in potential
into a lower bound in terms of the overlap of the two laws. -/

namespace FourierDim.Info.Shift
open Finset Real
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    {D E : Submodule (ZMod 2) G} {d : G} {p : G → ℝ}

theorem step (hp : Law p) (le : D ≤ E) (fresh : d ∉ D) (hd : d ∈ E) :
    log 2 * (1-tv p (fun x => p (x+d))) ≤ potential p E - potential p D := by
  let change (x : G) := p x * log (mass p E x) - p x * log (mass p D x)
  have h (x : G) : 2 * log 2 * min (p x) (p (x+d)) ≤ change x + change (x+d) := by
    unfold change
    rw [mass_translate p hd x]
    exact gain (hp.nn x) (hp.nn _) (point_le hp D x) (point_le hp D _) (merge hp le fresh hd x)
  have b := sum_le_sum (s:=univ) fun x _ => h x
  rw [← mul_sum,overlap hp,sum_add_distrib,shifted_sum change d] at b
  have e : ∑ x, change x = potential p E - potential p D := by
    unfold change potential
    rw [sum_sub_distrib]
  rw [e] at b
  linarith only [b]

theorem step_half (hp : Law p) (le : D ≤ E) (fresh : d ∉ D) (hd : d ∈ E)
    (near : tv p (fun x => p (x+d)) ≤ 1/2) :
    log 2 / 2 ≤ potential p E - potential p D := by
  refine le_trans ?_ (step hp le fresh hd)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (log_nonneg (by norm_num))
  linarith only [near]

end
end FourierDim.Info.Shift
