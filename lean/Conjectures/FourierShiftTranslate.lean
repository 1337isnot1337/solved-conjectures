import Conjectures.FourierShiftBasic

namespace FourierDim.Info.Shift
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem shifted_sum (f : G → ℝ) (d : G) : ∑ x, f (x+d) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight d) f

theorem overlap {p : G → ℝ} (hp : Law p) (d : G) :
    ∑ x, min (p x) (p (x+d)) = 1 - tv p (fun x => p (x+d)) := by
  have h (a b : ℝ) : 2 * min a b = a+b-|a-b| := by
    rcases le_total a b with l|l
    · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    ring
  have eq := sum_congr (s₁:=univ) rfl (fun x _ => h (p x) (p (x+d)))
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,shifted_sum p,hp.mass] at eq
  unfold tv
  linarith only [eq]

end FourierDim.Info.Shift
