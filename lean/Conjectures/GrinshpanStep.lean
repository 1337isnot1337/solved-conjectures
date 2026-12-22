import Conjectures.GrinshpanArea
import Conjectures.GrinshpanVariance

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}

variable {A : ℂ} {e : PowerSeries ℂ} {u : ℕ → ℂ}

structure Hyp (c e : PowerSeries ℂ) (A : ℂ) : Prop where
  first : coeff 0 c = 1
  robertson : Prefix c
  direct : Major (c^2) kernel
  recip : (1 - C A * X + X^2 * e) * c = 1
  area : Area A e

def Normal (c : PowerSeries ℂ) (r : ℕ) (u : ℕ → ℂ) :=
  ∀ j, coeff j (c^(r+1)) = B (r+1) j • u j

theorem norm_le (h : Hyp c e A) (hr : 1 ≤ r) (hu : Normal c r u) (j : ℕ) :
    ‖u j‖ ≤ 1 := by
  have ht := powers h.robertson h.direct (by omega : 2 ≤ r+1) j
  have hp := positive (by omega : 0 < r+1) j
  rw [hu j,norm_smul,Real.norm_of_nonneg hp.le] at ht
  apply le_of_mul_le_mul_left _ hp
  rwa [mul_one]

theorem step (h : Hyp c e A) (hu : Normal c r u) (j : ℕ) :
    B (r+1) j • (u (j+1) - A*u j) =
      (coeff (j+1) (c^r) - B r (j+1) • u (j+1)) -
      coeff (j+1) (X^2*e*c^(r+1)) := by
  have ht : (1 - C A * X + X^2*e)*c^(r+1) = c^r := by
    rw [pow_succ' c r,← mul_assoc,h.recip,one_mul]
  rw [add_mul,sub_mul,one_mul,mul_assoc (C A)] at ht
  have he := congrArg (coeff (j+1)) ht
  rw [map_add,map_sub,hu _,coeff_C_mul,coeff_succ_X_mul,hu _,bin_step,add_smul,mul_smul_comm] at he
  rw [← he,smul_sub]
  abel

end
end Grinshpan.Root
