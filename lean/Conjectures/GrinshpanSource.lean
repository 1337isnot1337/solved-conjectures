import Conjectures.GrinshpanAdjacent

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

def distance (l A : ℂ) := ‖l-A‖^2 + 3 * (1-‖A‖^2)

def Source (p : ℕ) (l B A : ℂ) :=
  ‖B‖ ≤ 1 ∧ ‖B‖^2 * distance l A ≤ (Scalar.source p : ℝ) * deficit B

theorem distance_eq (hl : ‖l‖ = 1) (A : ℂ) :
    9 - ‖2*A+l‖^2 = 2 * distance l A := by
  have he := congrArg (· ^ 2) hl
  simp only [distance,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
    at he ⊢
  linarith

/-- In degree three the last coefficient B₁ of the reciprocal has modulus
at most one by the area theorem. -/
theorem cubic (hA : ‖A‖ ≤ 1) (hl : ‖l‖ = 1) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (he : B = l*((2*A+l)^2 + w)/10) : Source 3 l B A := by
  have hb : ‖B‖ ≤ (‖2*A+l‖^2 + 1)/10 := by
    rw [he,norm_div,norm_mul,hl,one_mul]
    rw [show ‖(10:ℂ)‖ = 10 by norm_num]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (by rw [norm_pow]; exact add_le_add_right hw _)) (by norm_num)
  have hd : 0 ≤ distance l A := by
    unfold distance
    nlinarith [norm_nonneg A,sq_nonneg ‖l-A‖]
  have ht := distance_eq hl A
  have hi : ‖B‖ ≤ 1 := by linarith
  refine ⟨hi,?_⟩
  have hv : (Scalar.source 3 : ℝ) = 5/2 := by norm_num [Scalar.source]
  rw [hv,deficit]
  have h1 : ‖B‖^2 * distance l A ≤ ‖B‖^2*(5*(1-‖B‖)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+‖B‖-2*‖B‖^2 by
    nlinarith [norm_nonneg B])]

end
end Grinshpan.Flow
