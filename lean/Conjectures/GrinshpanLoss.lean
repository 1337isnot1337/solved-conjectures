import Conjectures.GrinshpanCore

namespace Grinshpan.Flow
open Finset
noncomputable section

open scoped ComplexConjugate

variable {p m i j : ℕ} {d e h w q : ℝ} {u v x y z l : ℂ}

def deficit (u : ℂ) := 1 - ‖u‖ ^ 2
def rate (d : ℝ) (u z : ℂ) := -(2*d*(u * conj z).re)
def cost (q : ℝ) (v u z : ℂ) := deficit v + ‖u+z-v‖ ^ 2 / q

theorem convex_identity (v y : ℂ) (hq : 0 < q) (hx : x = (1-q) • v + q • y) :
    deficit x = (1-q) * (deficit v + ‖x-v‖ ^ 2 / q) + q * deficit y := by
  rw [hx]
  simp only [deficit,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp
  ring

theorem forward (d : ℝ) (u z : ℂ) :
    d * deficit (u+z) = d * deficit u + rate d u z - d * ‖z‖ ^ 2 := by
  simp only [deficit,rate,Complex.sq_norm,Complex.normSq_add]
  ring

theorem backward (hd : 0 < e) (d : ℝ) (u z : ℂ) :
    e * deficit (u - (d/e) • z) = e * deficit u - rate d u z - d^2/e * ‖z‖^2 := by
  simp only [deficit,rate,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp
  ring

theorem phase (hl : ‖l‖ = 1) (u : ℂ) : deficit (l*u) = deficit u := by
  rw [deficit,norm_mul,hl,one_mul,deficit]

end
end Grinshpan.Flow
