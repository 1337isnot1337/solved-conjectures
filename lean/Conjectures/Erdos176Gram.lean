import Conjectures.Erdos176Tracks

/-!
# Squared norms on a rounded line

There are nine Gram coefficients for each observation. The carry
correction uses three further parameters per high scale and coordinate,
shared by every lower scale paired with that high scale.
-/
namespace E176.Grid
open Finset Module
open scoped Classical
noncomputable section

abbrev Params (D : ℕ) := (Obs D × Input × Input) ⊕ (Scale D × Fin D × Input)
variable {B D m : ℕ} (w : Coeff m) (a : Input → ℤ) (θ : Fin D → ℝ)

def gram (B : ℕ) (j : Fin D) (e : Scale D) (k l : Input) :=
  (B:ℝ)^(level e - j.val) * ∑ r, yval B θ (a k) j.val r * yval B θ (a l) j.val r

def coeffs (B : ℕ) : Params D → ℝ
  | .inl ((j,e),k,l) => Int.fract (gram a θ B j e k l)
  | .inr (e,r,k) => yval B θ (a k) (level e) r

def tests (T : Track m D) (p : Test m D) : Dual ℝ (Params D → ℝ) :=
  (∑ k, ∑ l, ((w p.1 k:ℝ) * w p.1 l) • LinearMap.proj (.inl (p.2,k,l))) -
    (2:ℝ) • ∑ r, ((T (p.1,p.2.1,r)).1:ℝ) •
        (∑ k, (w p.1 k:ℝ) • LinearMap.proj (.inr (p.2.2,r,k)))

theorem eval (i : Fin m) (j : Fin D) (e : Scale D) (T : Track m D) :
    tests w T (i,j,e) (coeffs a θ B) =
      (∑ k, ∑ l, ((w i k:ℝ) * w i l) * Int.fract (gram a θ B j e k l)) -
      2*∑ r, ((T (i,j,r)).1:ℝ) * lineVal w a θ B i (level e) r := by
  simp only [tests,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,LinearMap.proj_apply,coeffs,lineVal]

theorem gram_expansion (i : Fin m) (j : Fin D) (e : Scale D) :
    Rel ((B:ℝ)^(level e-j.val)*∑ r, lineVal w a θ B i j.val r ^ 2)
      (∑ k, ∑ l, ((w i k:ℝ) * w i l) * Int.fract (gram a θ B j e k l)) := by
  let c := (B:ℝ)^(level e-j.val)
  have eq : c * (∑ r, lineVal w a θ B i j.val r ^ 2) =
      ∑ k, ∑ l, ((w i k:ℝ) * w i l) * gram a θ B j e k l := by
    simp only [lineVal,gram,sq,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
    unfold c
    ring
  rw [show (B:ℝ)^(level e-j.val) = c from rfl,eq]
  refine Rel.sum univ fun k => Rel.sum univ fun l => ?_
  simpa only [Nat.cast_mul] using ((relFrac (gram a θ B j e k l)).symm.nmul (w i k * w i l))

theorem test_correct (i : Fin m) (j : Fin D) (e : Scale D) (h : j.val ≤ level e) :
    Rel (normAt B θ (value w a i) j.val (level e))
      (tests w (trace w a θ B) (i,j,e) (coeffs a θ B)) := by
  rw [eval]
  refine Rel.trans ?_ ((gram_expansion w a θ i j e).sub (Rel.refl _))
  unfold normAt
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine Rel.sum univ fun r => ?_
  rw [along,← mul_assoc (2:ℝ)]
  have he := quad (B^(level e-j.val)) (lineVal w a θ B i j.val r)
    (lineVal w a θ B i (level e) r) (by push_cast; exact higher w a θ B i _ _ h r)
  push_cast at he
  exact he

end
end E176.Grid
