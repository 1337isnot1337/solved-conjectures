import Conjectures.Erdos176Measurements

/-!
Reducing a quadratic observation modulo one. After fixing the carries,
the remaining tests are linear in three coefficients per pair and the
two vectors attached to its higher scale.
-/
namespace E176
open Finset Module
noncomputable section

variable {B D : ℕ}
abbrev Param (D : ℕ) := Obs D × Fin 3 ⊕ Scale D × Fin D × Bool
abbrev Test (B D : ℕ) := Fin B × Obs D

def obsMap (T : Track B D) (p : Test B D) : Dual ℝ (Param D → ℝ) :=
  LinearMap.proj (.inl (p.2,0)) +
    (p.1.val:ℝ) • LinearMap.proj (.inl (p.2,1)) +
    (p.1.val:ℝ)^2 • LinearMap.proj (.inl (p.2,2)) -
    (2:ℝ) • ∑ r, ((T (p.1,p.2.1,r)).1:ℝ) •
      (LinearMap.proj (.inr (p.2.2,r,false)) +
        (p.1.val:ℝ) • LinearMap.proj (.inr (p.2.2,r,true)))

def params (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) : Param D → ℝ
  | .inr (e,r,s) => yval B θ (if s then d else a) (level e) r
  | .inl ((j,e),t) =>
    Int.fract ((B:ℝ)^(level e-j.val) * ∑ r,
      let x := yval B θ a j.val r
      let v := yval B θ d j.val r
      if t = 0 then x^2 else if t = 1 then 2*x*v else v^2)

theorem obsEval (T : Track B D) (i : Fin B) (j : Fin D) (e : Scale D) (v : Param D → ℝ) :
    obsMap T (i,j,e) v =
      v (.inl ((j,e),0)) + (i.val:ℝ)*v (.inl ((j,e),1)) +
      (i.val:ℝ)^2*v (.inl ((j,e),2)) -
      2*∑ r, ((T (i,j,r)).1:ℝ) * (v (.inr (e,r,false)) + i.val*v (.inr (e,r,true))) := by
  simp only [obsMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, LinearMap.proj_apply]

theorem liftL (θ : Fin D → ℝ) (a : ℤ) (d i j E : ℕ) (h : j ≤ E) (r : Fin D) :
    Rel ((B:ℝ)^(E-j) * L B θ a d i j r) (L B θ a d i E r) := by
  unfold L
  rw [mul_add, mul_left_comm _ (i:ℝ)]
  exact (scale B θ a j E h r).add ((scale B θ d j E h r).nmul i)

theorem exactFrac (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d i j : ℕ) (r : Fin D) :
    yval B θ (pt a d i) j r = Int.fract (L B θ a d i j r) := by
  have hh := (line B θ a d i j r).frac
  simpa only [L, yval, Int.fract_fract] using hh

private theorem quad (k : ℕ) (x z : ℝ) (h : Rel ((k:ℝ)*x) z) :
    Rel ((k:ℝ)*Int.fract x ^ 2) ((k:ℝ)*x^2 - 2*(⌊x⌋:ℝ)*z) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨k * ⌊x⌋^2 - 2 * ⌊x⌋ * w, ?_⟩
  unfold Int.fract
  push_cast
  linear_combination -2 * (⌊x⌋:ℝ) * hw

private theorem poly (θ : Fin D → ℝ) (a : ℤ) (d : ℕ)
    (i : Fin B) (j : Fin D) (e : Scale D) :
    let v := params B θ a d
    Rel ((B:ℝ)^(level e-j.val) * ∑ r, L B θ a d i.val j.val r ^ 2)
      (v (.inl ((j,e),0)) + i.val*v (.inl ((j,e),1)) + (i.val:ℝ)^2*v (.inl ((j,e),2))) := by
  let x := yval B θ a j.val
  let z := yval B θ d j.val
  let c := (B:ℝ)^(level e-j.val)
  have h0 := relFrac (c * ∑ r, x r ^ 2)
  have h1 := (relFrac (c * ∑ r, 2*x r*z r)).nmul i.val
  have h2 := (relFrac (c * ∑ r, z r^2)).nmul (i.val^2)
  rw [Nat.cast_pow] at h2
  refine Rel.trans ?_ ((h0.add h1).add h2).symm
  change Rel (c * ∑ r, (x r + i.val*z r)^2) _
  have he : c * (∑ r, (x r + i.val*z r)^2) =
      c * (∑ r, x r^2) + i.val * (c * ∑ r, 2*x r*z r) +
      (i.val:ℝ)^2 * (c * ∑ r, z r^2) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [he]
  exact Rel.refl _

theorem obsCorrect (θ : Fin D → ℝ) (a : ℤ) (d : ℕ)
    (i : Fin B) (j : Fin D) (e : Scale D) (h : j.val ≤ level e) :
    Rel (normAt B θ (pt a d i.val) j.val (level e))
      (obsMap (record B θ a d) (i,j,e) (params B θ a d)) := by
  rw [obsEval]
  refine Rel.trans ?_ ((poly θ a d i j e).sub (Rel.refl _))
  unfold normAt
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply Rel.sum
  intro r
  rw [exactFrac, ← mul_assoc (2:ℝ)]
  have he := quad (B^(level e-j.val)) (L B θ a d i.val j.val r)
    (L B θ a d i.val (level e) r) (by push_cast; exact liftL θ a d _ _ _ h r)
  push_cast at he
  exact he

end
end E176
