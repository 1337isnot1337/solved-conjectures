import Conjectures.EightCyclePlaneSimple

/-! Line-to-line paths. Eliminating the two point parameters leaves a
quadratic expression in the middle slope. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {a b e f w t u v s x y : F}

structure Crossing (a b e f w t u v : F) : Prop where
  first : a-t ≠ 0
  last : b-t ≠ 0
  apart : u-v ≠ 0
  x : e = (a-t)*u - (b-t)*v
  y : f = -(a-t)*(b-t)*(u-v)
  z : w = (a-t)*u^2 - (b-t)*v^2

theorem Crossing.nz (h : Crossing a b e f w t u v) : f ≠ 0 := by
  rw [h.y]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.first) h.last) h.apart

theorem Crossing.det (h : Crossing a b e f w t u v) :
    (a-b)*w - e^2 = f*(u-v) := by
  rw [h.x,h.y,h.z]
  ring

theorem Crossing.quad (h : Crossing a b e f w t u v) :
    ((a-b)*w-e^2) * ((a-t)*(b-t)) = -f^2 := by
  rw [h.det,h.y]
  ring

theorem Crossing.pair (h : Crossing a b e f w t u v)
    (g : Crossing a b e f w s x y) (ne : t ≠ s) : t+s = a+b := by
  have nz : (a-b)*w-e^2 ≠ 0 := h.det.symm ▸ mul_ne_zero h.nz h.apart
  have eq := mul_left_cancel₀ nz (h.quad.trans g.quad.symm)
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination eq

theorem Crossing.injective (odd : (2:F) ≠ 0) (h : Crossing a b e f w t u v)
    (g : Crossing a b e f w t x y) : u = x ∧ v = y := by
  have diff := mul_left_cancel₀ h.nz (h.det.symm.trans g.det)
  by_cases eq : a = b
  · subst b
    have nz : e ≠ 0 := by rw [h.x,← mul_sub]; exact mul_ne_zero h.first h.apart
    have sum : u+v = x+y := by
      have i : w = e*(u+v) := by rw [h.z,h.x]; ring
      have j : w = e*(x+y) := by rw [g.z,g.x]; ring
      exact mul_left_cancel₀ nz (i.symm.trans j)
    constructor
    · apply mul_left_cancel₀ odd
      linear_combination sum + diff
    · apply mul_left_cancel₀ odd
      linear_combination sum - diff
  have p : u = x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
    linear_combination g.x - h.x - (b-t)*diff
  exact ⟨p,by linear_combination p - diff⟩

end
end EightCycle.Plane
