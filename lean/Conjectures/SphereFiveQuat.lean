import Conjectures.SphereFivePullback
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The two-sphere through quaternions

A nonzero quaternion `g` stands for the point `g i g⁻¹` of the unit sphere of imaginary
quaternions. Two quaternions give the same point when they differ by a complex factor on the
right. The points of `g` and `h` lie at the forbidden distance exactly when the two complex
parts of `star g * h` have squared lengths in the ratio `m ^ 2`.
-/

open MeasureTheory Set Topology Module
open scoped Quaternion ComplexConjugate

namespace SphereFive

noncomputable scoped instance : MeasurableSpace ℍ[ℝ] := borel _
scoped instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-- Squared length of the complex part. -/
def N₁ (g : ℍ[ℝ]) : ℝ := g.re^2+g.imI^2
/-- Squared length of the part orthogonal to the complex numbers. -/
def N₂ (g : ℍ[ℝ]) : ℝ := g.imJ^2+g.imK^2

/-- The forbidden relation with parameter `m`. -/
def Forb (m : ℝ) (g h : ℍ[ℝ]) : Prop := N₂ (star g*h) = m^2*N₁ (star g*h)

/-- The rotation taking a point to one at the forbidden distance. -/
def B (m : ℝ) : ℍ[ℝ] := ⟨1, 0, m, 0⟩

/-- The point `1+xi` of a circle in the half-angle coordinate. -/
def K (x : ℝ) : ℂ := ⟨1, x⟩

theorem N₁_mul (g : ℍ[ℝ]) (z : ℂ) : N₁ (g*z) = Complex.normSq z*N₁ g := by
  simp [N₁, Complex.normSq_apply]; ring

theorem N₂_mul (g : ℍ[ℝ]) (z : ℂ) : N₂ (g*z) = Complex.normSq z*N₂ g := by
  simp [N₂, Complex.normSq_apply]; ring

theorem N₁_star (g : ℍ[ℝ]) : N₁ (star g) = N₁ g := by simp [N₁]

theorem N₂_star (g : ℍ[ℝ]) : N₂ (star g) = N₂ g := by simp [N₂]

theorem N₁_real (r : ℝ) (g : ℍ[ℝ]) : N₁ (r*g) = r^2*N₁ g := by simp [N₁]; ring

theorem N₂_real (r : ℝ) (g : ℍ[ℝ]) : N₂ (r*g) = r^2*N₂ g := by simp [N₂]; ring

theorem N_add (g : ℍ[ℝ]) : N₁ g+N₂ g = ‖g‖^2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [N₁, N₂]; ring

theorem star_mul_self (g : ℍ[ℝ]) : star g*g = ((‖g‖^2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

theorem Forb.symm {m : ℝ} {g h : ℍ[ℝ]} (H : Forb m g h) : Forb m h g := by
  unfold Forb at *
  rw [← N₂_star, ← N₁_star, star_mul, star_star]; exact H

theorem forb_mul_left {m : ℝ} {x g h : ℍ[ℝ]} (hx : x ≠ 0) : Forb m (x*g) (x*h) ↔ Forb m g h := by
  have e : star (x*g)*(x*h) = ((‖x‖^2 : ℝ) : ℍ[ℝ])*(star g*h) := by
    rw [star_mul, mul_assoc, ← mul_assoc (star x), star_mul_self, ← mul_assoc,
      ← Quaternion.coe_commutes, mul_assoc]
  have h0 : ((‖x‖^2)^2 : ℝ) ≠ 0 := by positivity
  unfold Forb
  rw [e, N₂_real, N₁_real]
  constructor
  · intro H; exact mul_left_cancel₀ h0 (by linear_combination H)
  · intro H; linear_combination (‖x‖^2)^2*H

theorem forb_mul_right {m : ℝ} {g h : ℍ[ℝ]} {z : ℂ} (hz : z ≠ 0) :
    Forb m g (h*z) ↔ Forb m g h := by
  have h0 : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr hz
  unfold Forb
  rw [← mul_assoc, N₂_mul, N₁_mul]
  constructor
  · intro H; exact mul_left_cancel₀ h0 (by linear_combination H)
  · intro H; linear_combination Complex.normSq z*H

theorem forb_circle {m : ℝ} {g : ℍ[ℝ]} (u : ℂ) : Forb m g (g*u*B m) := by
  have e : star g*(g*u*B m) = ((‖g‖^2 : ℝ) : ℍ[ℝ])*(u*B m) := by
    rw [← mul_assoc, ← mul_assoc, star_mul_self, mul_assoc]
  unfold Forb
  rw [e, N₂_real, N₁_real]
  simp [N₁, N₂, B]; ring

theorem B_ne (m : ℝ) : B m ≠ 0 := fun h => by
  have := congrArg QuaternionAlgebra.re h; simp [B] at this

theorem K_ne (x : ℝ) : K x ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp [K] at this

theorem coe_ne {z : ℂ} (hz : z ≠ 0) : (z : ℍ[ℝ]) ≠ 0 := fun h => hz <| by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  exact Complex.ext (by simpa using h1) (by simpa using h2)

/-- Two steps from the point of `1`, in half-angle coordinates. -/
def W (m t s : ℝ) : ℍ[ℝ] := K t*B m*K s*B m

theorem W_ne (m t s : ℝ) : W m t s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (coe_ne (K_ne t)) (B_ne m)) (coe_ne (K_ne s))) (B_ne m)

end SphereFive
