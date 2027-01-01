import Conjectures.ConstantinescuSewing.Grid
import Conjectures.ConstantinescuSewing.Weld
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The sewn surface and its conformal structures

This file contains the definitions for the statement of the theorem: the surface `X_β`, its
conformal structures, conformal maps onto round annuli, and hyperbolic and parabolic sewing
functions. Conformal structures are complex manifold structures of dimension one.
-/

open Set Filter Topology Complex
open scoped Manifold ContDiff ENNReal

namespace ConstantinescuSewing

variable (β : SewingFunction)

/-- The identification of `x` with `β x + i` for `x > 0`. The set `Hb β.start` is the union of the
half-strip `{0 < Re z, 0 < Im z < 1}`, the half-line `(0, ∞)` and the half-line `i + (β(0), ∞)`. -/
def Glue (z w : Hb β.start) : Prop := (z : ℂ).im = 0 ∧ (w : ℂ) = β (z : ℂ).re + I

/-- The surface `X_β`, with the quotient topology. -/
def Sewn : Type := Quot (Glue β)

instance : TopologicalSpace (Sewn β) := inferInstanceAs (TopologicalSpace (Quot (Glue β)))

lemma one_mem_Hb : (1 : ℂ) ∈ Hb β.start := Or.inr (Or.inl ⟨by simp, by simp⟩)

instance : Inhabited (Sewn β) := ⟨Quot.mk _ ⟨1, one_mem_Hb β⟩⟩

open Classical in
/-- The point of `X_β` given by a point of `Hb β.start`. At other points the value has no
meaning. -/
noncomputable def emb (z : ℂ) : Sewn β :=
  if h : z ∈ Hb β.start then Quot.mk _ ⟨z, h⟩ else default

/-- A conformal structure of `X_β` that extends the one of the half-strip: the structure of a
complex manifold of dimension one, compatible with the topology of `X_β`, such that the inclusion of
the half-strip is holomorphic. We do not ask that the surface is Hausdorff with a countable base.
The surfaces of Theorem 1 have both properties, because they are homeomorphic to an annulus. -/
structure ConformalStructure where
  /-- The charts. -/
  charts : ChartedSpace ℂ (Sewn β)
  isManifold : IsManifold 𝓘(ℂ) ω (Sewn β)
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (emb β) Hs

/-- `β` defines a conformal sewing. -/
def DefinesSewing : Prop := Nonempty (ConformalStructure β)

/-- The round annulus `{r < |z| < ρ}`, where `ρ = ∞` is allowed. -/
def annulus (r ρ : ℝ≥0∞) : Set ℂ := {z | r < ‖z‖ₑ ∧ ‖z‖ₑ < ρ}

/-- The filter of neighbourhoods of the end `∞` of `X_β`. A set belongs to it if it contains the
points of `X_β` given by all `z` with sufficiently large real part. -/
noncomputable def endFilter : Filter (Sewn β) := map (emb β) (comap re atTop ⊓ 𝓟 (Hb β.start))

variable {β}

/-- The identity is a conformal map between two conformal structures, that is, the two
structures are the same. -/
def ConformalStructure.Same (s s' : ConformalStructure β) : Prop :=
  @MDifferentiable ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s.charts ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts id ∧
  @MDifferentiable ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s'.charts ℂ _ _ ℂ _ 𝓘(ℂ) (Sewn β) _ s.charts id

/-- A conformal map `Ψ` of an open subset `U` of `X_β` onto an open subset `A` of the plane, with
inverse `J`. -/
structure ConformalStructure.ConformalMap (s : ConformalStructure β) (U : Set (Sewn β)) (A : Set ℂ)
    (Ψ : Sewn β → ℂ) (J : ℂ → Sewn β) : Prop where
  isOpen : IsOpen U
  mapsTo : MapsTo Ψ U A
  mapsTo' : MapsTo J A U
  left_inv : ∀ x ∈ U, J (Ψ x) = x
  right_inv : ∀ z ∈ A, Ψ (J z) = z
  holomorphic : letI := s.charts; MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ U
  holomorphic' : letI := s.charts; MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) J A

/-- A neighbourhood of the end `∞` of `X_β` is conformally equivalent to an annulus
`{r < |z| < ρ}`, where the end corresponds to `|z| → ρ`. -/
def ConformalStructure.EndModel (s : ConformalStructure β) (ρ : ℝ≥0∞) : Prop :=
  ∃ U r Ψ J, r < ρ ∧ s.ConformalMap U (annulus r ρ) Ψ J ∧
    endFilter β = comap (fun x => ‖Ψ x‖ₑ) (𝓝 ρ) ⊓ 𝓟 U

variable (β)

/-- `β` is hyperbolic: it defines a conformal sewing for which the end `∞` corresponds to the outer
boundary circle of an annulus with finite outer radius. -/
def Hyperbolic : Prop := ∃ s : ConformalStructure β, ∃ ρ : ℝ≥0∞, ρ ≠ ⊤ ∧ s.EndModel ρ

/-- `β` is parabolic: it defines a conformal sewing for which the end `∞` corresponds to the end
`|z| → ∞` of an annulus with infinite outer radius. -/
def Parabolic : Prop := ∃ s : ConformalStructure β, s.EndModel ⊤

end ConstantinescuSewing
