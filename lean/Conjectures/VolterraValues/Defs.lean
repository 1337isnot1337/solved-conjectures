import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.Semicontinuity.Basic
import Conjectures.DiscriminantsAndCapacity.Energy

/-!
# Volterra values of holomorphic operator functions: definitions

A function is called holomorphic on an open set `Ω` if it is `DifferentiableOn ℂ` there. The
objects defined here are plurisubharmonic functions with values in `EReal`, pseudoconvex sets,
polar sets, Volterra operators and analytic multifunctions. The three published theorems of
several complex variables that the proof for several parameters uses are stated as propositions
(`HullTheorem`, `OkaWeil`, `CousinOne`). They are not proved here.
-/

open Set Metric Real

namespace VolterraValues

/-- `v` is plurisubharmonic on `Ω`, where the constant `-∞` is allowed: `v` is upper
semicontinuous, is nowhere `+∞`, and satisfies the sub-mean value inequality on every closed disc
`{a + ζ b : |ζ| ≤ 1}` in `Ω`. The mean value of an upper semicontinuous function on the circle is
the infimum of the mean values of its continuous real majorants, so the inequality is stated for
all such majorants `φ`. For `E = ℂ` these are the subharmonic functions. -/
def PSH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E → EReal) (Ω : Set E) : Prop :=
  UpperSemicontinuousOn v Ω ∧ (∀ z ∈ Ω, v z < ⊤) ∧
    ∀ a b : E, (∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • b ∈ Ω) →
      ∀ φ : ℂ → ℝ, ContinuousOn φ (sphere 0 1) →
        (∀ ζ ∈ sphere (0 : ℂ) 1, v (a + ζ • b) ≤ φ ζ) → v a ≤ (circleAverage φ 0 1 : ℝ)

/-- An open set is pseudoconvex if it has a continuous plurisubharmonic exhaustion function
(Hörmander, Definition 2.6.8). -/
def IsPseudoconvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∃ φ : E → ℝ, ContinuousOn φ Ω ∧ PSH (fun z => (φ z : EReal)) Ω ∧
    ∀ c : ℝ, IsCompact {z | z ∈ Ω ∧ φ z ≤ c}

/-- `K` is convex in `Ω` with respect to the holomorphic functions on `Ω`. -/
def HolConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K Ω : Set E) : Prop :=
  ∀ x ∈ Ω \ K, ∃ h : E → ℂ, DifferentiableOn ℂ h Ω ∧ ∀ y ∈ K, ‖h y‖ < ‖h x‖

/-- The statement that in a pseudoconvex open set of the space `E` the plurisubharmonic hull of a
compact set contains its holomorphic hull. -/
def HullTheoremOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ Ω : Set E, IsPseudoconvex Ω → ∀ K ⊆ Ω, IsCompact K → ∀ x ∈ Ω,
    (∃ ψ : E → EReal, PSH ψ Ω ∧ ∀ y ∈ K, ψ y < ψ x) →
      ∃ h : E → ℂ, DifferentiableOn ℂ h Ω ∧ ∀ y ∈ K, ‖h y‖ < ‖h x‖

/-- The Oka–Weil approximation statement for the space `E`. -/
def OkaWeilOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ Ω : Set E, IsPseudoconvex Ω → ∀ K ⊆ Ω, IsCompact K → HolConvex K Ω →
    ∀ (U : Set E) (f : E → ℂ), IsOpen U → K ⊆ U → DifferentiableOn ℂ f U → ∀ ε > 0,
      ∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ y ∈ K, ‖g y - f y‖ ≤ ε

/-- The first Cousin problem for two open sets with pseudoconvex union, in the space `E`. -/
def CousinOneOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ A B : Set E, IsOpen A → IsOpen B → IsPseudoconvex (A ∪ B) →
    ∀ c : E → ℂ, DifferentiableOn ℂ c (A ∩ B) →
      ∃ a b : E → ℂ, DifferentiableOn ℂ a A ∧ DifferentiableOn ℂ b B ∧
        ∀ x ∈ A ∩ B, c x = b x - a x

/-- **Hörmander, Theorem 4.3.4** (*An Introduction to Complex Analysis in Several Variables*), the
part that is used: a point of a pseudoconvex open set of `ℂ^N` that is separated from a compact
set by a plurisubharmonic function is separated from it by a holomorphic function. -/
def HullTheorem : Prop := ∀ N : ℕ, HullTheoremOn (Fin N → ℂ)

/-- **Oka–Weil** (Hörmander, Theorem 4.3.2): in a pseudoconvex open set of `ℂ^N` a function that
is holomorphic near a holomorphically convex compact set is a uniform limit on this set of
functions that are holomorphic in the whole open set. -/
def OkaWeil : Prop := ∀ N : ℕ, OkaWeilOn (Fin N → ℂ)

/-- **The first Cousin problem** (Hörmander, Theorem 5.5.1) for a covering of a pseudoconvex open
set of `ℂ^N` by two open sets. -/
def CousinOne : Prop := ∀ N : ℕ, CousinOneOn (Fin N → ℂ)

/-- A set in the plane is polar if all its compact subsets have logarithmic capacity `0`, that is
if no probability measure with compact support in the set has finite logarithmic energy. -/
def IsPolar (P : Set ℂ) : Prop :=
  ∀ Q ⊆ P, IsCompact Q → DiscriminantsAndCapacity.logCapacity Q = 0

/-- The sequence space `ℓ²`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- A Volterra operator is a compact operator with spectrum `{0}`. -/
def IsVolterra {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  IsCompactOperator T ∧ spectrum ℂ T = {0}

/-- `T` is a holomorphic function on `D` whose values are compact operators. -/
def IsHolCompact {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (T : E → H →L[ℂ] H) (D : Set E) : Prop :=
  DifferentiableOn ℂ T D ∧ ∀ z ∈ D, IsCompactOperator (T z)

/-- An analytic multifunction on an open set `D` of the plane: the values are nonempty compact
sets, the function is upper semicontinuous, and the complement of the graph in `D × ℂ` is
pseudoconvex. -/
def IsAnalyticMultifunction (K : ℂ → Set ℂ) (D : Set ℂ) : Prop :=
  (∀ z ∈ D, (K z).Nonempty ∧ IsCompact (K z)) ∧
  (∀ z₀ ∈ D, ∀ U : Set ℂ, IsOpen U → K z₀ ⊆ U → ∃ δ > 0, ∀ z ∈ D, ‖z - z₀‖ < δ → K z ⊆ U) ∧
  IsPseudoconvex {p : ℂ × ℂ | p.1 ∈ D ∧ p.2 ∉ K p.1}

end VolterraValues
