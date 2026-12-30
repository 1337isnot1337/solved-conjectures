import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Paths of finite length to the boundary of a finely open set: definitions

The objects of the theorem on accessible points of finely open sets: superharmonic functions, the
fine topology, polar sets, the base of a set, swept functions, Green functions, Brownian motion,
hitting times and the Keldysh measure.  The four published theorems of classical potential theory
that the final theorem takes as hypotheses are stated at the end as propositions.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal

namespace FinelyOpenFinitePaths

/-- Euclidean space of dimension `n`. -/
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A function `u` with values in `(-∞, ∞]` is superharmonic on the open set `Ω` if it is lower
semicontinuous, is not identically `∞` on any component of `Ω`, and its mean value over each closed
ball in `Ω` is at most its value at the centre.  If the value at the centre is finite, the mean
value inequality includes that `u` is integrable over the ball. -/
structure SuperharmonicOn (u : Eu n → EReal) (Ω : Set (Eu n)) : Prop where
  lsc : LowerSemicontinuousOn u Ω
  ne_bot : ∀ z ∈ Ω, u z ≠ ⊥
  exists_ne_top : ∀ z ∈ Ω, ∃ y ∈ connectedComponentIn Ω z, u y ≠ ⊤
  mean_le : ∀ z r, 0 < r → closedBall z r ⊆ Ω → u z ≠ ⊤ →
    (∀ᵐ y ∂volume.restrict (closedBall z r), u y ≠ ⊤) ∧
    IntegrableOn (fun y => (u y).toReal) (closedBall z r) ∧
    ⨍ y in closedBall z r, (u y).toReal ≤ (u z).toReal

/-- The fine topology: the coarsest topology for which all superharmonic functions on the whole
space are continuous. -/
@[instance_reducible] noncomputable def fineTopology (n : ℕ) : TopologicalSpace (Eu n) :=
  ⨅ u ∈ {u : Eu n → EReal | SuperharmonicOn u univ}, TopologicalSpace.induced u inferInstance

/-- Open sets of the fine topology. -/
def FinelyOpen (V : Set (Eu n)) : Prop := IsOpen[fineTopology n] V

/-- A set is polar if some superharmonic function on the whole space is `∞` on it. -/
def IsPolar (Z : Set (Eu n)) : Prop :=
  ∃ u : Eu n → EReal, SuperharmonicOn u univ ∧ ∀ z ∈ Z, u z = ⊤

/-- The base of `A`: the points at which `A` is not thin, that is, the fine limit points of `A`. -/
def base (A : Set (Eu n)) : Set (Eu n) :=
  {y | y ∈ @closure _ (fineTopology n) (A \ {y})}

/-- The reduced function: the infimum of all positive superharmonic functions on `Ω` that are at
least `u` on `A`. -/
noncomputable def reduced (Ω A : Set (Eu n)) (u : Eu n → ℝ≥0∞) (y : Eu n) : ℝ≥0∞ :=
  ⨅ v ∈ {v : Eu n → ℝ≥0∞ | SuperharmonicOn (fun z => (v z : EReal)) Ω ∧ ∀ z ∈ A, u z ≤ v z}, v y

/-- The swept function (balayage) of `u` on `A`: the lower semicontinuous regularization of the
reduced function. -/
noncomputable def swept (Ω A : Set (Eu n)) (u : Eu n → ℝ≥0∞) (y : Eu n) : ℝ≥0∞ :=
  liminf (reduced Ω A u) (𝓝 y)

/-- The radial profile of the fundamental solution as a function of the squared distance. -/
noncomputable def profile (n : ℕ) (q : ℝ) : ℝ :=
  if n = 2 then -(Real.log q) / 2 else q ^ ((2 - n : ℝ) / 2)

/-- The fundamental solution up to a positive constant factor: `-log ‖z‖` in the plane and
`‖z‖ ^ (2 - n)` otherwise. -/
noncomputable def fundamental (z : Eu n) : ℝ := profile n (‖z‖ ^ 2)

/-- `G x y` is the Green function of `Ω` with pole `x`, up to the positive constant factor in
`fundamental`: it is nonnegative, `∞` at the pole, it differs from the fundamental solution by a
harmonic function, and no harmonic minorant of `G x` is positive anywhere. -/
structure IsGreenFunction (Ω : Set (Eu n)) (G : Eu n → Eu n → ℝ≥0∞) : Prop where
  pole : ∀ x ∈ Ω, G x x = ∞
  singular : ∀ x ∈ Ω, ∃ h : Eu n → ℝ, InnerProductSpace.HarmonicOnNhd h Ω ∧
    ∀ y ∈ Ω, y ≠ x → G x y ≠ ∞ ∧ (G x y).toReal = fundamental (y - x) - h y
  minorant : ∀ x ∈ Ω, ∀ h : Eu n → ℝ, InnerProductSpace.HarmonicOnNhd h Ω →
    (∀ y ∈ Ω, ENNReal.ofReal (h y) ≤ G x y) → ∀ y ∈ Ω, h y ≤ 0

variable {S : Type*} [MeasurableSpace S]

/-- `W` is a Brownian motion in `ℝⁿ` that starts at `x`: the paths are continuous and start at
`x`, and the coordinates of `W - x` are independent real Brownian motions. -/
structure IsBrownianFrom (x : Eu n) (W : ℝ≥0 → S → Eu n) (P : Measure S) : Prop where
  measurable : ∀ t, Measurable (W t)
  start : ∀ ω, W 0 ω = x
  continuous : ∀ ω, Continuous fun t => W t ω
  coord : ∀ i, ProbabilityTheory.IsBrownianReal (fun t ω => W t ω i - x i) P
  indep : ProbabilityTheory.iIndepFun (fun (i : Fin n) ω (t : ℝ≥0) => W t ω i) P

/-- The hitting time `inf {s > 0 : W_s ∈ A}`. -/
noncomputable def hittingTime (W : ℝ≥0 → S → Eu n) (A : Set (Eu n)) (ω : S) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : 0 < s ∧ W s ω ∈ A), (s : ℝ≥0∞)

/-- The position at the hitting time (used only where the hitting time is finite). -/
noncomputable def hittingPoint (W : ℝ≥0 → S → Eu n) (A : Set (Eu n)) (ω : S) : Eu n :=
  W (hittingTime W A ω).toNNReal ω

/-- The Keldysh measure of `V`: the law of `W_T` on `{T < ∞}`, where `T` is the hitting time of the
complement of `V`. -/
noncomputable def keldysh (W : ℝ≥0 → S → Eu n) (P : Measure S) (V : Set (Eu n)) :
    Measure (Eu n) :=
  (P.restrict {ω | hittingTime W Vᶜ ω < ∞}).map (hittingPoint W Vᶜ)

/-- `γ` is a continuous path that starts at `x`, stays in `V` before its end, and ends outside
`V`. -/
structure IsPathToBoundary (V : Set (Eu n)) (x : Eu n) (γ : C(unitInterval, Eu n)) : Prop where
  start : γ 0 = x
  mem : ∀ s, s < 1 → γ s ∈ V
  end_notMem : γ 1 ∉ V

/-- `y` is accessible from `x`: a continuous path of finite length from `x` to `y ∉ V` stays in `V`
before its end. -/
def Accessible (V : Set (Eu n)) (x y : Eu n) : Prop :=
  ∃ γ : C(unitInterval, Eu n), IsPathToBoundary V x γ ∧ γ 1 = y ∧ eVariationOn γ univ < ∞

/-! ### The published theorems that are used as hypotheses -/

/-- **The fundamental convergence theorem** (Brelot, Cartan): the infimum of a family of
superharmonic functions that is locally uniformly bounded below differs from its lower
semicontinuous regularization only on a polar set. -/
def FundamentalConvergence (n : ℕ) : Prop :=
  ∀ (Ω : Set (Eu n)) (F : Set (Eu n → EReal)), IsOpen Ω → (∀ u ∈ F, SuperharmonicOn u Ω) →
    (∀ K ⊆ Ω, IsCompact K → ∃ m : ℝ, ∀ u ∈ F, ∀ y ∈ K, (m : EReal) ≤ u y) →
    IsPolar {y ∈ Ω | liminf (fun z => ⨅ u ∈ F, u z) (𝓝 y) < ⨅ u ∈ F, u y}

/-- **The base of a set**: the base is a Borel set, and the points of a set at which it is thin
form a polar set. -/
def BaseTheorem (n : ℕ) : Prop :=
  ∀ A : Set (Eu n), MeasurableSet (base A) ∧ IsPolar (A \ base A)

/-- **Hunt's theorem on sweeping**: for a Borel set `A` in an open set `Ω` with Green function `G`,
the distribution of Brownian motion from `x` at the hitting time of `A`, on the event that `A` is
hit before `Ω` is left, has as its Green potential the swept function of `G x` on `A`. -/
def HuntSweeping.{u} (n : ℕ) : Prop :=
  ∀ (Ω : Set (Eu n)) (G : Eu n → Eu n → ℝ≥0∞), IsOpen Ω → IsGreenFunction Ω G →
    ∀ A ⊆ Ω, MeasurableSet A → ∀ x ∈ Ω,
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (W : ℝ≥0 → S → Eu n), IsBrownianFrom x W P → ∀ y ∈ Ω,
      ∫⁻ ω in {ω | hittingTime W A ω < hittingTime W Ωᶜ ω}, G (hittingPoint W A ω) y ∂P =
        swept Ω A (G x) y

/-- **The position at a hitting time**: almost surely Brownian motion is at the hitting time of a
Borel set `A` in `A` or at a point where `A` is not thin. -/
def HuntHittingPoint.{u} (n : ℕ) : Prop :=
  ∀ A : Set (Eu n), MeasurableSet A → ∀ (x : Eu n) (S : Type u) [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (W : ℝ≥0 → S → Eu n), IsBrownianFrom x W P →
      ∀ᵐ ω ∂P, hittingTime W A ω < ∞ → hittingPoint W A ω ∈ A ∪ base A

end FinelyOpenFinitePaths
