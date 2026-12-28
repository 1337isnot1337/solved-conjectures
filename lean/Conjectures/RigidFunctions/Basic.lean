import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Rigid functions: definitions

For a function `f : E → ℝ` the graph is a subset of the Euclidean product `WithLp 2 (E × ℝ)`, whose
norm is `√(‖x‖² + z²)`. Two graphs are isometric if there is a distance-preserving bijection between
them, with the induced metrics.
-/

open Filter Topology

namespace RigidFunctions

/-- The Euclidean product `E × ℝ`. -/
abbrev Sp (E : Type*) := WithLp 2 (E × ℝ)

/-- The point `(x, z)` of the Euclidean product. -/
abbrev pt {E : Type*} (x : E) (z : ℝ) : Sp E := WithLp.toLp 2 (x, z)

lemma sp_ext {E : Type*} {p q : Sp E} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- The graph of `f`, as a subset of the Euclidean product `E × ℝ`. -/
def graph {E : Type*} (f : E → ℝ) : Set (Sp E) := {p | p.snd = f p.fst}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The graphs of `f` and `g` are isometric. -/
def GraphIsometric (f g : E → ℝ) : Prop := Nonempty (graph f ≃ᵢ graph g)

/-- `f` is vertically rigid for the set `C` of factors: the graph of `c f` is isometric to the graph
of `f` for every `c ∈ C`. -/
def VerticallyRigidFor (C : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ c ∈ C, GraphIsometric (fun x => c * f x) f

/-- `f` is horizontally rigid for the set `C` of factors: the graph of `x ↦ f (c x)` is isometric to
the graph of `f` for every `c ∈ C`. -/
def HorizontallyRigidFor (C : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ c ∈ C, GraphIsometric (fun x => f (c • x)) f

/-- An uncountable set of reals has a point at which it accumulates. -/
lemma exists_frequently_mem {C : Set ℝ} (hC : ¬ C.Countable) :
    ∃ x ∈ C, ∃ᶠ z in 𝓝[≠] x, z ∈ C := by
  by_contra! h
  apply hC
  have : DiscreteTopology C := discreteTopology_subtype_iff.2 fun x hx => by
    rw [← disjoint_iff, disjoint_principal_right]
    exact h x hx
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- An analytic function on `(0, ∞)` that vanishes on an uncountable set vanishes everywhere. -/
lemma eq_zero_of_uncountable {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Set.Ioi 0)) {C : Set ℝ}
    (hC : ¬ C.Countable) (hpos : ∀ c ∈ C, 0 < c) (h0 : ∀ c ∈ C, h c = 0) :
    ∀ c, 0 < c → h c = 0 := by
  obtain ⟨x, hx, hfr⟩ := exists_frequently_mem hC
  exact fun c hc => hh.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_Ioi (hpos x hx) (hfr.mono fun z hz => h0 z hz) hc

end RigidFunctions
