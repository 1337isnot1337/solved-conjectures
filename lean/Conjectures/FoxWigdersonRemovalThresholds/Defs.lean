import Conjectures.K123HomThreshold
import Conjectures.PolynomialRemovalThresholdsDense.Density
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Removal thresholds: definitions

The linear and polynomial removal thresholds of Fox and Wigderson, the chromatic threshold, and the
notions of critical edges, near-acyclic graphs and decomposition families. The homomorphism
threshold is `K123HomThreshold.homThreshold`.
-/

namespace FoxWigdersonRemovalThresholds

open SimpleGraph

/-- `G` can be made `H`-free by deleting at most `t` edges. -/
def CanRemove {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ G' ≤ G, H.Free G' ∧ ((G.edgeSet \ G'.edgeSet).ncard : ℝ) ≤ t

open Classical in
/-- The numbers `δ ∈ [0, 1]` such that every graph with `n` vertices, minimum degree at least `γ n`
and at most `δ n^h` copies of `H` can be made `H`-free by deleting at most `ε n²` edges. A copy is
an injective homomorphism, so `labelledCopyCount` counts copies. -/
def fwSet {W : Type*} [Fintype W] (ε : ℝ) (H : SimpleGraph W) (γ : ℝ) : Set ℝ :=
  {δ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), γ * n ≤ G.minDegree →
    G.labelledCopyCount H ≤ δ * (n : ℝ) ^ Fintype.card W → CanRemove H G (ε * (n : ℝ) ^ 2)}

/-- The function `δ(ε, H; γ)` of Fox and Wigderson: the supremum of `fwSet ε H γ`. -/
noncomputable def fwDensity {W : Type*} [Fintype W] (ε : ℝ) (H : SimpleGraph W) (γ : ℝ) : ℝ :=
  sSup (fwSet ε H γ)

/-- The numbers `γ ∈ [0, 1]` for which `δ(ε, H; γ)` is at least linear in `ε`. -/
def linRemovalSet {W : Type*} [Fintype W] (H : SimpleGraph W) : Set ℝ :=
  {γ | 0 ≤ γ ∧ γ ≤ 1 ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → μ * ε ≤ fwDensity ε H γ}

/-- The linear removal threshold `δ_lin-rem(H)`. -/
noncomputable def linRemovalThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  sInf (linRemovalSet H)

/-- The numbers `γ ∈ [0, 1]` for which `δ(ε, H; γ)` is at least a polynomial in `ε`. -/
def fwPolyRemovalSet {W : Type*} [Fintype W] (H : SimpleGraph W) : Set ℝ :=
  {γ | 0 ≤ γ ∧ γ ≤ 1 ∧ ∃ μ : ℝ, 0 < μ ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → μ * ε ^ (1 / μ) ≤ fwDensity ε H γ}

/-- The polynomial removal threshold `δ_poly-rem(H)`, as defined by Fox and Wigderson. It agrees with
`PolynomialRemovalThresholdsDense.polyRemovalThreshold`, see
`fwPolyRemovalThreshold_eq`. -/
noncomputable def fwPolyRemovalThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  sInf (fwPolyRemovalSet H)

/-- The chromatic number is bounded on the `H`-free graphs with minimum degree at least `γ n`. -/
def ChromBounded {W : Type} (H : SimpleGraph W) (γ : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], H.Free G →
    γ * Fintype.card V ≤ G.minDegree → G.Colorable C

/-- The chromatic threshold `δ_χ(H)`. -/
noncomputable def chromaticThreshold {W : Type} (H : SimpleGraph W) : ℝ :=
  sInf {γ | 0 ≤ γ ∧ ChromBounded H γ}

/-- `uv` is a critical edge: deleting it lowers the chromatic number. -/
def IsCriticalEdge {W : Type*} (H : SimpleGraph W) (u v : W) : Prop :=
  H.Adj u v ∧ (H.deleteEdges {s(u, v)}).chromaticNumber < H.chromaticNumber

/-- `H` has chromatic number three, and its vertices split into an independent set `S` and a set
inducing a forest such that every odd cycle meets `S` in at least two vertices. -/
def IsNearAcyclic {W : Type*} (H : SimpleGraph W) : Prop :=
  H.chromaticNumber = 3 ∧ ∃ S : Set W, H.IsIndepSet S ∧ (H.induce Sᶜ).IsAcyclic ∧
    ∀ (v : W) (c : H.Walk v v), c.IsCycle → Odd c.length →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support

/-- `H` has chromatic number `r ≥ 3`, and deleting some `r - 3` independent sets leaves a near-acyclic
graph. -/
def IsRNearAcyclic {W : Type*} (r : ℕ) (H : SimpleGraph W) : Prop :=
  3 ≤ r ∧ H.chromaticNumber = r ∧ ∃ I : Fin (r - 3) → Set W, (∀ i, H.IsIndepSet (I i)) ∧
    IsNearAcyclic (H.induce (⋃ i, I i)ᶜ)

/-- The decomposition family `𝓜(H)` of a graph with chromatic number `r` contains a forest: some two
classes of a proper `r`-colouring induce a forest. -/
def DecompositionHasForest {W : Type*} (r : ℕ) (H : SimpleGraph W) : Prop :=
  ∃ (c : H.Coloring (Fin r)) (i j : Fin r), i ≠ j ∧ (H.induce {v | c v = i ∨ c v = j}).IsAcyclic

end FoxWigdersonRemovalThresholds
