import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# Decompositions of partite graphs and the published existence theorem

The definitions needed to state the partite case of the graph decomposition theorem used in
Section 5.  The theorem itself appears only as the proposition `PartiteDecompositionTheorem J`;
it is never asserted.
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

open Classical in
/-- `G`, with vertex classes `Fin (a i)`, is `(η, s, D)`-typical: for every set `T` of at most `s`
vertices and every class `i`, the number of common neighbors of `T` in class `i` is
`(1 ± η) a_i ∏_{v ∈ T} D(v, i)`. -/
def Typical {a : V → ℕ} (G : SimpleGraph (Σ i, Fin (a i))) (η : ℝ) (s : ℕ) (D : V → V → ℝ) :
    Prop :=
  ∀ T : Finset (Σ i, Fin (a i)), T.card ≤ s → ∀ i,
    |((univ.filter fun y : Fin (a i) => ∀ v ∈ T, G.Adj v ⟨i, y⟩).card : ℝ) -
      a i * ∏ v ∈ T, D v.1 i| ≤ η * (a i * ∏ v ∈ T, D v.1 i)

open Classical in
/-- Divisibility of `G` for copies of `J` having vertex `i` in class `i`: all pairs of classes
adjacent in `J` span the same number of edges, other pairs span none, and each vertex has the same
degree into every class adjacent to its own. -/
def PartiteDivisible (J : SimpleGraph V) {a : V → ℕ} (G : SimpleGraph (Σ i, Fin (a i))) : Prop :=
  (∃ m : ℕ, ∀ i j, (univ.filter fun p : Fin (a i) × Fin (a j) => G.Adj ⟨i, p.1⟩ ⟨j, p.2⟩).card =
    if J.Adj i j then m else 0) ∧
  ∀ i x, ∃ k : ℕ, ∀ j, (univ.filter fun y : Fin (a j) => G.Adj ⟨i, x⟩ ⟨j, y⟩).card =
    if J.Adj i j then k else 0

/-- `G` has a decomposition into copies of `J` having vertex `i` in class `i`: a finite set of
such copies in `G` contains each edge of `G` exactly once. -/
def HasPartiteDecomposition (J : SimpleGraph V) {a : V → ℕ} (G : SimpleGraph (Σ i, Fin (a i))) :
    Prop :=
  ∃ H : Finset (∀ i, Fin (a i)), (∀ φ ∈ H, ∀ i j, J.Adj i j → G.Adj ⟨i, φ i⟩ ⟨j, φ j⟩) ∧
    ∀ i j x y, G.Adj ⟨i, x⟩ ⟨j, y⟩ → J.Adj i j ∧ ∃! φ, φ ∈ H ∧ φ i = x ∧ φ j = y

/-- The statement, for a fixed finite graph `J`, of the published partite decomposition theorem
(Glock, Joos, Kim, Kühn and Osthus, *Resolution of the Oberwolfach problem*, Theorem 3.6, there
deduced from work of Keevash), when each vertex of `J` has a class of its own.  For every density
bound `d` there are `s`, `η` and `n₀` such that for `n ≥ n₀` every typical and divisible partite
graph with class sizes between `d n` and `n`, and with densities at least `d` on the edges of `J`,
has a decomposition into copies of `J`. -/
def PartiteDecompositionTheorem (J : SimpleGraph V) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ s : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : V → ℕ,
    (∀ i, d * n ≤ a i ∧ a i ≤ n) → ∀ D : V → V → ℝ, (∀ i j, D i j = D j i) →
    (∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) → (∀ i j, J.Adj i j → d ≤ D i j) →
    ∀ G : SimpleGraph (Σ i, Fin (a i)), Typical G η s D → PartiteDivisible J G →
      HasPartiteDecomposition J G

end RamaniPortCost
