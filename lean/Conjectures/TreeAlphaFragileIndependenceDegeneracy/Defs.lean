import Conjectures.NearestNeighbourProducts.Treewidth
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Basic.Real.Basic

/-!
# Tree-independence number, general covers and degeneracy

Definitions for `Conjectures.TreeAlphaFragileIndependenceDegeneracy`. Tree-decompositions are those of
`Conjectures.NearestNeighbourProducts.Treewidth`, and the independence number is Mathlib's
`SimpleGraph.indepNum`.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph NearestNeighbourProducts
open scoped Classical

universe u

/-- `G` has a tree-decomposition with a finite tree in which every bag induces a graph of
independence number at most `k`. -/
def HasTreeAlphaAtMost {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (D : TreeDecomposition G ι),
    ∀ i, (G.induce (D.bag i : Set V)).indepNum ≤ k

/-- The tree-independence number: the least `k` such that `G` has a tree-decomposition in which every
bag has independence number at most `k`. -/
noncomputable def treeAlpha {V : Type u} (G : SimpleGraph V) : ℕ := sInf {k | HasTreeAlphaAtMost G k}

/-- A `β`-general cover of a graph with vertex set `V`: a nonempty finite multiset of sets of vertices
such that every vertex lies in at least `β |𝒞|` members, counted with multiplicity. -/
def IsGeneralCover {V : Type u} (β : ℝ) (𝒞 : Multiset (Finset V)) : Prop :=
  𝒞 ≠ 0 ∧ ∀ v, β * 𝒞.card ≤ (𝒞.filter (v ∈ ·)).card

/-- A class of finite graphs is fractionally tree-`α`-fragile if for some `f : ℕ → ℕ` and every
positive integer `r`, every graph of the class has a `(1 - 1/r)`-general cover whose members induce
graphs of tree-independence number at most `f r`. The function `f` is a parameter here. -/
def FragileWith (𝒢 : ∀ V : Type u, SimpleGraph V → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ (V : Type u) [Finite V] (G : SimpleGraph V), 𝒢 V G →
    ∃ 𝒞 : Multiset (Finset V), IsGeneralCover (1 - 1 / (r : ℝ)) 𝒞 ∧
      ∀ C ∈ 𝒞, treeAlpha (G.induce (C : Set V)) ≤ f r

/-- Fractionally tree-`α`-fragile graph classes. -/
def FractionallyTreeAlphaFragile (𝒢 : ∀ V : Type u, SimpleGraph V → Prop) : Prop :=
  ∃ f, FragileWith 𝒢 f

/-- Some nonempty induced subgraph `H` of `G` satisfies `d ≤ μ (H[N_H(v)])` for all its vertices `v`.
Here `μ` is a graph parameter. -/
def HasDenseSubgraph (μ : ∀ {W : Type u}, SimpleGraph W → ℕ) {V : Type u} (G : SimpleGraph V)
    (d : ℕ) : Prop :=
  ∃ X : Set V, X.Nonempty ∧
    ∀ v : X, d ≤ μ ((G.induce X).induce ((G.induce X).neighborSet v))

/-- The independence degeneracy: the largest `d` such that some nonempty induced subgraph `H` of `G`
satisfies `d ≤ α(H[N_H(v)])` for all its vertices `v`. -/
noncomputable def indepDegeneracy {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {d | HasDenseSubgraph (fun {_} H => H.indepNum) G d}

/-- The least number of cliques that cover the vertices of `G`. -/
noncomputable def cliqueCoverNum {V : Type u} (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ 𝒦 : Finset (Set V), 𝒦.card = m ∧ (∀ K ∈ 𝒦, G.IsClique K) ∧ ∀ v, ∃ K ∈ 𝒦, v ∈ K}

/-- The clique cover degeneracy: defined like the independence degeneracy, with the clique cover
number in place of the independence number. -/
noncomputable def cliqueCoverDegeneracy {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {d | HasDenseSubgraph (fun {_} H => cliqueCoverNum H) G d}

end TreeAlphaFragileIndependenceDegeneracy
