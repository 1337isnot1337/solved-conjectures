# Lean formalization: strong valency and countable colorings

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3316) with Claude Sonnet 5.6.

The [source file](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/ErdosGalvinHajnalStrongValency.lean) uses the namespace `ErdosGalvinHajnalStrongValency`.

The Lean module proves the ZFC theorems and implications of the written account. It does not prove any consistency or independence statement, so it does not settle Problem 1 in ZFC.

## Statements

`StrongValencyAssertion V` is the assertion of Problem 1 on a vertex set `V`: every family of subsets of `V` of size $`\aleph_1`$ with countable strong valency has a coloring `V → ℕ` taking at least two values on every edge. It is used with `#V = ℵ_ 1`.

**Lean excerpt**

```lean
def HasCountableStrongValency {V : Type u} (H : Set (Set V)) : Prop :=
  ∀ x : V, ∀ S : Set (Set V), S ⊆ H →
    (∀ E ∈ S, ∀ F ∈ S, E ≠ F → E ∩ F = {x}) → S.Countable

def StrongValencyAssertion (V : Type u) : Prop :=
  ∀ H : Set (Set V), (∀ E ∈ H, #E = ℵ_ 1) → HasCountableStrongValency H →
    ∃ c : V → ℕ, ProperColoring H c

theorem strongValencyAssertion_of_transversal {V : Type u} {I : Type v} (hV : #V = ℵ_ 1)
    (hI : #I = ℵ_ 2) (ht : TransversalHypothesis I V) : StrongValencyAssertion V
```

`hasCountableStrongValency_iff` shows that, when `#V = ℵ_ 1`, the definition agrees with the wording of the written theorem: there are no point $`x`$ and $`\aleph_1`$ distinct edges meeting pairwise exactly in $`\{x\}`$.

`TransversalHypothesis I V` says that there are functions `f i : V → ℕ` for `i : I` such that any two distinct ones agree on a countable set only.

| Written claim | Lean theorem |
|---|---|
| Transversal hypothesis implies the assertion | `strongValencyAssertion_of_transversal` |
| The same when edges are only assumed to have two or more points | `exists_coloring_of_transversal` |
| Statement of the posted formalization goal, on `(ℵ_ 1).out` and `(ℵ_ 2).out` | `countably_colorable_of_transversal` |
| Pairwise countable agreement means no monochromatic two-row rectangle of uncountable width | `countable_agreement_iff` |
| Galvin's argument: a Kurepa tree gives transversal rows | `transversal_of_hasKurepaTree` |
| A Kurepa tree implies the assertion | `strongValencyAssertion_of_hasKurepaTree`, `omega1_of_hasKurepaTree` |
| Máté's counterexample from a dense ideal | `mate_counterexample`, `not_strongValencyAssertion_of_denseIdeal` |
| The nonstationary ideal is proper, countably complete and contains the countable sets | `isUniformSigmaIdeal_nonstationary` |
| Density of the nonstationary ideal refutes the assertion | `not_strongValencyAssertion_of_nonstationary_dense`, `omega1_not_of_nonstationary_dense` |
| Uncountable edges without an uncountable disjoint subfamily can be countably colored (Ulam matrix) | `exists_coloring_of_noUncountableDisjoint` |
| Every link of a family satisfying the valency bound can be countably colored | `exists_link_coloring` |
| The same for a countable union of such families | `exists_coloring_iUnion` |
| Common colorings of tails for all links, along a club | `exists_club_link_tail_coloring` |
| At most $`\aleph_1`$ uncountable edges can be 2-colored | `exists_two_coloring_of_mk_le` |
| The tail-edge example | `tail_example` |
| The trimming example | `trimming_example` |
| The link formulation of the valency bound, as an equivalence | `hasCountableStrongValency_iff_noUncountableDisjoint_link` |
| A countable union of such families has no uncountable disjoint subfamily | `noUncountableDisjoint_iUnion` |
| A counterexample has more than $`\aleph_1`$ edges | `aleph_one_lt_mk_of_not_properColoring` |
| In the tail example, every two edges share an uncountable set | `tail_example_inter_not_countable` |

## What the definitions model

* An ordinal of type $`\omega_1`$ is modelled by a well-order whose proper initial segments are countable, on a set of size $`\aleph_1`$. `Omega1` is Mathlib's type of ordinals below `(ℵ_ 1).ord`; `exists_omegaOne_order` puts such an order on any set of size $`\aleph_1`$.
* "Countable" includes finite and empty.
* `IsUniformSigmaIdeal J` says that `J` is closed under subsets and countable unions, contains every countable set and does not contain the whole space.
* `HasDenseFamily J` gives sets `D i`, indexed by the vertex set, none in `J`, such that every `C` outside `J` has some `D i \ C` in `J`. This is a dense subset of size at most $`\aleph_1`$ in the nonzero part of the quotient.
* `nonstationaryIdeal V` consists of the sets that are not stationary in the sense of Mathlib's `IsStationary`.
* `CountableLevelTree V` is a tree with levels in `V`, countable levels and exactly one predecessor of each node on every lower level. `HasKurepaTree V` asks for such a tree with at least $`\aleph_2`$ cofinal branches, a branch being an increasing choice of one node on every level.

The hypotheses of the two directions (the transversal hypothesis, a Kurepa tree, a dense ideal) are assumptions of the theorems. The module proves none of them.

## Not covered

* Solovay's theorem that $`V=L`$ gives a Kurepa tree, and hence the statement that $`V=L`$ implies the assertion. The formal version starts from a Kurepa tree or from the transversal rows.
* Gödel's relative consistency of $`V=L`$.
* Woodin's theorem on the consistency of an $`\omega_1`$-dense nonstationary ideal.
* Both consistency implications and the independence of the assertion from ZFC.
* Theorem 4.2 of the 1975 paper (countable edges), which the written account cites and does not reprove. `exists_coloring_of_transversal` covers edges with two or more points only under the transversal hypothesis.
