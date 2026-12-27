# Lean formalization of the continuum tree graph (partial)

**Status: partial.** Lean checks the [continuum tree construction](continuum-tree.md) and its consequence under the continuum hypothesis, with the hypothesis stated explicitly in the theorem. This is the mathematical input to one side of the independence statement for [Erdős, Hajnal and Szemerédi, Problem 2](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4); the relative consistency of the continuum hypothesis is not formalized. The rest of the package is not covered by this module.

Source: [ErdosHajnalSzemerediContinuumTree.lean](../../lean/Conjectures/ErdosHajnalSzemerediContinuumTree.lean), namespace `ErdosHajnalSzemerediContinuumTree`.

## Theorems

`exists_continuum_graph`: there is a simple graph whose vertex set has cardinality the continuum, which has a proper coloring by $`\aleph_1`$ colors, in which every proper coloring uses a color type of cardinality at least $`\aleph_1`$, and in which every nonempty finite set $`S`$ of vertices contains an independent set $`T`$ with $`\lvert S\rvert+1\le 3\lvert T\rvert`$.

**Lean excerpt**

```lean
theorem exists_continuum_graph :
    ∃ (V : Type) (G : SimpleGraph V), #V = 𝔠 ∧
      (∃ C : Type, #C = ℵ_ 1 ∧ Nonempty (G.Coloring C)) ∧
      (∀ C : Type, Nonempty (G.Coloring C) → ℵ_ 1 ≤ #C) ∧
      ∀ S : Finset V, S.Nonempty →
        ∃ T ⊆ S, G.IsIndepSet (T : Set V) ∧ S.card + 1 ≤ 3 * T.card
```

`problem2_of_continuum_hypothesis`: if the continuum equals $`\aleph_1`$, there is such a graph on $`\aleph_1`$ vertices with chromatic number $`\aleph_1`$ and a constant $`c>0`$ such that every finite set $`S`$ of vertices contains an independent set of size at least $`c\lvert S\rvert`$. The proof takes $`c=1/3`$.

**Lean excerpt**

```lean
theorem problem2_of_continuum_hypothesis (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ (V : Type) (G : SimpleGraph V), #V = ℵ_ 1 ∧
      (∃ C : Type, #C = ℵ_ 1 ∧ Nonempty (G.Coloring C)) ∧
      (∀ C : Type, Nonempty (G.Coloring C) → ℵ_ 1 ≤ #C) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ S : Finset V,
        ∃ T ⊆ S, G.IsIndepSet (T : Set V) ∧ c * S.card ≤ T.card
```

The continuum hypothesis is a hypothesis of the second theorem, not an axiom. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## What the definitions model

- Lengths are the elements of the well-order of type $`\omega_1`$, that is, the countable ordinals. Entries are the elements of the well-order whose order type is the initial ordinal of the continuum, with its least element in the role of $`0`$.
- A node is a length together with a total function on the lengths that takes the value $`0`$ from that length on. The order is extension of sequences.
- The written construction chooses an injection $`j_t`$ for each node $`t`$. Lean chooses a single injection of all nodes into the nonzero entries and uses its restriction for every $`t`$, which is one admissible choice.
- Chromatic number exactly $`\aleph_1`$ is stated as the two coloring conditions above, with color types in `Type`.

## Differences from the written proof

The two conclusions are the same as on the written page; some arguments are organized differently.

- The strict decrease of the sets of colors is iterated by one well-founded recursion along $`\omega_1`$. Each stage takes an upper bound of the earlier nodes, so limit stages are not treated separately.
- The bound on the number of sources does not count edges of a finite branching tree. Each source in $`S`$ is sent to the lexicographically least maximal element of $`S`$ above it. This map is injective and misses the lexicographically least maximal element.
- The graph on the maximal elements is two-colored by induction, adding the lexicographically largest vertex last, without passing through the statement that it is a forest.

## Not covered

- The opposite consistency direction ([iteration](iteration.md), [forcing proof](coloring.md)). Lean does not prove that the question is independent of ZFC.
- The [Baire tree refinement](baire.md), including the Burling property, and the [pseudotree obstruction](special.md).
- The other results of the package. The [countable coloring criterion](PROOF.md) and the finite [Hall-ratio separation](vector-hall.md) have external Lean proofs outside the shared package, listed on the [result page](README.md); they were not checked here.
- Priority of the construction, which the written page says has not been established.
- The graph of `exists_continuum_graph` has continuum many vertices. Without the continuum hypothesis it does not have the order the problem asks for.
