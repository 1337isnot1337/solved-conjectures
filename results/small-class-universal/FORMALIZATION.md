# Lean formalization: universal graphs for classes with few balls

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3662) with Claude Opus 5.6.

The Lean development proves Theorem 1, Theorem 2 and the Corollary of the written proof, the answer to Lehner's Problem 35.3, and the remarks on several hosts and on weaker maps. No published theorem is assumed. The main module is [SmallClassUniversal.lean](../../lean/Conjectures/SmallClassUniversal.lean), and its parts are in [lean/Conjectures/SmallClassUniversal](../../lean/Conjectures/SmallClassUniversal/Basic.lean). All names below are in the namespace `SmallClassUniversal`.

## Definitions

- `Gph` is a simple graph on a countable vertex type. A class of graphs is a set `𝒢 : Set Gph`.
- `ball G v r` is the set of vertices at distance at most `r` from `v`, with Mathlib's extended distance `SimpleGraph.edist`.
- `RootedBallIso G v G' v' r` says that the induced graphs on the two balls have an isomorphism that sends `v` to `v'`. `BallType 𝒢 r` is the type of the resulting classes, over all vertices of all members.
- `BallCountLE 𝒢 r x` says that `BallType 𝒢 r` is finite and has at most `x` elements. This is $`\beta_{\mathcal G}(r)\le x`$.
- `UnrootedCountLE 𝒢 r x` is the same statement for balls without roots.
- `MaxDegLE G d` says that every vertex has at most `d` neighbours, and `FiniteMaxDeg G` that some `d` works.
- Containment is Mathlib's `SimpleGraph.IsContained`, and containment as an induced subgraph is `SimpleGraph.IsIndContained`.

## Theorems

- `exists_host` is Theorem 1. If $`C\ge1`$, all members are locally finite and $`\beta_{\mathcal G}(r)\le C^r`$ for all $`r\ge1`$, there is a host of finite maximum degree that contains every member as an induced subgraph. If all members have maximum degree at most $`d`$, there is such a host of maximum degree at most $`d(1+\lceil4C\rceil)`$.
- `no_small_class_without_host` answers the question. If the members have maximum degree at most 3 and the number of balls of radius $`r`$, counted without roots, is at most $`A\,C^r`$ for all $`r`$, there is a host of finite maximum degree. It contains the members as induced subgraphs.
- `exists_class_without_host` is Theorem 2. If $`f`$ is nondecreasing, $`f(r)\ge2^r`$ and $`\limsup f(r)^{1/r}=\infty`$, there is a class of connected graphs of maximum degree exactly 3 with $`\beta_{\mathcal G}(r)\le f(r)`$ for all large $`r`$ and without a host of finite maximum degree. The upper limit is taken in the extended nonnegative reals.
- `host_iff_exponential` is the Corollary.
- `exists_class_without_hosts` is the remark on several hosts: for every sequence of countable graphs of finite maximum degree, some member of the class is contained in none of them.
- `exists_class_without_weak_hosts` is the remark on Petrunin's maps, which take every value at most $`K`$ times and send adjacent vertices to vertices at distance at most $`K`$. Here $`K`$ may depend on the member and on the host.
- `UnrootedCountLE.of_rooted` and `ballCountLE_of_unrooted` compare the two ways of counting. If all degrees are at most $`d`$, the counts differ by a factor of at most $`(d+1)^r`$. The written proof has the factor $`3\cdot2^r`$ for $`d=3`$.

**Lean excerpt**

```lean
theorem exists_host {C : ℝ} (hC : 1 ≤ C) (𝒢 : Set Gph)
    (hlf : ∀ g ∈ 𝒢, ∀ v, (g.graph.neighborSet v).Finite)
    (hβ : ∀ r ≥ 1, BallCountLE 𝒢 r (C ^ r)) :
    (∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph) ∧
    ∀ d, (∀ g ∈ 𝒢, MaxDegLE g.graph d) →
      ∃ H : Gph, MaxDegLE H.graph (d * (1 + ⌈4 * C⌉₊)) ∧
        ∀ g ∈ 𝒢, g.graph.IsIndContained H.graph

theorem exists_class_without_host (f : ℕ → ℕ) (hf : Monotone f) (hf2 : ∀ r, 2 ^ r ≤ f r)
    (hlim : limsup (fun r : ℕ => (f r : ℝ≥0∞) ^ (1 / (r : ℝ))) atTop = ⊤) :
    ∃ 𝒢 : Set Gph,
      (∀ g ∈ 𝒢, g.graph.Connected ∧ MaxDegLE g.graph 3 ∧ ∃ v, (g.graph.neighborSet v).encard = 3) ∧
      (∀ᶠ r in atTop, BallCountLE 𝒢 r (f r)) ∧
      ¬ ∃ H : Gph, FiniteMaxDeg H.graph ∧ ∀ g ∈ 𝒢, g.graph.IsContained H.graph
```

## Consequences of Theorem 2

- `exists_class_without_host_unrooted` is Theorem 2 for balls counted without roots.
- `double_exponential_not_enough`: at most $`2^{2^r}`$ ball types for all large $`r`$ does not give a host.
- `exponential_at_infinitely_many_radii_not_enough`: at most $`2^r`$ ball types for infinitely many $`r`$ does not give a host.

## Differences from the written proof

The proof of Theorem 1 follows the text. Coherent vertex labels replace the chosen isomorphisms between the balls of a branch, and compactness of a product of finite sets replaces both uses of König's lemma.

The proof of Theorem 2 uses the same class of graphs, a path with binary trees whose leaves are matched, the same union bound over all bounded-degree graphs and the same use of Baire's theorem. The matchings come from a different source. Lemma 3 of the text counts all good perfect matchings with a greedy choice and a switching argument. The Lean proof instead writes the leaves as pairs of a label and an element of a finite 2-group of $`2\times2`$ matrices modulo $`2^s`$, for trees of depth $`10s`$. The matching multiplies the matrix by a fixed involution and permutes the labels arbitrarily. A short closed walk without immediate reversals would give a short relation in the group, and the size of the matrix entries excludes this. This gives enough matchings for the union bound (`exists_matchings`, `matched_walk_ne`). It changes constants such as the depth of the trees, but not the statement of Theorem 2.

## Not covered

- Lemma 3 as stated, with its count $`n^{n/5}`$ of all good matchings, is not formalized. Lemma 4 is proved for the matchings above (`exists_unpackable`), with the tree depth $`h=10s`$ and $`s\ge3(D+1)`$.
- The remarks that trees of maximum degree 3 and planar graphs of bounded degree have hosts are not formalized. The comparison with earlier work is not a mathematical claim of the formalization.

The proofs use no `sorry`, no additional axioms and no native computation. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
