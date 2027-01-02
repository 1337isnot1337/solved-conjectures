# Lean formalization of the Erdős 596 results

The module [Erdos596EdgeRamsey](../../lean/Conjectures/Erdos596EdgeRamsey.lean) formalizes the theorems of [the last-edge proof](last-edges.md), [the proof with split links](ordered-lifts.md) and [the star reduction](star-reduction.md). Everything is proved from Mathlib except one direction of the classification for triangle targets. That direction has the girth Ramsey theorem of Reiher and Rödl as an explicit hypothesis, as explained below.

The names below are in the namespace `Erdos596EdgeRamsey`.

## Definitions

* `Arrows G H L` says that every coloring of the edges of $`G`$ with the palette $`L`$ is constant on the edges of some copy of $`H`$. Copies are Mathlib's `SimpleGraph.Copy`, injective homomorphisms, so extra edges are allowed.
* `FinitePremise F H` asks for an $`F`$-free graph that arrows $`H`$ for each number $`n\ge1`$ of colors, and `CountableConclusion F H` for one that does so for countably many colors. `Exceptional F H` means that the first holds and the second fails. The vertices of a host form a type in an arbitrary fixed universe.
* `ForcedWithoutClique H r` says that for every infinite palette there is a $`K_r`$-free graph that arrows $`H`$.
* `shiftGraph t L` is the shift graph on the increasing $`t`$-tuples of a linear order, `cone X` is the cone over $`X`$, and `joinClique X s` is the join of $`X`$ with $`K_s`$.
* `link F x` is the graph induced on the neighbors of $`x`$. `splitGraph F` has one vertex for each vertex of $`F`$ and component of its link, and it keeps the isolated vertices. The links are connected or empty exactly when all of them are `Preconnected`. By `splitGraph_matching` the split graph of a triangle-free graph is a matching.
* Treewidth is the function `treewidth` of the existing module `NearestNeighbourProducts.Treewidth`. It takes the value zero on the graph without vertices.

## Clique and cone targets

* `last_forward_edges` is the theorem of Section 1 of the last-edge proof. Let $`\lambda`$ be the cardinality of the infinite palette. If for every coloring of a nonempty well-ordered graph $`T`$ with $`\lambda^{(2^\lambda)^+}`$ colors the finite graph $`H`$ without its last forward edges maps to $`T`$ as prescribed, then some well-ordered graph $`G`$ arrows $`H`$. The earlier neighbors of each vertex of $`G`$ map to $`T`$ with forward edges going to forward edges, and $`G`$ has no $`K_{r+2}`$ if $`T`$ has no $`K_{r+1}`$.
* `forced_cone`: if a finite nonbipartite $`X`$ can be forced for every infinite palette without $`K_{r+1}`$, then the cone over $`X`$ can be forced without $`K_{r+2}`$. By iteration, `forced_join_of_not_bipartite` forces the join of $`X`$ and $`K_s`$ without $`K_{r+s+1}`$.
* `forced_of_shift_pattern` is the theorem that starts from shifts of width $`t\ge2`$. Its hosts have no $`K_4`$, and the earlier neighborhoods have no odd closed walk shorter than $`2t+1`$.
* `shift_odd_walk`, `cycle_contained_shift` and `exists_shift_not_colorable` are the facts on shift graphs: no odd closed walk shorter than $`2t+1`$, a copy of $`C_{2t+1}`$ for $`t\ge2`$, and unbounded chromatic number for each width.
* `forced_join_shift`: for $`s\ge1`$ and a finite subgraph $`X`$ of a shift graph of width at least two, the join of $`X`$ and $`K_s`$ can be forced without $`K_{s+3}`$. Special cases are `forced_join_cycle` and, for odd wheels with a rim of length at least five, `forced_odd_wheel`. By `forced_join_large_chromatic` the chromatic numbers of these targets are unbounded for fixed $`s`$.
* `forced_clique`: for $`r\ge2`$ the clique $`K_r`$ can be forced for every infinite palette without $`K_{r+1}`$.
* `clique_pair_decided` and `clique_pair_not_exceptional`: for a target $`K_r`$ with $`r\ge2`$ and a forbidden $`K_m`$ there is no host even for one color if $`m\le r`$, and there is a host for every infinite palette if $`m\gt r`$. So the pair is not exceptional.
* `join_shift_decides` is the same statement for the join targets with $`X`$ having an edge. The bound is $`m\le s+2`$ against $`m\ge s+3`$.

The Erdős–Rado theorem for pairs is proved in the module in the form needed here, see `erdosRado_pairs` and `exists_homogeneous`.

## Triangle targets

* `window_lemma` is the window lemma. Windows are injections of the ball of radius $`r`$ in a free group, and an arc in the direction $`a`$ requires that the two windows fit together to an injection. For every set of directions, every palette and every $`r`$ there is a set of names such that each coloring of the windows has a window with an outgoing neighbor of its own color in every direction. The induction uses windows defined by recursion on the radius. `toBall_arc` turns them into injections of the ball.
* `exists_lift` is the lift of Section 3, with a direction assigned to each pair of indices.
* `exists_split_host_subgraph` is the main theorem. For every infinite palette and every natural number $`m`$ there is a graph that arrows the triangle such that each of its subgraphs with at most $`m`$ edges has a three-colorable split graph. `exists_split_host` is the version for all graphs contained in the host.
* `exists_host_avoiding`: if $`F`$ is finite, its nonempty links are connected and $`\chi(F)\gt3`$, then for every infinite palette there is an $`F`$-free graph that arrows the triangle. Examples are `exists_host_without_cycleSquare`, for squares of cycles of length $`n\ge7`$ with $`3\nmid n`$, and `exists_host_without_odd_wheel`, for all odd wheels.
* `contains_of_arrows_triangle`: a graph that arrows the triangle for countably many colors contains every finite three-colorable graph. This fact is quoted from Yu in the written proof and is proved here.
* `countable_criterion`: for finite $`F`$ with connected nonempty links, the countable conclusion for the triangle holds exactly when $`\chi(F)\gt3`$.
* `exists_coloring_of_treewidth_two` and `treewidth_two_not_premise`: if $`F`$ is finite of treewidth at most two, then every $`F`$-free graph has an edge coloring with $`|V(F)|+1`$ colors and no monochromatic triangle. So the finite premise fails for $`F`$ and the triangle.

### The hypothesis on finitely many colors

`exceptional_triangle_iff` is the corollary on exceptional pairs.

**Lean excerpt**

```lean
theorem exceptional_triangle_iff (girth : GirthRamseyTheorem) {W : Type v} [Finite W]
    {F : SimpleGraph W} (hlink : ∀ x, (link F x).Preconnected) :
    Exceptional.{u} F (⊤ : SimpleGraph (Fin 3)) ↔ 3 ≤ treewidth F ∧ F.Colorable 3
```

`GirthRamseyTheorem` is the statement of the girth Ramsey theorem for finite graphs and finitely many colors, in the form of [Definition 1.1 and Theorem 1.2 of Reiher, Rödl and Schacht](https://arxiv.org/abs/2502.09830). It is not proved here. It enters only through `premise_of_treewidth_three`, the implication from treewidth at least three to the finite premise. `finite_criterion`, the equivalence between the finite premise and treewidth at least three for every finite $`F`$, depends on it too. The other implications do not. In particular `treewidth_of_exceptional` gives the lower bound on the treewidth, and `not_exceptional_of_not_colorable` shows without the hypothesis that exceptional pairs of this kind have $`\chi(F)\le3`$.

## The star reduction

Stars are given by functions `z : E → P` for the centers and `S : E → Set P` for the spokes, with no center among its own spokes and every point of $`P`$ a center.

* `star_host` gives one graph with all the properties in the theorem and in Section 5. Every edge coloring gives spoke colors such that the graph of every well-ordered list of at most $`\theta`$ stars is an induced subgraph with the colors of the list (`RealizesLists`). For all spoke colors there is an edge coloring such that every clique is the colored graph of a well-ordered list (`CliquesAreLists`). If no spoke set contains a $`K_s`$ of the graph $`D`$, the host has no $`K_{s+1}`$. If the cliques of $`D`$ in the spoke sets are countable, so are those of the host. A nonempty finite graph $`F`$ is contained in the host exactly when it is contained in the graph of some binary tree with $`|V(F)|`$ leaves (`StarTree`). Here $`\theta`$ can be any cardinal.
* `star_clique_test` is the exact test (1) for a clique with $`r\le\theta`$ vertices as the target, where $`r`$ can be infinite.
* `exists_blowup` realizes the blowups of the lists with independent sets of at most $`\theta`$ vertices, for infinite $`\theta`$.
* `star_host_of_tests` is the sufficient test for a host that avoids a finite graph and arrows a target contained in finite lists.

## Differences from the written proofs

The cancellation in Section 4 of the proof with split links is done with shortest paths and windows of a larger radius, not with a spanning forest and its fundamental cycles. The coordinates of the binary functions in the star reduction are pairs of an ordinal and a star in lexicographic order, and the second entry is the label.

The module does not contain the remark on the numbers of edges and triangles and the cycle space of the square of a cycle. It also does not address the general classification in Problem 596, which remains open.

## Sources

The main file is [Erdos596EdgeRamsey.lean](../../lean/Conjectures/Erdos596EdgeRamsey.lean). It imports the parts [Targets](../../lean/Conjectures/Erdos596EdgeRamsey/Targets.lean), [Triangle](../../lean/Conjectures/Erdos596EdgeRamsey/Triangle.lean), [BallWindows](../../lean/Conjectures/Erdos596EdgeRamsey/BallWindows.lean) and [Stars](../../lean/Conjectures/Erdos596EdgeRamsey/Stars.lean) and the files on which they depend. The proofs use no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.
