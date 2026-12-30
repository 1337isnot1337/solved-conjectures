# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3899) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the proof.

The three theorems of the [written proof](PROOF.md) are proved in Lean 4 without extra hypotheses. The final statements are in [OrderedStarCliques.lean](../../lean/Conjectures/OrderedStarCliques.lean) and the modules it imports. All names below are in the namespace `OrderedStarCliques`.

## Definitions

* Layers are a family `G : ι → SimpleGraph V` over a finite type `ι` of $`s`$ colors. `totalEdges G` is the sum of the edge numbers.
* `HasOrderedPattern q G`: there are distinct vertices $`w_1,\ldots,w_{q+1}`$ and distinct colors $`c_1,\ldots,c_q`$ such that $`w_iw_j`$ is an edge of layer $`c_i`$ whenever $`i\lt j`$.
* `HasStarColoredClique q G`: some set of $`q+1`$ vertices has a coloring of its pairs, each by a layer containing the pair, that uses exactly $`q`$ colors and in which the pairs of each color share a vertex.
* The Turán graph and $`t(n,q)`$ are Mathlib's `SimpleGraph.turanGraph` and `SimpleGraph.turanNumber`.
* `ContainsFP t H`: the triple system `H` contains $`F_{P,t}`$. `PAdmissible s q H`: `H` consists of triples, has no $`F_{P,q+1}`$ and has at most $`s`$ pairwise disjoint triples.

## Theorem 1

* `ordered_star_bound`: let $`1\le q\le s`$. Without the ordered pattern the layers have at most $`s\,t(n,q)`$ edges in total. Equality holds if and only if all layers are one graph isomorphic to the Turán graph.
* `star_clique_max` and `star_clique_equality`: the maximum $`s\,t(n,q)`$, for every $`n`$, and the same equality case when star-colored cliques are forbidden. The upper bound is Conjecture 7.1 of Chen, Liu, Qi and Yang with $`q=r-1`$.
* `star_colored_not_ordered`: the example on four vertices, with $`q=3`$, has a star-colored clique and no ordered pattern.

## Theorem 2

`near_extremal` states the asymptotic result with explicit quantifiers. Let $`2\le q\le s`$. For every $`\varepsilon\gt0`$ there are $`\delta\gt0`$ and $`n_0`$ such that every system on $`n\ge n_0`$ vertices without the ordered pattern and with at least $`s\,t(n,q)-\delta n^2`$ edges differs in at most $`\varepsilon n^2`$ edges, summed over the layers, from a model system.

A model `modelSys p I` is given by a partition `p` into $`h`$ parts and a set `I` of layers. The layers in `I` are complete multipartite with these parts, and the other layers are complete graphs. In the theorem the parts differ in size by at most one and $`1\le h\le q`$. If $`s=q`$, then `I` has $`h`$ members. If $`s\gt q`$, then $`h=q`$ and `I` contains all layers.

`modelSys_free` shows that these models have no ordered pattern. `modelSys_total` shows that their edge number differs from $`s\,t(n,q)`$ by at most $`s(n+q)`$.

## Theorem 3

`triple_theorem` covers all fixed $`q\ge2`$ and $`s`$, which includes the written range $`q\ge3`$, $`s\ge1`$. There is $`n_0`$ such that on every set of $`n\ge n_0`$ vertices the largest number of triples in a system with `PAdmissible s q` is `tripleMax s q n`, that is
```math
\begin{cases}
\binom n3-\binom{n-s}3 & s\lt q,
\\ \binom n3-\binom{n-q+1}3 & s=q,
\\ s\,t(n-s,q)+c(s,q) & s\gt q.
\end{cases}
```
The systems of this size are exactly those satisfying `IsExtremal`:

* for $`s\lt q`$, all triples meeting a set of $`s`$ vertices, and for $`s=q`$ all triples meeting a set of $`q-1`$ vertices (`coverSys`);
* for $`s\gt q`$, a set $`A`$ of $`s`$ vertices carrying a largest $`F_{P,q}`$-free system, together with all triples that have one vertex in $`A`$ and the other two in different parts of a balanced partition of the remaining vertices into $`q`$ parts (`bigSys`).

The constant $`c(s,q)`$ is `cMax s q`, the largest number of triples in an $`F_{P,q}`$-free system on $`s`$ vertices, with no matching condition. `cMax_eq_natDegree` proves, for $`q\ge2`$, that it is the degree of the inclusion-exclusion polynomial of the written proof (`copyPoly`). `cMax_eq_choose` proves $`c(s,q)=\binom s3`$ for $`s\lt2q-1`$.

## Limits

The values of $`\delta`$ and $`n_0`$ are not explicit, as in the written proof. The comparisons with bounds in the literature are not formalized. The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` only.
