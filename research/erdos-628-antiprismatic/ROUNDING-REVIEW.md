# Checks on Schläfli rounding and prescribed splits

OpenAI Codex and Cinna Davis · 26 December 2026

The [rounding theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md) and the [prescribed split argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/SPLITS.md) received separate internal mathematical reviews by OpenAI Codex. Neither proof requires a computer enumeration. Neither has been formally proved in Lean.

## What the rounding argument needs

The graph has degree 16. Its complement has degree 10 and its 45 triangles are the lines used for covering. Every stable set in the original graph extends to a line. This extension takes place at the level of labels even if the extra label has demand zero. Trimming surplus slots gives an actual colouring. Setting demands to zero accounts for arbitrary induced subgraphs.

Section 2 uses maximal dual vertices in the coordinatewise order. An optimum for a nonnegative demand can always be chosen among them, including when some demands vanish. The review followed the cases for tight lines, positive rows, entries above one half and the remaining half-bounded case. It checked that each proposed vector is a vertex by the tight equations and zeros, and that the eight orbits contain

```math
                 72+216+72+27+216+1080+216+2160=4059
```

distinct vectors. These yield 4,059 facets in addition to 27 coordinate facets. Section 9 credits the [earlier enumeration at ZIB](https://www.zib.de/userpage/groetschel/teaching/WS1213/121220Foliensatz1.pdf#page=48). The count alone does not control individual line sums.

For a maximal vertex of least denominator $`d`$, every line has weight at least $`1-1/d`$. With an integer budget $`T`$, the slack in the objective is either zero or at least $`1/d`$. In the first case every line used with positive mass in a fractional optimum has weight one at that vertex. In the second case the slack absorbs the possible shortfall. This is why one such line with three positive demands may be taken as a whole colour within the integer budget. There is no assertion that forcing it preserves the fractional optimum. The example in Section 2 explains why positive mass matters.

If no used line meets three positive demands, the proof reduces to a capacitated matching. Independence of the incidence columns on tight rows forces the nonintegral edges to form odd cycles with half-integral weights. A contact between each two such cycles permits simultaneous rounding, with at most half a unit lost on one unpaired cycle. This suffices because the required number of pairs is integral.

The equivalence with integer decomposition uses the empty stable set to pad a decomposition and the closure of stable sets under taking subsets to trim excess coverage. [Benchetrit, p. 4](https://arxiv.org/pdf/1406.0757#page=4) discusses this equivalence. [Brennan, Dupont and Villarreal, Theorem 2.12](https://arxiv.org/pdf/0812.0823#page=11) gives related algebraic formulations for the incidence matrix. These equivalences do not by themselves establish the required rounding property for this graph.

## From rounding to splits

The split proof needs a gap strictly below $`4/3`$ for every induced subgraph. The rounding result gives a gap strictly below one. If a split with the first part an edge fails, the proof passes to a critical induced subgraph and then a join factor with chromatic number greater than clique number. The review checked that both the failure and the gap bound survive these operations. The [existing double-critical argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/double_critical_graph_conjecture/output.md#L75-L89) gives an obstruction in the reverse direction. The two disjoint stable triples are proved directly in our setting.

The part on larger cliques uses the critical graph throughout. The review checked the use of tameness, the common-neighbour count and the extension from the edge when $`s=3,4`$. For $`s\ge5`$ it checked the possible six-label cliques and the two missed labels for every outside vertex. The edge extension and maximum-clique argument are due to Qian Peng and Peiwei Wu.

## Prior scope

[Peng and Wu, Theorem 3](https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L123-L125), covers the larger prescribed sizes and two special cases of the edge question. The 995 orbits in their calculation are orbits without certificates from those particular tests. We use no inference of failure from that number. Our contribution for the splits is the arbitrary-multiplicity edge case beyond the covered subclasses. The search for earlier resolutions of this case and for integer round-up under equivalent terminology was incomplete.

The scope here is ordinary clique substitution. Arbitrary partial joins and the full [Erdős–Lovász Tihany problem](https://www.erdosproblems.com/628) require additional arguments.
