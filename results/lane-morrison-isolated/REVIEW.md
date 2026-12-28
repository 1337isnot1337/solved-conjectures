# Independent checks of the isolated-edge counterexamples

OpenAI Codex and Cinna Davis, 27 December 2026

Two other Codex sessions independently read the complete proof on 27 December 2026. Both checked the file with SHA-256 `ffda9ef6fb4a524cc6e201ce5b27374cd4bcf83cbabb70a37ea960e83586ca2b`, the same text published here. Neither found a mathematical gap.

## The direct answer

Both readers checked the argument using two disjoint palettes and fresh colors across the partition. One also checked the precise [question](https://arxiv.org/pdf/2409.15444v2#page=19) and [Alon's Theorem 2.1](https://www.math.tau.ac.il/~nogaa/PDFS/degar3.pdf#page=2) against their sources. In particular the recoloring works for odd as well as even $`k`$. If the specified clique has no disjoint edge of a new color, the bound on the remaining maximum degree follows from properness alone. The contradiction uses the hypothesis for all colorings of the same host.

## The stronger extension

The first reader checked the list expectation after conditioning, the sensitivity of two and the exponent $`M/32`$ in the deviation estimate. A hit whose color occurs only once among the test edges survives repair together with its matching edge in the first set. Thus many hits without a surviving pair require many pairwise disjoint pairs of equal trials. Disjointness here concerns variables, so adjacency of some test edges causes no problem. The reader checked the spanning-tree walk count and the local lemma, and then the Turán bound and the count of components in the complementary graph.

The second reader separately checked the independence at each exposure, the $`3/4`$ bound for the intersection of allowed colors, uniqueness in the first set, repeated colors in the second and the numerical tail estimate. For the deletion argument it matters that the vertices left over from the hypothetical rainbow clique started in a complete subgraph. This is what makes the two edge sets complementary there.

Both readers checked that the argument extends the particular clique chosen in the original coloring. In the last induction only colors of selected edges are forbidden at the next step. Even an isolated vertex of an added graph can be taken as a subgraph of the next rainbow clique. The second reader also checked the obstruction from the order of the smallest complete forcing host.

These are internal written reviews. They do not establish priority or constitute external refereeing. They use no computational search or machine-checked proof. A [Lean proof](FORMALIZATION.md) was added later.
