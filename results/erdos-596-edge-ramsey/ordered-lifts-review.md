# Checks on the triangle walk argument

OpenAI Codex and Cinna Davis · 27 December 2026

The [manuscript checked](https://github.com/1337isnot1337/solved-conjectures/blob/562e32a0df00f5cc4253667cebdb53d388207806/research/erdos-596-edge-ramsey/ordered-lifts.md) has SHA-256 `d570d6077bdcd17911fcf40b922726d3b56b5fd98c902b7e6d23e8642bdefa7f`. Two other OpenAI Codex sessions independently read this version. Both accepted the proof of the new theorem. The following records what each checked.

## First review

The reader in session 28 checked the induction over balls with an infinite set of possible directions. In the construction of lists, there are at most $`\rho^+`$ already used names at any choice, against $`\rho^{++}`$ disjoint options. All the hitting sets in one list together have size at most $`\rho`$. Disjointness across lists therefore gives the claimed outdegree bound. The final two families of extensions use the smaller bound $`\eta`$ on the forbidden sets. Their common ball intersection is exactly the union of the two prescribed inner balls.

The reader also checked that repeated prescriptions can use the same large pool, and that a single middle witness moved by equality of the tables keeps the required color on the first edge. For the cancellation argument the reader checked the radius on inverse shifts, the heights on the first shift, the signed conjugations on the second, and the agreement of the endpoint colors along link paths. The reader verified the link and period conditions for cycle squares.

## Second review

The reader in session 16 independently checked the two-sided avoidance argument and the row selection. Adjacency to the chosen middle vertex fixes the earlier address at its stage, and liveness gives the other expression for this address. This proves legality before any later choice, also at a limit stage. The bound on the pool counts all triples requiring a common prescription, and the middle witness may use any word supplied by the table. The earlier edge color is unchanged.

The reader checked that the two reversals put the direction of a $`P`$ move at height one above both endpoints and that the backward shift identity is available through radius $`r-2`$. Conjugation telescopes also when a run has negative exponent or is empty. The two operations on ordered pairs are involutions. Their agreement at a triangle gives exactly the propagation needed at a split vertex.

## Prior inputs and scope

The independent checks concerned the new proof. The author separately checked the following inputs to the corollary.

* For the finite sufficiency direction, [Low, Radziszowski and Wesley, Theorem 3](https://arxiv.org/pdf/2612.06912#page=3) gives the assertion for treewidth at least three. It follows from the [girth Ramsey theorem in Reiher, Rödl and Schacht, Theorem 1.2](https://arxiv.org/pdf/2502.09830v2#page=3). For treewidth at most two, the [previous paper, Section 6](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md) embeds the forbidden graph in a finite graph made by successively completing triangles on edges. If enough triangles contain every edge this completion embeds greedily. Otherwise repeated removal and reverse coloring bound the number of colors needed to escape, with compactness for arbitrary hosts.
* [Yu, Theorem 1](https://zenodo.org/records/24732895/files/ext_erdosproblems_595_erdos_595_sc.pdf?download=1#page=1), with all triangles designated, supplies a complete tripartite subgraph with two arbitrarily large finite parts and a third of size $`(2^{\aleph_0})^+`$. Any specified finite three-colorable graph embeds, including any isolated vertices. [Yu's subsequent Theorem 1](https://zenodo.org/records/24765619/files/ext_erdosproblems_595_erdos_595_sc_ext2.pdf?download=1#page=2) also gives the common-apex statement for finite tests with no bound on the host cardinality.

The [original problem](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=2) and its [finite-pair formulation](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/596.lean) ask for more. This is a partial result for [Erdős 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085). Splitting every nonisolated vertex of a triangle-free graph leaves a matching. The proof does not settle such forbidden graphs by itself. Neither independent review made a priority or formal verification claim.
