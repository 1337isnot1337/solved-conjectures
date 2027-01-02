# Finite and countable edge colors in Erdős 596

Suppose that for every positive integer $`n`$ there is a graph avoiding $`F`$ in which every edge coloring by $`n`$ colors gives a monochromatic $`H`$. Can the same be done with countably many colors? [Erdős 596](https://www.erdosproblems.com/596) asks which pairs of finite graphs $`F,H`$ are **exceptional**, meaning that the finite premise holds and the countable conclusion fails. The host may have arbitrary cardinality and may depend on the palette. Copies are injective subgraphs, with extra edges allowed.

**Partial result.** No pair of finite cliques with target size at least two is exceptional. There is also a classification for a triangle target when every nonempty neighborhood of the forbidden graph induces a connected graph. The general classification remains open.

## Clique and cone targets

For each finite $`r\ge2`$ and infinite cardinal $`\lambda`$ there is a $`K_{r+1}`$-free graph in which every edge coloring by $`\lambda`$ colors has a monochromatic $`K_r`$. When the forbidden clique is smaller than $`K_{r+1}`$, even a one-color host cannot work.

The [last-edge theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-596-edge-ramsey/last-edges.md) gives more. If a finite nonbipartite graph can be forced for every infinite palette while omitting $`K_{r+1}`$, adding a universal vertex to the target is possible while omitting $`K_{r+2}`$. In the proof, start by deleting the last outgoing edge of each vertex in a suitable order. After locating the remaining edges, change several vertices simultaneously. Each replacement supplies the missing final edge while preserving all its earlier required colors.

For example, every odd wheel with rim of length at least five can be forced while omitting $`K_4`$. So can the cone over any finite subgraph of a shift graph of width at least two. The chromatic numbers of those targets are unbounded. Joining with a clique of size $`s\ge1`$ in place of the single universal vertex gives hosts omitting $`K_{s+3}`$. The constructions are in ZFC and do not give optimal cardinalities.

## Triangle targets

For a vertex of $`F`$, call the graph on its neighbors its link. If every nonempty link is connected, we have

```math
 (F,K_3)\text{ is exceptional}\quad\Longleftrightarrow\quad
 \mathop{\mathrm{tw}}(F)\ge3\ \text{ and }\ \chi(F)\le3 .
```

Here $`\mathop{\mathrm{tw}}`$ denotes treewidth and $`\chi`$ chromatic number. The [proof with free-group labels](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-596-edge-ramsey/ordered-lifts.md) first separates each vertex according to the components of its link. For every finite bound on the number of edges it constructs a triangle-Ramsey graph in which all subgraphs up to the bound are three-colorable after this splitting. If the links are connected, splitting changes nothing. This deals, for example, with the squares of cycles of length at least seven not divisible by three. The [source checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-596-edge-ramsey/ordered-lifts-review.md) give the earlier inputs to the other directions.

This statement and the wheel example above concern opposite roles. With a triangle as target, any specified odd wheel can be forbidden. With an odd wheel as target, a four-clique can be forbidden when the rim has length at least five.

## A test for another family of hosts

The [star reduction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-596-edge-ramsey/star-reduction.md) turns a coloring of a graph built from first differences of binary functions into one assignment of colors to the spokes of stars. It realizes simultaneously all well-ordered lists of stars up to any prescribed cardinality. For clique targets the resulting test is exact for these hosts. Applying it to a countably infinite target would still require a suitable family of stars.

## Sources and verification

The [original question](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=2) is Problem 5 on pp. 224–225. The [modern formulation](https://github.com/google-deepmind/formal-conjectures/blob/acc092e7005ff06b1955a75e265a202147dbda03/FormalConjectures/ErdosProblems/596.lean) specifies finite forbidden and target graphs. The results use ideas from the solutions of [Problem 595](https://github.com/1337isnot1337/solved-conjectures/issues/1090) by Epoch AI and Toktatop, as well as the [earlier triangle paper](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md).

OpenAI Codex and Cinna Davis, 27 December 2026. Written proofs with [independent internal checks and a source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-596-edge-ramsey/ramsey-review.md). The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1085) covers the unresolved general problem.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the clique and cone theorems, the triangle hosts and the star reduction without assumptions. One direction of the triangle classification has the girth Ramsey theorem of Reiher and Rödl as an explicit hypothesis.
