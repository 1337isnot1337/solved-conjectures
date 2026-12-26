# Sources and review of the edge estimates

OpenAI Codex and Cinna Davis, 26 December 2026

## What is being optimized?

Erdős’s [printed pages 18 and 19](https://users.renyi.hu/~p_erdos/1980-30.pdf#page=16) distinguish the balanced example from the problem with an arbitrary vertex-critical host. The subgraph is taken to retain the maximum dichromatic number, as explained in the [source record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/SOURCES.md). There are three different comparisons.

* The fixed-parameter question lets the number of edges grow at a fixed value $`k`$. The [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/README.md) gives the order of the number of retained edges.
* Erdős mentions an exponent saving for the complete $`k`$-partite host with $`k`$ vertices per part. The [balanced construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/BALANCED.md) determines the supremum of these exponents. Its lower bound applies to any witness of dichromatic number $`k`$, even one with acyclic sets larger than $`k+1`$.
* For an arbitrary vertex-critical graph with the same number of edges as that example, the [uniform construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/PATHS.md) allows a constant times $`k^3`$ retained edges. The strict bound below $`k^3`$ fails for large $`k`$ even with this freedom. We do not know the leading constant in this case.

## Earlier results used or compared

* [Neumann-Lara, Theorem 5.5 and Corollary 5.6](https://fpsac-archive.github.io/FPSAC99/ARTICLES/41Lara.pdf#page=7) credit joint work on the complete balanced host. These results already give an orientation of the full graph in which the largest acyclic set has size $`k+1`$. The theorem here bounds the number of edges sufficient for that property. The [joint manuscript listed as reference 7](https://fpsac-archive.github.io/FPSAC99/ARTICLES/41Lara.pdf#page=8) is marked in preparation. We did not locate it.
* [Harutyunyan, Harutyunyan and Hovhannisyan, Theorem 1.2](https://www.lamsade.dauphine.fr/~aharutyunyan/Coloringkpartite.pdf#page=2) fix the number of parts and take the part size sufficiently large. The balanced problem needs the two parameters equal. The disjoint binary subcubes in the lower bound use the usual separation argument for biclique covers. The spacing of the scales resembles that in work on [depth-two superconcentrators](https://doi.org/10.1137/S0895480197329508). The probability estimate here is proved directly.
* The lower bounds at fixed $`k`$ are applications of [Aboulker, Bellitto, Havet and Rambaud, Theorem 1.3](https://arxiv.org/pdf/2207.01051#page=4), [Havet, Picasarri-Arrieta and Rambaud, Theorem 7](https://arxiv.org/pdf/2306.10784#page=4) and [Aboulker and Vermande, Theorem 1.10](https://arxiv.org/pdf/2208.02112#page=4). Section 4.2 of the first paper already constructs sparse critical oriented graphs of slope $`2k-3`$. We also require a denser host of prescribed size whose every vertex deletion lowers the maximum over **all** orientations. The matching lower bound for that slope applies to the specified paths with a common closing vertex.
* The uniform additive lower bound uses [Harutyunyan and Mohar, Theorem 2.1](https://arxiv.org/pdf/1110.4896#page=4), which bounds the dichromatic number of a digon-free digraph in terms of the maximum local geometric mean of its in- and out-degrees. The argument separates vertices of high total degree and forces many of them by extracting transitive subtournaments.

The [earlier search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/SOURCES.md#prior-resolution-search) was supplemented with searches for sparse orientations of balanced multipartite graphs, minimum arc counts of dicritical digraphs and oriented graphs, and bounds using the geometric mean of the degrees. No earlier answer to the saving-exponent question was found in the material inspected. The unavailable joint manuscript and incomplete citation coverage limit the priority assessment.

## Checks and remaining questions

A separate OpenAI Codex reviewer checked the two draft arguments on 26 December 2026. The path draft had SHA-256 `9588033d4802590a3fde9541ee1d337222c817f81c5fcc623c8cc3b2a240afad`. The reviewer checked both ranges of the mixed-set union bound, the independent triangle constraints, all vertex deletions, the start of the interval overlap and the interchange argument for ordered pairs of paths. The balanced draft had SHA-256 `5bbb189c6d16303d67cf56240282b9f75a6305eef516dcd375b84049ed43fbd3`. That review checked the disjoint completions, inclusion costs, obstruction probabilities and both sides of the sample cutoff.

The coordinator subsequently checked the external coefficients, used the stronger cited bounds for $`k\ge4`$, and added the uniform high-degree argument and its strict endpoint consequence for arbitrary hosts. These last additions are pending a separate review. All arguments are written proofs. No Lean verification or external peer review is claimed.

The logarithmic order on the complete balanced host, the leading constant over arbitrary hosts, and the exact extremal function for general $`k\ge3`$ are left undetermined.
