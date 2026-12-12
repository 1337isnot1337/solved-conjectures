# Sources and review for the maximum-set lower bound

## Statement match

[Bollobás–Erdős–Tuza as stated by Alon, Conjecture 1.2, version 2](https://arxiv.org/pdf/2103.05998v2#page=2) asks for $h(G)=o(n)$ at every fixed positive lower bound on $\alpha(G)/n$. The same formulation appears in [Alon–Friedgut–Kalai–Kindler, Conjecture 4.1, version 2](https://arxiv.org/pdf/2208.06858v2#page=13) and [Cooper–Hollars, Conjecture 1.2](https://arxiv.org/pdf/2607.15486v1#page=2). For graphs with $\alpha(G)>0$, the condition $h(G)>k$ means that every $k$-vertex deletion preserves $\alpha(G)$. This is $(k,0)$-stability in the terminology of [Dong and Wu](https://arxiv.org/pdf/2102.13306v3#page=2).

[Alon, Theorem 1.3](https://arxiv.org/pdf/2103.05998v2#page=2) exhibits graphs on $2j(2j-1)$ vertices with independence number $j^2$ and hitting number $j+1$. The [amplification theorem](logarithms.md) raises the lower bound to order at least $n/(\log n)^{75}$ at every fixed independence ratio below $1/2$, using Theorem 1.4 of the same paper for the initial blocks. No polynomial saving in an upper bound is possible. The little-oh conjecture remains open.

* [Erdős #611](https://www.erdosproblems.com/611) concerns inclusion-maximal sets. Even a very large transversal number for that family gives no comparable lower bound for its subfamily of maximum sets.
* The [random-sampling paper in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/d58b2b51b476eb7950f943cad9083683e5a2cc81/research/afkk-random-induced-subgraphs/proof.md) supplies the idea of paying for a selected copy through full specification by a collection of cliques. In that construction every optimum needs the full old optimum in all but at most one old copy. Taking transversals in two prescribed copies gives a new transversal of at most twice the previous size. The random resilience therefore need not transfer to the deterministic problem by using that family directly.
* The [one-way implication of Kravatskiy](https://github.com/alexlegeartis/OpenSmallProblems/tree/04b0fcaaaf8df58b7f99ba20bf02d9da377cfbf0/results/graph-theory/random-half-implies-small-transversal) uses a sampling-gap hypothesis. It does not prove the needed hypothesis. The present lower bounds use no such hypothesis.

## Bounded search

On 11–12 December 2026 I searched by the three authors, Alon, the arXiv identifiers, maximum clique and stable-set transversals, independent-set blockers and deletion stability. I used both project catalogues and issue and pull-request history, including comments and coordination. The existing maximal-set work and the sampling result have the different scopes above. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1631) records the original screen. I repeated the project and mathematical comparison before submitting the partial result.

I checked the preprints and revisions, the author's paper list, recent arXiv entries, nine Semantic Scholar citing records for Alon and six for the four-author paper, and OpenAlex lists including those papers. These lists overlap. Relevant hits include [induced biclique exclusions](https://arxiv.org/abs/2405.18264), [geometric and separator conditions](https://arxiv.org/abs/2404.10379), [bounded induced matchings](https://arxiv.org/abs/2403.19737), and [the characterization of tight stable graphs](https://arxiv.org/abs/2608.17945). The last concerns equality in a stability upper bound. [Bai–Chang–Yan](https://arxiv.org/abs/2608.18963) is withdrawn and is not used here.

I also checked title, identifier or topic matches in Crossref, DataCite including the listed deposit services, Omega, Principia, Lee Marshall's releases and paths, formal-conjectures, Mathlib, personal proof repositories, Open Math Agents, prize submissions, the OpenAI index, Palomar, Hexagon, the other project-listed proof catalogues, Erdős pages and forum search, Wikipedia and indexed web and social results. I found no earlier proof of this exponent range or the full conjecture. This is a bounded negative finding. Some endpoints were rate limited, notably a repeat OpenAlex query. Metadata searches can miss a result stated as a consequence inside another paper.

## Mathematical self-review, 12 December 2026

The following self-review concerns the original three-layer construction and its iteration. See also the [shared partition review](progress.md) and the [network and amplification review](network-review.md).

1. **An incomplete certificate could try to claim a reward.** The number of active slots is exactly one more than the ordinary number, and the modes are completely joined. An incomplete active certificate earns no extra vertex. If any ordinary units are cancelled the path rule deducts the requisite number even from an incomplete active choice. The count also works when all ordinary units are cancelled.
2. **Two groups could charge the same unit.** The first-symbol edges prohibit this within the first layer. A full upper group forces all its list slots to be present. Pairwise bit agreement makes the lists identical among full groups of that layer, and distinct valid indices then give distinct targets. For a full first group the lower and upper endpoints of its gap have to be consecutive in any full second group's list. These endpoints straddle the target strictly. Inactive and partially used groups play no role in this implication.
3. **An arbitrary lookup could be too expensive.** In the bottom lookup there is one row slot, one column slot and a column-and-bit slot per output bit. Each has at most twice the side of the array in labels. The input records may require many edges, which do not enter the vertex budget. Equality constraints only compare two vertices. A failed validity test prevents a full choice.
4. **The packing could depend on the deleted set.** In the packing argument the witness specifies the leftover points before their records are exposed. In a true failure none of the previously picked symbols can have a hidden occurrence on those points. Otherwise its support would meet a different requested point. This is why the union bound needs only the symbols, rather than their explicit supports. Failures from internal collisions are covered by the repeat count. No conditioning on a hidden absence is used in the probability bound.
5. **Pins can be placed after seeing the graph.** The graph fixes all argument sets. Each argument excluded at a particular test needs deletion of a full bundle in some variant. Remaining arguments work for every variant. The injection moment uses an upper bound from the original argument sets for every fixed adversarial deletion, and takes expectation only over a choice that is still available in the graph. The tests are independent conditional on the injection. Ignoring the without-replacement dependence between assigned groups without this conditioning would require justification.
6. **An ordinary unit might be needed inside a full group.** We target a unit of a group only when that group is excluded from full use. Damage in the active slots of such a group needs no repair. For its undamaged ordinary slots, fewer than the requisite number of copies were pinned. For the last layer the copy count exceeds the whole budget.
7. **Limit and size.** The number of layers, number of test values and constants in the polynomial bounds are fixed before $N$ grows. All auxiliary exponents are strictly below 1. Padding by a completely joined clique preserves the family of maximum sets since the old optimum exceeds 1. Allowing $a$ to approach $3/5$ as a function of $N$ without further estimates would change the density assertion.

No independent mathematical review or Lean verification has been performed. The [temporary review rule](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication of a checked written result on this basis.

## Reproduction

Run these from the package directory with Python 3.12, without optimization flags.

```sh
python3 check.py
python3 check_graph.py
```

[Local calculations](check.py) test the exact exponents, including 499 rational inputs to the iteration, and the path, list, variant and two-symbol rules. The [graph test](check_graph.py) constructs a 52-vertex specialization with two data units, four groups, two tests and direct target labels in place of the table and polynomial machinery. Exhaustive enumeration finds 45,248 independent sets of maximum size six. Every one of the 2,598,960 five-vertex deletions preserves the optimum. The six vertices of its top group hit every optimum. These checks passed on homelab. They test the accounting and parameter choices. The asymptotic existence theorem rests on the proof.
