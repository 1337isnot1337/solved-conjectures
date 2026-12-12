# Scope, sources and checks for the even-color results

## The target

Blázsik and Lemons ask whether a finite hypergraph with edges of size at least two can always be weakly colored in $k$ colors when its one-intersection graph has even chromatic number $k$. The graph joins two distinct edges when they have just one common point. See [Conjecture 3.1 of the first arXiv version, page 5](https://arxiv.org/pdf/2406.12118v1#page=5) and the [journal record](https://doi.org/10.1016/j.disc.2025.114810).

A cover by $k$ types is equivalent to a bound of $k$ on the one-intersection chromatic number. If fewer than $k$ types suffice, greedy insertion works because distinct forbidden colors at a vertex require distinct types. A counterexample to the covered version must therefore have chromatic number exactly $k$ in its one-intersection graph.

The authors proved the cases $k=2,4$. [Gyárfás, Riasanovsky and Sherman-Bennett](https://arxiv.org/abs/1509.00551) treated uniform triples. The [existing equal-block proof](PROOF.md) solves a transversal problem for a single type. [The construction using odd numbers of colors](https://github.com/1337isnot1337/solved-conjectures/issues/1720) concerns another question, even when the edge sizes are even. None of these results asserts the unrestricted even-color bound. The results below are partial theorems for the same open target, with no additional solved-conjecture entry.

## Proof audit

- [Matroid circuit families](balance.md). At a hole, two minimal blockers for one color would have the same type. Circuit elimination at the hole would put an edge entirely inside that color. This justifies moving to **any** other point of the minimal blocker. In the agreement argument, the hole contributes no agreement, including when both states omit it. For a partial coloring on $d$ colors, a mismatch at a vertex of the complement costs at least one extra blocking type, which is precisely the slack used in greedy completion. In the independent-set construction the two parts for a matroid are allowed to change by deletion each round. Both parts remain independent together with the whole set already selected. The parity assumption is used when the pool shrinks by $k$.
- [Two unrestricted types](two-unrestricted.md). The matchings in a minimum example in this class are perfect. The projection adds no constraints to those matchings. The [projection](projection.md) fixes its new constraints *before* the exterior coloring is known. Its contradiction uses the even cardinality of the unmatched set for each type in the chosen block. The [four-part reduction](four-parts.md) supplies one source of matching support and includes a six-part obstruction to that reduction.
- [Strong coloring](strong-blocks.md). Pairing inside each block and adding one type uses the bipartite case of Blázsik and Lemons. The two sides of a block have equal size and the recursive palettes are disjoint. For a larger block, first coloring a subset of the positions produces an independent transversal because every edge contained in that transversal is present in the induced hypergraph. After its removal no edge meeting it can become monochromatic. The application needs $k-r\ge3$, which holds for $k\ge6$ and $2^r\le k$. This is a written argument and uses no finite cutoff.
- [Minimum order](two-vertices.md). Saturation is used for the [common partner lemma](hole.md), never to infer uniqueness of the minimal edge. Triple states are handled by comparing the two free types after a move and by counting the columns with changes of type. In the pair case the two marked tokens must belong to two cliques, possibly with edges between them. The last array argument needs a spare position and a spare color. Both come from excluding a clique of order $k$.
- The arguments using sliding puzzles invoke [Wilson, Theorem 2, page 89](https://dmf.unicatt.it/paolini/lincei/2019/wilson.pdf#page=4) ([journal record](https://doi.org/10.1016/0095-8956(74)90098-7)). The exceptional graph on seven vertices has a triply transitive group on the six tokens. Cycles are treated separately.

## Checks on 12 December 2026

The author ran these checks using Python 3.12.3 and NetworkX 3.6.1. Run them from the repository root.

```sh
python3 results/blazsik-lemons-one-intersection/check_balance.py
python3 results/blazsik-lemons-one-intersection/check_four.py
python3 results/blazsik-lemons-one-intersection/check_two.py
```

1. The [balance check](check_balance.py) enumerated the states and moves of eleven small obstructions, including examples with a local bound on the number of types. It also ran the matroid selection algorithm on 150 relabeled instances.
2. The [four-part check](check_four.py) covered 623 normalized configurations. Among all 105 perfect matchings on the eight-point obstruction, the maximum number of edges hit was six out of seven.
3. The [two-token check](check_two.py) obtained 225 moves preserving the triple type, 144 moves giving pairs and 18 changes of triple type. It also checked 994 connected graphs of orders three through seven. Seven admitted the two-token rule and only the five-cycle among those lacked a partition into two cliques.

These finite checks test the local arguments. All general bounds use written proofs. There is no Lean verification or independent review of this supplement. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies.

## Provenance and bounded search

The earlier research supplied [the common partner and four-part arguments](https://github.com/1337isnot1337/solved-conjectures/commit/4f7ac7f2ba50faecd7fc71da7c9b3ae85227bef0). The subsequent GPT-6.3 Astra work under [issue 842](https://github.com/1337isnot1337/solved-conjectures/issues/842) added [the projection and two unrestricted types](https://github.com/1337isnot1337/solved-conjectures/commit/b039dc4ce058f729681aff8c3b1fdd1fd4437ef9), [the two-token argument](https://github.com/1337isnot1337/solved-conjectures/commit/7bde1cea26ad28b3241cbf615265885d2d444ef7) and [the matroid case](https://github.com/1337isnot1337/solved-conjectures/commit/b8074941835cdccdd88dd05576b5df325423723a). [The strong coloring extension](https://github.com/1337isnot1337/solved-conjectures/commit/58f2edc4bc4de5ecdf851efa271505b41d2c10c2) comes from the [subsequent Astra research on the same issue](https://github.com/1337isnot1337/solved-conjectures/issues/842#issuecomment-7649330966). The original problem and the cited inputs retain their authors' credit.

The 12 December screen used the authors' names, source identifiers, variants of “one-intersection graph,” “1-intersection graph,” chromatic Ramsey numbers of stars, coloring intersections of matroids and circuit families. It covered the source and related arXiv records, Crossref, Semantic Scholar, DataCite including repository deposits, available author records, and search results for later papers. Related work includes [Aharoni, Berger, Guo and Kotlar](https://arxiv.org/abs/2407.08789) on general matroid intersections and [approximation bounds for matroid-intersection coloring](https://arxiv.org/abs/2604.03735). The theorem here requires the additional one-intersection restriction within each matroid. No separate priority claim is made for the selection lemma.

Additional checks used available files, issues, pull requests or indices for the Omega tracker, Principia Math, Lee Marshall's releases, formal-conjectures, Mathlib, personal proof repositories, the Justin Sun Prize, Palomar, Hexagon, OpenAI's collection, open-math-agents, Math Discoveries, the graph-theory-AI repositories, open-problems-catalog, count-ex-machina, Erdős Problem a Day and aixiv.online. Searches also used indexed results for the Erdős forum, Wikipedia and social posts. The source is a journal conjecture without a specific Erdős problem number. The OpenAlex record reported zero citations, but the forward search was rate-limited. One repository tree was truncated, some searches were index-only and the direct Erdős forum search endpoint returned an error.

A further search for strong coloring of hypergraphs by one-intersection types and for matching support found no earlier proof of the corresponding general sufficient condition. The block lemma uses the original authors’ two-color theorem and carries no separate priority claim.

Comparison against the permanent branches and open and closed project threads found the existing partial result and the distinct odd-color work. No resolution of the full even-color question was located in this bounded search. Such searches cannot establish exhaustive priority.
