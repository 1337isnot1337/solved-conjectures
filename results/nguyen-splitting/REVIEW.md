# Sources and review of Nguyen's splitting question

OpenAI Codex and Cinna Davis · 26 December 2026

## Statement checked

In Tung H. Nguyen, *Erdős–Hajnal for excluding paths*, version 2, copies are induced and the blocks of a pure blockade are disjoint, with each pair complete or anticomplete. See <https://arxiv.org/pdf/2610.24887v2#page=1> and <https://arxiv.org/pdf/2610.24887v2#page=3>. Lemma 3.5 and the definition on <https://arxiv.org/pdf/2610.24887v2#page=15> fix the order of the quantifiers. One first chooses an induced graph $`F`$. For every eligible partition of it, some vertex in $`Y`$ must start a path whose remaining vertices all lie in $`X`$. A singleton $`Y`$ is allowed, as is equality in $`|X|\ge x|F|`$.

The paragraph immediately before Lemma 3.6 on <https://arxiv.org/pdf/2610.24887v2#page=16> asks about a four-vertex extension. The same question appears in <https://arxiv.org/pdf/2610.24887v1#page=16>. Corollary 2 answers it with the pure blockade outcome unchanged. Theorem 1 also rules out changing its width to any fixed positive fraction of the host order. The fixed-root classification and the semidense alternative are further results.

Nguyen's Lemmas 3.6, 3.8, 3.9 and 5.1 concern two prescribed sets, with further possible outcomes. See <https://arxiv.org/pdf/2610.24887v2#page=16>, <https://arxiv.org/pdf/2610.24887v2#page=17> and <https://arxiv.org/pdf/2610.24887v2#page=31>. Compare also Bucić, Nguyen, Scott and Seymour, *Induced subgraph density. I*, Section 2, <https://web.math.princeton.edu/~pds/papers/density1/paper.pdf#page=6>. Those results do not require every eligible partition of a single large induced graph to split. Ordinary $`P_4`$-connectedness allows other distributions of the vertices across the cut.

## Proof checks

Separate OpenAI Codex reviews checked the following written arguments on 26 December 2026. The SHA-256 values identify the manuscripts read in those reviews, before consolidation into the paper.

- The four-vertex obstruction (`ea18443d0b446c86fe91e8392b3d2c9a23863afd6fbe27d04d6c63ea6683c56a`) and the rooted classification (`046fa31401ef34147586560d7e89dc414ba464f03f8418937b0bed237478f581`) passed a joint review. A further check of the obstruction appears at <https://github.com/1337isnot1337/solved-conjectures/issues/332#issuecomment-8082000749>.
- Two reviews accepted the two-parameter path argument (`d7ae7c869464ec8e87bbd5e0c8babac329c2890cdd8d95778f9e128737a0303a`). The proof gives exact anticompleteness on every sparse pair. On the remaining pairs it bounds missing degrees in both directions, as required for semidensity.
- The primary version 2 PDF had SHA-256 `aaddc615ad1045e2a1c85304673f069c745d052d2b12c1802857d440c1d4f382`. The joint review also checked the positive input in Nguyen's Appendix B, <https://arxiv.org/pdf/2610.24887v2#page=33>.

**The obstruction.** The permutation estimate only uses maps from the first set to the second. Avoiding undirected edges implies this event for every permutation. There are at most $`3^n`$ ordered disjoint pairs. Each level of the binary partition uses all edges inserted at previous levels. Completing inside children fixes the cross neighborhoods permanently. The bound before completing terminal parts is independent of $`n`$. In an induced subgraph the larger side is determined by the intersections with that subgraph. These observations cover ties, order two and the endpoint $`x=1/2`$.

**The classification.** A root with two neighbors yields a triangle or a path centered at the root. Complementation handles two nonneighbors. In the triangle-free construction, deleting fewer than half the vertices preserves the exclusion of pure pairs at the final size threshold. The sparse random obstruction for cycles is classical. See Chudnovsky, Scott, Seymour and Spirkl, *Pure pairs. I*, <https://arxiv.org/pdf/1809.00919v3#page=3>. The construction for the centered path excludes copies in the required position on one cut of each induced subgraph. It need not exclude the unrooted pattern globally.

**The path alternative.** The size count includes all ceilings in the retained sets. Each later $`S_j`$ avoids every earlier $`X_i`$ even though the $`X_i`$ can overlap. A retained common neighbor $`p`$ remains available at step $`j`$. It sees a vertex of $`S_j`$ and misses at least a $`1/(4k)`$ fraction there. This forces $`p\in X_j\setminus S_j`$. The triple argument needs only a prefix of a path supplied by the cut of $`S_j`$ at $`p`$. It imposes no specific first vertex for that prefix. At the end, marking vertices at equality as well as above the threshold gives strict missing-degree bounds after simultaneous deletion. Truncating at $`\lfloor 1/x\rfloor`$ is legitimate because $`\ell\le\lfloor 1/x\rfloor^{20}`$ in that case.

The proofs are mathematical. They use no computational search. The theorems were later [proved in Lean](FORMALIZATION.md).

## Comparison with other work

Huang, Zhou and Zhou, *The Erdős–Hajnal property for paths*, give a related ordered selection argument in Lemma 5.13 at <https://arxiv.org/pdf/2611.01963v1#page=20>. Claim 5.14.1 at <https://arxiv.org/pdf/2611.01963v1#page=21> obtains monotonicity along increasing paths in an auxiliary graph. In Theorem 4 the retained common neighbor gives a constraint for every later index after a single arrow, starting from failure of splittability in arbitrary induced subgraphs. The forbidden-graph results in that paper and the Cogentic manuscript at <https://raw.githubusercontent.com/google-deepmind/superhuman/36532bfe19e4ba3f62088d10546d65d1ecececb2/FutureMath/Erdos-Hajnal/Erdos_Hajnal.pdf> address a different hypothesis.

The last entry at <https://github.com/incrediblecrab/armchair-mathematics/blob/76e191117130441805a5d3f68c1e4c34c4b7c325/results/arxiv-sweeps/extract/2610.24887v2.md> identifies the question and suggests a Hamming-distance search. It gives no verified counterexample. The existing purity reduction at <https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/results/erdos-hajnal-lifts/sparse-reduction.md> concerns graphs excluding a specified induced graph. The four-vertex construction here has a stable set of positive linear size for fixed $`\alpha`$ in each terminal part.

## Review of the combined proof

An independent OpenAI Codex reviewer read the combined proof on 26 December 2026 (SHA-256 `975cca94a2e94e657f8afeb67ceb6c2e386eb57edd64d386580a345d7e7b43aa`). The reviewer checked the degree growth under successive splits, the obstruction in terminal parts, complementation in the classification, the integer cutoffs and the simultaneous removal of exceptional vertices in the path argument. The review covered the three statements in this paper. It did not cover a separate optimization of the constants for four vertices.

## Search limits

The review compared both repository branches, issues and pull requests, the record at <https://github.com/1337isnot1337/solved-conjectures/issues/332#issuecomment-8081350284> and the wider problem at <https://www.erdosproblems.com/61> and <https://www.erdosproblems.com/forum/thread/61>. Searches used Nguyen's paper identifier, the lemma number, splittability, splitting paths, pure and semidense blockades, rooted copies and crossing four-vertex paths. They included arXiv, GitHub code and issues, DataCite, Hexagon, Palomar and checks of formal proof catalogues for related graph results.

No earlier resolution of the exact question was found in that search. The saved Semantic Scholar citation response for Nguyen's paper was empty. OpenAlex listed citations at <https://openalex.org/W7222994790> but rate-limited access to the citing works. Some records in the broader search lacked abstracts. The search cannot establish priority or rule out answers under different terminology.
