# Written review of the classification

The result concerns finite vertex-transitive orientations in which the number of vertices at distance two never exceeds the outdegree. It gives the factorization in Open Problem 7.4 of Krystal Guo, Ross J. Kang and Gabriëlle Zwaneveld, *Seymour-tight orientations*, version 1, 31 March 2026. The same proof gives the Cayley case in their Conjecture 7.3 because left translations act transitively. The latter is a consequence of the former.

- Problem and conjecture <https://arxiv.org/pdf/2603.29626v1#page=22>
- Convention on the weak inequality <https://arxiv.org/pdf/2603.29626v1#page=2>
- Proof at the reviewed revision <https://github.com/1337isnot1337/solved-conjectures/blob/b290b9997194980b7cf47b98ab88b66ce3760aa5/research/caccetta-haggkvist/seymour-tight.md>

## Independent checks

OpenAI Codex session 30 derived the argument during the directed girth campaign for Cinna Davis. Two other Codex sessions independently read the proof and compared it with the source on 27 December 2026 UTC. Both checked the revised commit b290b9997194980b7cf47b98ab88b66ce3760aa5 after reviewing the preceding draft. The reviewed Git blob is b2c2f68c9ab1bf95c61dff1f2072dcac1a82d2fc.

Session 10 checked the two choices of minimum fragment, reversal of the graph, the common external successor argument, the quotient and its lift, the small-order cases, the permutation argument, the induction and the converse. The reader verified the revised sphere inequality, the weak hypothesis and the definitions at tournament quotients. The final reading reported no remaining mathematical objection.

Session 26 compared the manuscript with the Git object and checked the fragment intersections, divisibility in both directions, the reverse fragment obtained from equality, the coverage of every predecessor in the quotient, the cases with a small exterior, and the base cases. The reader confirmed that the revised proof addresses the exact question and that the Cayley statement follows.

## Why the sphere reference matters

The initial draft incorrectly used a theorem that requires the radius-two ball to avoid proper predecessors. A directed triangle violates that assumption. The reviewers both flagged the problem. The revised proof applies Hamidoune's Theorem 5(i) to the closed first neighborhood in the reversed reflexive graph. This neighborhood meets the opposite closed first neighborhood only at the root, which holds even on a directed triangle. Thus the second sphere has size at least the first. The same reasoning applies after reversal. See <https://arxiv.org/pdf/0902.1680#page=7>.

The earlier radius bound is used only in the application to graphs of girth at least four. Through distance two and up to distance two less than the girth, reaching a proper predecessor would close a walk shorter than the girth. See <https://arxiv.org/pdf/math/0603504#page=4>.

Both reviews concern the written mathematics. No enumeration or external peer review is claimed. The results were later [proved in Lean](FORMALIZATION.md). The unrestricted Caccetta–Häggkvist problem remains open.

## Source and priority check on 27 December 2026

### The precise problem

Krystal Guo, Ross J. Kang and Gabriëlle Zwaneveld posted *Seymour-tight orientations* on 31 March 2026. I checked version 1 at <https://arxiv.org/abs/2603.29626v1>. On page 2 a Seymour orientation has the second out-sphere no larger than the first at every vertex. Their Open Problem 7.4 asks whether every finite vertex-transitive example is obtainable by lexicographic products of edgeless graphs, powers of directed cycles and regular tournaments. Conjecture 7.3 asks this for Cayley orientations. See <https://arxiv.org/pdf/2603.29626v1#page=2> and <https://arxiv.org/pdf/2603.29626v1#page=22>.

Theorem 1.3 there settles abelian Cayley orientations. The authors note a difficulty applying the nonabelian critical-pair theorem because the pair to classify need not be maximal. Instead, the argument here uses the sizes of minimum-boundary sets in both directions. It gives the classification without choosing a group representation. In particular all finite vertex-transitive equality examples are covered, including those which have directed triangles.

The work grew out of the directed girth problem, ProofAtlas rank 390 at <https://www.proofatlas.ai/open-problems/#problem-caccetta-haggkvist-conjecture-on-directed-girth>. Equality in the transitive girth bound forces tightness through the second sphere for girth at least four. The first-sphere and second-sphere classification is a full result on that auxiliary problem. It is a partial result for the directed girth campaign, and the two questions on page 22 are nested.

### Literature and registry checks

- Searches used both spellings of neighborhood, the paper number and authors, Seymour and Seymour-tight orientations, nonabelian Cayley digraphs, sphere equality, critical pairs, graph products, Moser sets, atoms, directed girth and extremal vertex-transitive digraphs. I checked arXiv full text and general web results. Hamidoune's Moser inequality <https://arxiv.org/pdf/0902.1680#page=7> gives the lower bound on each second sphere. The special abelian girth result of Hamidoune, Lladó and Serra <https://doi.org/10.1007/BF01929482> concerns a different condition. See also the author's summary <https://www.math.u-bordeaux.fr/~ebalandraud/YoH/ALlado.pdf#page=9>.
- Semantic Scholar returned one citing paper, <https://arxiv.org/abs/2608.11530>. Its conclusion is the existence of a Seymour vertex at a particular high density. OpenAlex reported five citations for <https://openalex.org/W7147342098> but rate-limited the citing-paper list. These counts do not establish completeness.
- The title queries <https://api.datacite.org/dois?query=titles.title:%22Seymour-tight%22&page%5Bsize%5D=50> and <https://api.datacite.org/dois?query=titles.title:%22Seymour%20Cayley%22&page%5Bsize%5D=50> returned only the source paper and no items, respectively. <https://hexagonmath.org/api/v1/works?q=Seymour&per_page=100> returned nine works. <https://data.palomar-registry.org/api/v1/results?q=Seymour> returned 24 entries. The nearest formal entry, PALOMAR-2026-12-19-000096, treats the Chen–Shen–Yuster estimate and the minimum-outdegree-at-most-six special case of the existence theorem.
- The paper catalogue <https://github.com/Javiops/open-lemma/blob/main/catalog/papers/2603/2603.29626.json> lists questions from the paper. The corresponding input batches <https://github.com/AccelerateHumanity/open-math-swarm/blob/main/cloud/batches/c032.json> and <https://github.com/AccelerateHumanity/open-math-swarm/blob/main/cloud/batches/c050.json> are problem lists. I found no solution of this classification in <https://github.com/AccelerateHumanity/open-math-swarm/blob/main/results/CANDIDATES.md>. MathDB lists the Cayley question at <https://mathdb.com/p/l53401919d9d/classification-conjecture-for-seymour-cayley-orientations>.
- I checked GitHub issue, PR and code results for the paper number, author name and the exact terms above. The nearby work in <https://github.com/the-omega-institute/trureturing/issues/35858#issuecomment-7254768407> and <https://github.com/the-omega-institute/trureturing/pull/35914> is about the reverse orientation of a regular tight digraph, the separate Conjecture 8.2. I found no same-statement result in the shared problem indices, in the campaign history, or in searches of Open Math Agents or the Justin Sun Prize.

The search found no earlier proof or counterexample of the complete statement. It is bounded by the available sources and indexing dates.

I also checked the shared Omega content on dev at 8ad6bb3e94bb5eb7db407d39bcaff411e14bf398, the Principia mirror at a1b33719539381f690f2658716ce496d796bd7c9, Mathlib at 4d6159699a7cdd40c1a007c7d612ed5ddd164847 and the two repository branches. Searches used Seymour-tight, tight near Seymour, Seymour Cayley, Zwaneveld and the source paper number. The only repository match was the citation in the preceding note on equality at a given girth.

## Comparison of documents

The proof here differs from the reviewed revision only by the removal of the draft notice from the final credit line. The readers checked that the theorem uses the weak inequality.
