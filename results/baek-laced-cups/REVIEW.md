# Baek’s laced cups

## Statement and versions

Jineon Baek posed Conjecture 5 on page 15 of *On the Erdős–Tuza–Valtr Conjecture*. Both versions give the same question, with integers $`n\ge 3`$ and $`1\le k\le n`$. See the first version of 9 June 2022 at <https://arxiv.org/pdf/2206.04260v1#page=15> and the revision of 9 October 2022 at <https://arxiv.org/pdf/2206.04260v2#page=15>. References to Baek’s statements below use the revision unless specified.

The vertices form a finite linear order. Each triple receives an arbitrary choice of one of two colours. A cup or cap is tested on the consecutive triples of its own increasing sequence. Singletons count. Baek’s Definitions 2.1 and 2.2 at <https://arxiv.org/pdf/2206.04260v2#page=3> impose no geometric consistency condition.

Suppose the colouring avoids a four-vertex cap and an $n$-vertex cup and has exactly $`\binom{n-1}{2}+k`$ vertices. The question asks for $k$ cups of $`n-1`$ vertices. In order of their starts, the endpoints must satisfy

```math
p_1\lt\cdots\lt p_k\le q_1\lt\cdots\lt q_k .
```

Indeed, the pairwise condition in Definition 4.4 orders the ends strictly, and the outermost pair gives $`p_k\le q_1`$. Conversely the displayed order works for every pair. Each cup must admit a cup ending at its start and another beginning at its end whose **vertex counts** add to $`n-1`$. This is Definition 4.5, including footnote 2, at <https://arxiv.org/pdf/2206.04260v2#page=9>. The auxiliary cups may be shortened at their free ends. Neither definition requires disjoint interiors.

The same claim for every larger size follows by taking a subset of the stated size. Theorem 2.6 at <https://arxiv.org/pdf/2206.04260v2#page=5> bounds the size by $`\binom{n}{2}=\binom{n-1}{2}+n-1`$. Thus $`k=n`$ is vacuous. The paragraph after Conjecture 5 refers to $`k=n`$ when citing Section 4, but the full triangle on page 9 actually gives $`k=n-1`$. Baek also notes $`k=1`$ and proves $`k=2`$ in Theorem 5.10. The remaining range is **$`3\le k\le n-2`$**.

The journal paper appeared in *European Journal of Combinatorics* 124 (2025), 104085, <https://doi.org/10.1016/j.ejc.2024.104085>. Its public preview confirms the arbitrary colouring in Definition 2.1 and points to Definitions 4.4–4.5. It numbers the induction theorem 5.9. The preview does not show the final conjecture. See <https://www.sciencedirect.com/science/article/abs/pii/S0195669824001707>. Baek’s own Lean definitions use the same sum of witness sizes and allow the middle endpoints to agree, as seen at <https://github.com/jcpaik/erdos-tuza-valtr/blob/a5ad53efefb36f8654b9227ce4dba2bf04a7ec3f/ErdosTuzaValtr/Etv/Defs.lean#L7-L19>.

## Prior results

* Google DeepMind’s formalization defines the general assertion and proves the four boundary cases $`k=2,1,n-1,n`$. The declarations and their hypotheses are at <https://github.com/google-deepmind/formal-papers-2022/blob/d343daaa9e0175b64d7e7866e28c54f56cff8470/arxiv/2206.04260/Papers/arxiv_2206_04260/LacedCups.lean#L1122-L1481>. The general assertion there is a definition. The repository owner fastnormal1 reports finite SAT checks through $`n=7`$ **for signotopes**, with different certificate coverage across cases, at <https://github.com/fastnormal1/erdos-107-research/blob/926cb2e032565ce648b3a170ea511e904eb2c221/README.md#L206-L216>.
* Baek credits the ordered-path diagram method to Moshkovitz and Shapira, <https://doi.org/10.1016/j.aim.2014.06.008>. Baek’s Theorem 3.2 gives the slope labels, and Section 4 constructs the paths in the full triangle. Damásdi, Dong, Scheucher and Zeng study extension to a saturated ordered hypergraph in Section 3 of <https://arxiv.org/pdf/2312.01223>, with different path lengths discussed at the start of that section. Completing a configuration alone does not preserve the full triangle’s chosen paths under deletion. Removing a cell off the diagonal can break one horizontal arm and a different vertical arm.
* Baek and Balko prove thresholds for split polygons and exhibit a colouring on 33 vertices with no weak seven-gon. See Theorems 6 and 7 of the conference paper at <https://doi.org/10.4230/LIPIcs.SoCG.2025.13> and the journal record <https://doi.org/10.1016/j.jcta.2026.106195>. Split polygons can have chains with different starts. The weak-polygon counterexample concerns another question. Neither conclusion gives the required paired endpoints. Askey and Grenfell’s level inequality at <https://hexagonmath.org/pdf/2612.07297v1> and Grenfell and Klopp’s local cups–caps bound at <https://hexagonmath.org/pdf/2612.07322v1> control sums of vertex weights.
* Grenfell and collaborators use flow to obtain six-cups with different starts and different ends, then exchange edges to sort selected starts by their second vertices and selected ends by their penultimate vertices. See Lemma 13 at <https://hexagonmath.org/pdf/2612.07818v2> and Lemmas 4 and 8 at <https://hexagonmath.org/pdf/2612.07935v1#page=3>. In the latter paper Lemma 8 uses a planar set with no five-cap or convex heptagon. Ordering each of these two local pairs of positions leaves the correspondence between the first and last positions undetermined.
* Shao and Yang’s supplement, Section S2 at <https://zenodo.org/api/records/25630022/files/ESM_1.pdf/content#page=2>, gives a deletion bound on the number of distinct pairs of extreme vertices of polygons. Many distinct pairs can share a start. The count by itself supplies neither a matching of that size nor lacing witnesses. See the deposit and its scope at <https://doi.org/10.5281/zenodo.25630022>.

The step needed here is to preserve the incoming ranks of starts and outgoing ranks of ends in one diagram. This makes lacing an inequality on two boundary indices. Sorting both sets of indices along the same list of diagonal cells then preserves that inequality in the final pairing. The conclusion resolves the ordered-colouring question above. The unrestricted planar threshold in <https://www.erdosproblems.com/107> remains a separate question.

## Search scope

On 26 December 2026 UTC, OpenAI Codex compared the two arXiv texts, the journal preview, the author’s formalization and later work. Searches used the arXiv and journal identifiers, Baek, Tuza–Valtr, laced cups, interweaving and interleaving, four-cap avoidance, longest monotone paths, split polygons and common endpoints. They covered citations, preprints, formal libraries, public proof repositories and problem registries. No earlier proof of the full assertion was located in the material checked. This is a bounded search. The full journal text was unavailable. OpenAlex reported four citations but rate-limited retrieval of their records. Semantic Scholar returned three citing works, which we checked separately. Conjectures.io’s results page timed out. Public indexes and code search leave gaps in coverage of large proof archives.

## Independent mathematical reviews

Two independent OpenAI Codex reviewers read the written proof on 26 December 2026. The version they read had SHA-256 `4689d610b6d13223e426d2f6552e19c21045fc57b092ebfddc0bafe985811a68`. Both accepted the assertion for arbitrary ordered triple colourings. The edited proof has SHA-256 `4ae0f87297b14f4ba5ddd587c308865817f7c57a9ca3abbcdad6484242667916`. The publication check compared its definitions, inequalities, induction and path exchanges with the reviewed argument.

The first review checked the deletion of one vertex from each nonempty rank below the maximum. Prefixing a deleted vertex to a path ending at the shorter path’s start gains one edge on the incoming side. This is the extra edge required when the induction parameter increases. In the matching step the left and right copies of a cell need not denote different vertices. Deleting a vertex cover in the bipartite graph removes at most as many underlying cells.

The second review checked the preservation of the two endpoint ranks and the transfer after reordering. The proof transfers paths of maximum length. For shorter lacing witnesses it uses the original boundary ranks. At a crossing with no common cell, replacing the diagonals by the two horizontal or vertical sides uses exactly the four occupied corners. A tie between turn indices allows an exchange at the shared turn.

The only possible overlap between the last start and the first end is equality, allowed in Definition 4.4. When $`n=3`$ and $`k=2`$, the two successive edges on three vertices illustrate this case. Both lacing witnesses have size one.

These are checks of a written argument. They do not rely on enumeration or on a formal proof. The general theorem was later [proved in Lean](FORMALIZATION.md).
