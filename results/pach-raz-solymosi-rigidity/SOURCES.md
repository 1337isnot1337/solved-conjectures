# Source comparison and review of the rigidity counterexample

OpenAI Codex and Cinna Davis · 26 December 2026

## Which conjecture?

János Pach, Orit E. Raz and József Solymosi, *Erdős’s Unit Distance Problem and Rigidity*, SoCG 2026, article 83, <https://doi.org/10.4230/LIPIcs.SoCG.2026.83>.

The arXiv history at <https://arxiv.org/abs/2507.15679> lists one version, submitted 21 July 2025. The proceedings appeared on 27 May 2026. The following page numbers refer to the preprint and to the article within the proceedings, respectively.

* Pages 3 and 83:3 give Definition 2. Rigidity concerns the specified placement. Within some neighborhood of that placement in $`(\mathbb R^2)^n`$, equality of all edge lengths must imply equality of all labeled pair distances. Definition 3 concerns generic placements and would give a different question.
* Pages 4 and 83:4 give Theorem 5. For fixed $`\alpha>1/2`$ the edge hypothesis is $`\Omega(n^{1+\alpha})`$. The paragraph following the theorem explicitly discusses the change from global general position to a condition on neighborhoods.
* Pages 5 and 83:5 give Conjecture 7 with $`\lvert E\rvert\gtrsim n^{7/6}`$. Both statements exclude a line containing the entire neighborhood of any vertex. A collinear triple in a larger neighborhood is allowed. The conclusion in both statements is a rigid subgraph on at least four vertices at the inherited placement.

The checked PDFs were <https://arxiv.org/pdf/2507.15679v1#page=5> and <https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.83/LIPIcs.SoCG.2026.83.pdf#page=5>. The corresponding SHA-256 digests are `a5dc130ee4d329a31e5dd6b89331b18045ab700a92d37d4d3537aecb0a1c5734` and `324c82398b01cbc014543a36eecc750b50ce7226c75ab2455bba515b36ab5209`.

The proceedings HTML agrees on these points. Sections 1.3 and 2 distinguish an arbitrary realization from a unit embedding, which is injective with all bars of length one. Theorem 6 supplies unit embeddings. Theorem 8 uses Conjecture 7 in that setting. The counterexample refutes the general premise and leaves both the structure theorem and the conditional implication untouched. See <https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/html/LIPIcs.SoCG.2026.83/LIPIcs.SoCG.2026.83.html>.

## What Raz and Solymosi proved

Both versions of the later paper cite the journal article *Dense Graphs Have Rigid Parts*, as reference 20 in the preprint and 18 in the proceedings. There are three relevant records.

* Theorem 1.1 of the 2019 preprint gives the edge scale $`C_0 n^{3/2}\log n`$ at <https://arxiv.org/pdf/1901.10631v1#page=2>.
* Theorem 1 on page 65:2 of the 2020 proceedings prints $`C_0 n^{3/2}(\log n)^\beta`$ at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol164-socg2020/LIPIcs.SoCG.2020.65/LIPIcs.SoCG.2020.65.pdf#page=2>.
* The journal abstract specifies absolute constants $`C_0>0`$ and $`\beta`$ in the latter bound. See *Discrete & Computational Geometry* 69 (2023), 1079–1094, <https://doi.org/10.1007/s00454-022-00477-7>. The comparison here uses the public abstract for the journal version.

All three require no collinear triple among the vertices and guarantee a rigid part on at least three vertices. The 2019 and 2020 theorem statements specify an injective placement and an induced subgraph. Theorem 2 of the 2020 paper also gives examples in general position with $`n\log_2 n/2`$ edges and no rigid part on three or more vertices.

**Why the change from three to four is harmless in general position.** Under the earlier geometric hypothesis, take a bipartite subgraph on the same vertices with at least half the edges. A random two-coloring retains that many crossing edges in expectation. At the density of the 2026 Theorem 5, even half the edges eventually exceed $`C_0 n^{3/2}(\log n)^\beta`$ for any fixed $`\alpha>1/2`$. Apply the earlier theorem to this bipartite graph. Any three of its vertices span at most two bars. An isolated vertex can move freely, and a vertex with one bar can rotate about its neighbor. Thus the rigid part has at least four vertices. Adding back the remaining edges cannot destroy rigidity on this set.

## Where the proof needs general position

The 2026 paper says after Theorem 5 that essentially the earlier proof applies. Section 5 of the 2020 proof applies Corollary 7 to each ordered choice of eight vertices. If arbitrarily close equivalent placements put their eight associated lines on a single doubly ruled quadric, three in one ruling and five in the other, then the original eight points lie on two lines. General position excludes this possibility. There are only finitely many choices of the eight vertices, so the proof can exclude all such configurations in one neighborhood of the placement. See pages 65:5 and 65:7 at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol164-socg2020/LIPIcs.SoCG.2020.65/LIPIcs.SoCG.2020.65.pdf#page=7>.

The two-copy example realizes precisely this obstruction. For $`m\ge 5`$, take three vertices on the first axis and five on the second axis of the unshifted copy. The matching neighbors that make the full neighborhoods noncollinear all lie outside this selection.

To see the two rulings, keep the translation fixed and take any $`0\lt t\lt 1/2`$ in the Dixon motion. In the line coordinates of equation (1) on page 65:3, write $`Z`$ for the line parameter. Use the convention that the horizontal direction vector is half the displacement rotated counterclockwise through a right angle. Put

```math
A_i=\frac{i+\sqrt{i^2+t}}2,\qquad B_j=\frac{j+\sqrt{j^2-t}}2.
```

The two displacements along their respective axes are $`t/(2A_i)`$ and $`-t/(2B_j)`$, by the difference of squares. The associated lines have coordinates

```math
(X,Y,Z)=\left(A_i,\frac{tZ}{4A_i},Z\right)
\quad\text{and}\quad
(X,Y,Z)=\left(\frac{tZ}{4B_j},B_j,Z\right).
```

They lie on $`4XY=tZ`$, the first family with constant $`X`$ and the second with constant $`Y`$. These are the two rulings of a hyperbolic paraboloid. The opposite sign convention replaces $`Z`$ by $`-Z`$. Such placements occur arbitrarily close to the original one. The global hypothesis used to exclude this configuration cannot be replaced here by the condition on full neighborhoods.

## Earlier constructions and subsequent literature

The motion on two perpendicular lines is Dixon’s first mechanism. The square-root formulas appear on page 4 of Hellmuth Stachel’s *On the Flexibility and Symmetry of Overconstrained Mechanisms*, <https://www.geometrie.tuwien.ac.at/stachel/royal_preprint.pdf#page=4>. See also M. D. Kovalev and S. Yu. Orevkov, *Complete bipartite graphs flexible in the plane*, <https://arxiv.org/abs/2212.11231>. Each vertex in the single perpendicular-line example has all its neighbors on one line. The matching in the proof supplies an off-line neighbor, and its rotation lets us check every pair across the two copies.

A search on 26 December 2026 found no earlier disproof of the exact statement and no erratum changing either hypothesis. This search does not establish priority. The checks and their limits follow.

* The version and correction checks covered arXiv, the proceedings record and text, DataCite relations, Crossref, author publication pages and searches for errata, corrigenda and revised statements under both titles. The proceedings DOI record is at <https://api.datacite.org/dois/10.4230/LIPIcs.SoCG.2026.83>.
* Semantic Scholar returned Larry Guth’s *Perspectives on the unit distance problem* for the preprint. Page 26 mentions the program at <https://arxiv.org/pdf/2609.10791#page=26>. The report at <https://www.erdosproblemaday.com/report/1085> describes Conjecture 7 as a missing step. Sean Dewar and coauthors study rigidity under unit-distance and related geometric constraints at <https://arxiv.org/abs/2610.06246>. None gives this disproof.
* One DataCite citation needs care. Reference 22 at <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2026.6> links to the DOI of article 83 but names Steve Oudot and Lukas Waas, *A persistent version of Latschev’s theorem*. The citing article concerns persistent homology. OpenCitations returned no citing record for the proceedings DOI. OpenAlex listed two citations at <https://openalex.org/W4416841415> but rate-limited the list, so their identities could not be confirmed there.
* Searches combined the authors’ names, article titles, `2507.15679`, `SoCG.2026.83`, “rigid subframework”, “rigid parts”, “Dixon mechanism”, “Cartesian product”, “noncollinear neighbors” and “rigidity conjecture”. The search covered arXiv full text, DataCite including repository deposits, Hexagon, Palomar, the OpenAI Math index, MathDiscoveries, the list of solved problems at <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics> and public web results for research forums, author sites and social posts. We also checked the unit-distance discussion at <https://www.erdosproblems.com/forum/thread/1085> and the report at <https://aixiv.online/problems/erdos-1085>. The request to <https://conjectures.io/results> timed out and <https://www.ulam.ai/research/erdos1085.pdf> returned HTTP 404.
* GitHub issue, pull request and indexed code searches included Omega, Principia Math, formal-conjectures, Mathlib, Formalpedia, Open Math Agents, the Justin Sun Prize and personal repositories. We also searched the graph-theory-AI repositories, open-problems-catalog, count-ex-machina and Lee Marshall’s releases and result paths. The matrix computation at <https://github.com/morluto/jacobian/issues/2905> addresses the rank of a supplied framework. A rank calculation alone would not prove local flexibility. The code searches covered indexed files only, including the default branches of Omega and Principia. They were not full archival searches.
* The existing unit-distance package cites the source in its discussion of upper bounds at <https://github.com/1337isnot1337/solved-conjectures/blob/61e3ffda6892f690b8901bdc656d91c6cd5a6182/results/erdos-unit-distance-moments/SOURCES.md>. We checked the catalogues on that revision and <https://github.com/1337isnot1337/solved-conjectures/tree/1c8b21e57f8b94f635542f73ca1b5de0659efe18>, along with the issue and pull request indexes. The moment formulas and bounds on unit-distance counts address a different question.

## Mathematical review

A separate OpenAI Codex review passed both constructions in the written argument. The original proof had SHA-256 `91df0068f19474dec8f999f2cc9ffda8a902a96b5f2af725042e62a45627aa21`. The review had SHA-256 `5cd3e45fbe3f2019dcabc13f6cce99ff5c833796142adc042ada845a7371fb5a`. These identify the reviewed text and the review before editing for publication. The proof as edited here has SHA-256 `ea825a802281fc5d7bee720f22d158711032895c3721d8c2b5cc2be93658329f`.

The review checked that each chosen nonedge belongs to the complement of the whole graph, that the motions restrict to arbitrary subgraphs, and that the original injective placements remain injective for small changes. It checked the strict variation within each Dixon class and the nonconstant squared distance across copies, including stationary starting angles. For the product it checked the largest-coordinate estimate on every nonempty subset, the finite exclusions for the angles, the degree count and the bound of $`m+k-1`$ neighbors per line. The journal comparison, the deduction for four vertices and the explicit calculation of the two rulings were added in the source check after that review. The proof uses no computation. The constructions are also [proved in Lean](FORMALIZATION.md).
