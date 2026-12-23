# Sources, scope and self-audit

Research record for [issue 1636](https://github.com/1337isnot1337/solved-conjectures/issues/1636), 12 December 2026. This is a self-audit of the [written proof](PROOF.md). There has been no independent mathematical review or external refereeing. The case $`\mu=1`$ has since been [proved in Lean](FORMALIZATION.md). The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permitted the original written proof to be published with that disclosure.

## Question and attribution

G. M. Weetman's [*Diameter Bounds for Graph Extensions*](https://doi.org/10.1112/jlms/50.2.209), J. London Math. Soc. 50 (1994), 209–221, is the original reference. I checked the bibliographic record and abstract. Access to the full journal article was restricted. I used the precise statement and history in [Kaizhe Chen, *Diameter Bounds and Finiteness of Graphs from Local Intersection Data*, v2, `1.4, p. 7](https://arxiv.org/pdf/2610.36620v2#page=7), revised 7 November 2026.

* Conjecture 1.14 concerns a connected ambient graph and fixed finite local parameters, with no requirement that every local graph be isomorphic. A strongly regular graph here has diameter two. A disjoint union of infinitely many copies would defeat an assertion without connectedness whenever an example exists.
* Weetman's sufficient conditions include $`\mu>\lambda`$, which covers $`\mu=1`$, $`\lambda=0`$. Chen's Theorem 1.15 covers $`\mu>1`$. The new proof covers $`\mu=1`$, $`\lambda>0`$, so together these results give the full finiteness conclusion. The new argument uses no curvature or classification theorem.
* [Brouwer's variations](https://doi.org/10.1016/0012-365X(95)94026-9) and Weetman's method concern diameter bounds from local information. The new step counts growth even when multiple predecessors give the same witness. We do not assume the stronger neighborhood inequality known as the S property, which Chen shows can fail.
* Chen already settles Soicher's separate rank-three question. The [geodetic strongly regular graph problem](https://lefttosolve.com/p/wp-strongly-regular) asks which links can exist. Even if some of the hypothetical links exist, the argument rules out infinite graphs having such links.

## Proof checks

1. **Two different graphs.** The degree in the extension is $`v`$ and the degree inside a link is $`k`$. All uses of uniqueness of a common neighbor occur inside a single link. In the ambient graph a pair at distance two can have more than two common neighbors.
2. **What the matching preserves.** For $`p\to x\to y`$, a lower input in the link of $`x`$ is at distance one less than $`x`$ from the root. Its matched neighbor is adjacent to $`y`$, so the latter is in the layer of $`x`$. The matching is only used off the two specified lines. Within those lines several predecessors can have the same witness.
3. **Ties and weights in (3).** Fix one maximizing output block. When all incoming values are at least $`d`$, some predecessor must project to this block, since otherwise the off-line images and the omitted witness would all count toward $`d`$. In the equality case every one of the $`m+1`$ lower vertices on the input block gives a distinct predecessor edge, with that block maximizing and the same $`m`$. Each has weight $`1/(m+1)`$. We count a separate state for every tied block. From a fixed input, the choice of witness and next vertex determines the output block uniquely. Starting the recurrence at $`i=2`$ avoids any use of a predecessor of the root.
4. **Expansion.** A four-cycle inside a link forces both diagonals. It cannot survive in a graph formed from one tree per line. The count of repeated outside points uses nonadjacent pairs in the predecessor set. Adjacent pairs are subtracted before using the bound by the tree edges. For larger sets the spectral estimate uses the maximum *absolute* nonprincipal eigenvalue.
5. **Infinite spectrum.** The sum of the link quadratic forms is $`k`$ times the ambient adjacency form. The resulting spectral gap alone would allow an isolated top value $`v`$. Connectedness and infinitude exclude its square-summable eigenfunction. Positivity of the matrix entries bounds the negative spectrum as well.
6. **Radial averaging.** The weight for a vertex at level $`i`$ is proportional to $`s^{-2i}`$. The equality of the two ways of counting an outward edge therefore gives $`\mathbb E c=s^{-2}\mathbb E b`$, including the root contribution. The only endpoint limit is taken in a scalar inequality.
7. **Parameter range.** The local degree bound (1) follows from the matching itself. No list of feasible parameter sets is assumed. The excluded $`q=2`$ case would require integral eigenvalue multiplicities inconsistent with trace zero. At $`q\ge3`$ the last rational upper bound in (9) is smaller than $`31/32`$ by $`259/80000`$.

## Reproducible algebra check

Run `python3 check.py` in this directory. Only the Python standard library is needed. In addition to the displayed constants, the script checks the last contradiction by a different calculation. Write $`d=(s-1)/k`$. We prove that even after deleting $`-1/k`$ the right side of (9) is too small at both endpoints of $`0\le d\le21/100`$. After multiplying by the positive factor $`k(k-\theta)^2`$, the difference between $`M`$ and that larger right side becomes

```math
(M+2d)k(k-\theta)^2-\theta(Mk+L)(k-\theta)-d\theta^2 v.
```

Substitute $`q=3+x`$, $`\theta=161q/100-1+y`$ and $`k=\theta^2-(q-2)\theta+1`$. Both $`x,y`$ are nonnegative by (1) and (5). All 28 power coefficients of this polynomial of degree six are positive at each endpoint. The difference is affine in $`d`$. The script recovers the coefficients by exact rational interpolation using the stated degree bounds. It also checks the neighborhood factors and the bound on $`d`$ after clearing denominators.

The script passed on 12 December 2026. It checks the inequalities only. The combinatorial and operator arguments are written proofs, and the proof does not depend on the script.

## Bounded prior-resolution search

I searched before the claim and again before publication on 12 December 2026. Queries included Weetman, the article title and DOI, Chen, 2610.36620, Conjecture 1.14, Soicher, graph extensions, local strong regularity, Moore geometries, $`\mu=1`$, geodetic graphs and amply regular Terwilliger graphs.

* I checked arXiv, Crossref, [Chen's version history](https://arxiv.org/abs/2610.36620), indexed author and publication pages, and the forward citations available from OpenAlex and Semantic Scholar. The first pass returned 15 and 16 records respectively for Weetman's paper, with some overlap, and zero in each index for Chen's paper. Several records had no abstract. [The paper on links of a specified local degree](https://doi.org/10.1070/SM2000v191n07ABEH000493) assumes $`k=2\mu`$, incompatible with (1) for $`\mu=1`$. Other nearby papers covered special links, finite graphs, connectivity or induced Turán problems. On the second pass OpenAlex and the Semantic Scholar query for Chen were rate limited. I retained the first responses and repeated the arXiv, topic and web searches.
* I checked DataCite, including records indexed from Zenodo, figshare, ResearchGate and Valency Hub. Both passes gave 99 distinct DOI records across the queries. I also checked Hexagon, Palomar, aiXiv, the OpenAI manuscript index, MathDiscoveries, Erdős problem reports, and indexed web and social results. Access to Wikipedia via scripted requests was restricted, so the named-problem check there used indexed results.
* I checked Omega's issues, pull requests, web pages and development problem records, including the 2,906 Markdown files under `Problems` at `78e7aa03a4c5a8a24a24a6b8bd604b1851336731`. I searched the Principia problem and solution trees at `a1b33719539381f690f2658716ce496d796bd7c9` and the formal-conjectures sources, Mathlib index and related issue records. The search also covered Lee Marshall's releases and results index, open-math-agents, Justin Sun Prize records, the graph-theory-AI catalogues, open-problems-catalog, count-ex-machina, and personal proof repositories by keyword.
* I searched this project's main and research catalogues and packages, open and closed issues and pull requests, and recent coordination. The local graph existence question, cores of strongly regular graphs and Conway's 99-graph problem concern different statements.

I found no earlier resolution of the remaining case. This bounded search could miss work under different terminology, privately circulated proofs or unindexed records.
