# BEC prepacking for oversized or connected islands

**Status:** Two new prepacking results, with exact-product transfers to the [attached-island packing theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0a7d8cbc7999dba0c6f3f4d65bffdf14cc2bc9ca/research/bec-upper-cut-attached-islands.md). These are restricted host-class theorems, not unrestricted BEC. Direct written self-audit; no independent mathematical review, Lean verification, refereeing, or priority claim.

## Transfer setup

Use the degree regime of the attached-island theorem and its upper-cut estimate, $`L=o(\gamma^2n)`$ on the island union I, and the same target interface and core hypotheses. The interface cap is only for edges between I and its complement; it is distinct from any inter-island cap. Its finishing proof needs a legal prepacking of I but does not use how those vertices were prepacked. The source may be augmented before the prepacking to mean degree $`(1-o(1))a`$. The board, concentration and rotation proof then applies to either prepacking below with no further source condition. Each proposition is independent; we do not combine oversized and connected islands in one statement.

By Hajnal–Szemerédi, the augmented source admits an equitable coloring with a+1 independent classes. The exact degree product gives at least a classes of size at least b+1, since $`n\ge(a+1)(b+1)-1`$. Fix a subset of exactly b+1 vertices in each of a such classes. The subsets are pairwise disjoint; unused members of the equitable coloring are left for the core.

## Oversized mutually disconnected islands

Suppose the target islands have no mutual edges, their number is at most $`\lfloor a/8\rfloor`$, and each island has order at most $`b+1+\lfloor(b+1)/3\rfloor`$. Then they can all be prepacked against any capped source.

Proceed through the islands using disjoint selected color classes. For an island of order at most b+1, use an independent subset from one unused class. For an oversized island write its order as $`b+1+t`$. Choose an unused primary class and take its specified b+1 source vertices X. Among the other unused specified classes there are at least $`3a/4`$ choices, because each earlier island used at most two classes, and we have used only one so far here. The total incidence count into X from those candidate vertices is at most $`a(b+1)`$. At most $`a(b+1)/2`$ candidate vertices can have at least two neighbors in X. Thus some secondary class has at least a third of its b+1 specified vertices with at most one neighbor in X: if the number of candidate classes is q, their average good count is at least $`(b+1)(1-a/(2q))`$. Select t such vertices Y from that class.

The graph induced by $`X\cup Y`$ is a forest with at most t edges: both sides are independent, and every Y vertex has degree at most one into X. The complement of the target island inside its own vertex set has minimum degree at least $`(b+1+t)-1-b=t`$. [Brandt's forest embedding theorem](https://doi.org/10.1006/jctb.1994.1030) embeds any forest with at most t edges and at most the order of the host in such a graph; see also the independent proof of [Goldberg, Theorem 1](https://www.cs.rpi.edu/~goldberg/publications/embedding.pdf). Therefore the selected induced source graph packs into the oversized island. This finishes the prepacking with no cross-island constraints, and the attached-island transfer gives global exact packing.

In particular all near-clique blocks of the [exceptional-neighborhood decomposition](https://github.com/1337isnot1337/solved-conjectures/blob/1a4f9aa2f74bf359d174c23858898653d5676227/research/bec-upper-cut-exceptional-neighborhoods.md) meet the size and count tests if their mutual edges are absent and the transfer's core and interface assumptions hold. Their sizes can exceed b+1; the red star forest and the island complement's matching or larger forest capacity account for that surplus rather than discarding it.

## Connected shorter islands with diffuse interfaces

Fix constants $`\eta,\beta>0`$. Suppose there are r islands of orders between $`\beta b`$ and $`(1-\eta)(b+1)`$, with $`2r\le a`$. Unlike the first case, edges between islands are allowed. Suppose each target vertex has at most k neighbors in any particular **other** island, with $`kr^2=o(b)`$. Then all the islands can again be prepacked, and the transfer gives exact packing under its core and interface hypotheses.

Choose 2r of the a specified source classes uniformly. Conditional on a class being selected, its expected total number of H-edges to the other selected classes is at most

~~~math
\frac{2r-1}{a-1}\,a(b+1)\le4r(b+1)
~~~

for large a. Mark a chosen class bad when this total exceeds $`16r(b+1)`$. The expected number of bad classes is at most r/2 by Markov, so some selection has at least r good classes. Keep any r good classes, which can only decrease their outgoing counts within the selected union. In each kept class discard the vertices having more than $`D_*=\lceil32r/\eta\rceil`$ neighbors in this union; at most $`\eta(b+1)/2`$ are discarded. Enough vertices in each independent class remain for any chosen island. Select the needed number from each and assign these r independent subsets to the r islands in some fixed order. Every selected source vertex has degree at most $`D_*`$ into the selected union, and no source edge within a block can conflict with the target's internal edges.

Now choose the within-island bijections minimizing the number of inter-island conflicts. If one occurs at a source x assigned to island i, try swapping x with another source y assigned to i. There are at most $`kD_*`$ choices of y whose current image would be invalid for x: each of x's selected neighbors is in another island and its target image has at most k neighbors into i. Conversely, at x's old target there are at most $`k(r-1)`$ target neighbors in other islands, each with a source preimage of selected degree at most $`D_*`$. Thus at most $`k(r-1)D_*`$ choices of y would conflict at x's old image. Ignoring x itself costs one more choice. Since the island order is at least $`\beta b`$ and $`krD_*=o(b)`$, a legal swap exists. The two swapped source vertices are in the same independent class, so neither one's movement invalidates the other test. The swap removes at least one old conflict and adds none, contrary to minimality. This completes the prepacking.

## Exact equality witnesses for both cases

Take even $`a=b`$ and $`n=b^2+2b`$. Use a strongly spectral regular circulant on the core with degree $`b-t_0`$ (or the next smaller even degree), where $`t_0`$ is a sufficiently small fixed fraction of b. Give each island vertex $`t_0`$ core neighbors via $`t_0`$ injections of the whole island union into the core, with distinct edges. For example use cyclic shifts of a fixed injection into an ordered core. Each core vertex then receives at most $`t_0`$ island neighbors. Choose the internal and inter-island graphs so that their combined degree on each island vertex is $`b-t_0`$:

* In the oversized case, take one island of order $`b+1+\lfloor b/5\rfloor`$ and a $`(b-t_0)`$-regular circulant on that island, with $`t_0`$ even. It is larger than a single equitable-class allotment.
* In the connected case, take $`r=\lfloor b^{1/3}\rfloor`$ islands of common order $`s=\lfloor(1-\eta_0)b\rfloor`$ for fixed sufficiently small $`\eta_0>0`$. Make each a clique and insert a perfect matching between every pair of islands. Then $`k=1`$ and $`kr^2=o(b)`$. Its island-side degree is $`s+r-2`$; take $`t_0=b-(s+r-2)`$, a positive fraction of b for large b. Use any fixed $`\eta<\eta_0`$ for the shorter-island size margin.

The target cap is exactly b at the island vertices and respected everywhere. In both examples $`L=o(\gamma^6n)`$. The upper-cut hypothesis of the transfer follows from the core spectral norm and the fact that at most $`O(bL)`$ incidences involve islands: dividing this last bound by $`(b/n)|W||T|`$ on eligible rectangles gives $`o(\gamma^2)`$. Changing the core order to n in the mean contributes only $`O(L/n)`$ relatively; degrees added to the core raise the degree-centered upper allowance. Core neighborhoods are sparse by the circulant's norm. An a-regular source yields actual BEC degree-product equality, and the theorem in fact packs any source of that cap.

## Audit and scope

The first argument uses Brandt only for the forest selected from two independent classes and keeps the chosen source classes disjoint across islands. The second uses a Markov deletion of entire classes followed by a separate deletion of vertices with high degree into the selected union, and checks both directions of a within-island swap. After either prepacking, the fixed-contributor and cut argument in the attached-island theorem handles all edges to the core. Islands that are simultaneously oversized and mutually connected still require another argument. No unrestricted BEC or priority claim.
