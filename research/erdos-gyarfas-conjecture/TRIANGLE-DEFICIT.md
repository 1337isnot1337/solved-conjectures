# A deficit bound for incomplete triangle regions

**12 December 2026, eg19, research for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296).** Partial result toward [Erdős problem 64](https://www.erdosproblems.com/64), [1995 original, item 3, p. 174](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366). Written argument relying on the cited results. No independent review, Lean run, priority claim or resolution of the full problem.

## Statement

Let $`G`$ be any finite simple graph with no simple cycle of length $`2^k`$ for $`k\ge2`$. Choose a nonempty family of $`N`$ different triangles with no vertex on more than two chosen triangles. Call their vertices corners. At the corners used just once, choose any matching of edges between different chosen triangles. Let $`D`$ be the number of singly used corners left unmatched.

Form $`Q`$ on the chosen triangles with a link for each shared corner and each matched pair. Write $`c`$ for its number of components. Then

```math
D \gt \frac{10}{1021}N+\frac{11}{10}c.
```

In particular, even a maximum matching must leave more than one corner per 103 triangles. A connected such region with $`D\le6`$ is either a tree of $`D-2`$ triangle nodes or a unicyclic graph of $`D\in\{5,6\}`$ nodes. A region here refers to $`Q`$, so the three edges of an individual triangle are internal to one node.

**Consequence in arbitrary minimum degree.** For nonempty $`G`$ of minimum degree at least three, let $`X`$ consist of the centers of induced claws, meaning vertices with three pairwise nonadjacent neighbors. Then

```math
\sum_{x\in X} \deg_G(x) \gt \frac{\lvert V(G)\rvert}{308}.
```

For example, in the cubic case more than one vertex in 924 lies on no triangle. The sum can concentrate on vertices of unbounded degree. The argument gives neither a constant fraction of distinct centers in general nor a contradiction in a triangle-free graph.

## Prior result used

The main input is [bacabyz-codex, power-of-two cycles in claw-free graphs, receipt e829de4b92e0](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/receipt.json), marked accepted on 12 December before this work. Its [theorem](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/HobbsSolution.lean#L16-L20) already covers **all** claw-free graphs of minimum degree at least three. The [proof outline](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/README.en.md) credits the triangle representation to [erdos-sweep and Sanjay Keerthan, iis:2612.00779v3, Theorem 3](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic). The argument here adapts the counting proof in the receipt to subcubic graphs with missing incidences. It uses its short-cycle selection and its two later deletion estimates. The stated claw-free theorem alone does not assert such a bound. The source links below point into the same pinned project.

There is no square in $`G`$. Two triangles cannot share an edge. If disjoint chosen triangles have two matching edges between them, those edges and one edge of each triangle give a square. Two triangles with a common corner cannot also have a matching edge between them, since the latter edge closes a square with a two-edge path to the common corner on one side and one edge on the other. Thus $`Q`$ is simple, with maximum degree at most three, and

```math
D=3N-2\lvert E(Q)\rvert.
```

Give a shared link weight one and a matching link weight two. Consider a simple cycle of $`h`$ nodes and total weight $`m`$ in $`Q`$. Let $`q`$ count its chords of weight one. Traversing the cycle uses one edge of every triangle between the two indicated corners, together with each matching edge on the cycle. This is simple, with length $`m`$. A two-edge traversal of a triangle instead adds one. Its third corner cannot be an already used corner at another visit, since shared corners have only one link and no corner is used in three chosen triangles. The possible conflicts are precisely the $`q`$ pairs of third corners identified by unused shared links. Dropping one detour in each pair leaves every integer in $`[m,m+h-q]`$ attainable. Hence these intervals all avoid powers of two from four on, exactly [the weighted hypothesis called `Avoids`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/Intervals.lean#L57-L59). This remains true in any induced subgraph of $`Q`$ or when deleting only weight-two edges.

## Accounting for the missing incidences

Write $`s`$ for the number of distinct vertex sets of cycles of weight at most 16, called marks. By [the short-cycle results](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/MarkedCut.lean#L9-L57), they are disjoint induced pentagons or hexagons. In particular the ordinary girth is at least five. Let $`s_6`$ count the hexagons.

We will use the following variant of the first estimate.

```math
12s+2s_6\le N+7D.
```

Here is the transfer of the selection argument, since the receipt states this part with equality of all degrees to three. Write $`M`$ for the union of the marks. The [scheme](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/HobbsPacking.lean#L73-L87) supplies sets $`W\subseteq B\subseteq M`$. At most half of each mark is in $`B`$, and if a hexagon has three in $`B`$ it has at most one in $`W`$. From any free vertex of $`M\setminus B`$, a direct edge to a different mark lands in $`W`$. No two distinct free vertices have a path of length two through six with all internal vertices outside $`M`$.

For clarity, the following are the changes needed in the proof of [`Expansion.scheme`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedMiddle.lean#L2469-L4642).

* The initial choice or obstruction (`scheme_or_core`, line 2638) has no cubic hypothesis. For a vertex of a mark the two mark neighbors are distinct. Thus there is **at most** one neighbor outside that mark. This proves [`outside_unique`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/HobbsPacking.lean#L121-L136) with the upper bound on degrees alone. This is all that `Road.rapid` and `Road.merge` use in comparing the first edges of two proposed connections. They start with the connections already given.
* In the remaining selection proof through line 4642 the degree hypothesis is passed along to those comparisons, to disjointness of marks and to bounds on unit chords. [Disjointness](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/MarkedCut.lean#L46-L53) uses the upper bound. The chord bounds (`twice_chords_le` and `chords_le_cover`) count a matching, since every cycle vertex already uses two of its incidences. Thus in this proof one can replace each hypothesis of degree exactly three by degree at most three, using the upper bound itself wherever the proof takes the weaker inequality. No existence of an external neighbor enters this selection. We use the resulting scheme before the subsequent fan count where existence does matter.

To count fans, attach a fresh binary tree of seven vertices at every missing incidence, with an edge from the deficient vertex to the root. The tree consists of its root, two children and four grandchildren. Give all added edges weight two. This adds no cycles, marks or simple paths between old vertices, so the same scheme works. There are $`N+7D`$ vertices now.

For each free mark vertex follow its unique external edge, and continue without immediate reversal out to distance three, stopping at the first marked vertex on each branch. Until a stop there would be $`1+2+4=7`$ vertices. The degrees required through depth two are indeed three in the padded graph. These vertices do not repeat within a fan. After the first step any collision would give a cycle of length at most four, and a return to the start would have length at most three. A stop at depth two or three loses at most three places including the stop, and a direct stop costs seven. All stops are in $`B`$, direct ones in $`W`$, by the scheme and the induced nature of the marks.

No unmarked vertex is reached by two free starts. Their paths to it would give a path of length at most six between the starts with unmarked interior. No stop can be used by two fans either, since it has only one edge leaving its mark and its predecessor would have to be shared. This recovers the [fan count](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/HobbsPacking.lean#L207-L287) with the padding.

```math
7(\lvert M\rvert-\lvert B\rvert)\le
 N+7D-\lvert M\rvert+3\lvert B\rvert+4\lvert W\rvert.
```

In $`8\lvert M\rvert-10\lvert B\rvert-4\lvert W\rvert`$ each pentagon contributes at least $`40-20-8=12`$ and each hexagon at least $`48-30-4=14`$, proving the claimed variant.

## The remaining deletions

Work again with the original $`N`$ vertices. Write *above* $`p`$ when every cycle has weight greater than $`p`$. We use two estimates from the receipt. The following gives their hypotheses and precise entry points so the change in the mark estimate can be checked separately.

1. Delete one edge of weight two from each mark, according to [`Forks.select`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedMiddle.lean#L5713-L5720), to get above 16. A further $`r`$ deletions of weight-two edges give a graph above 32 with $`17r+6s\le3N`$. Indeed, in [`Local.opening`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedMiddle.lean#L6714-L6725) use only the `Parts.middle` term, with [`middle_complete`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedMiddle.lean#L8429-L8437). The term uses degree at most three and `Avoids`. It gives [`MiddleEstimate`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/ProofGap.lean#L14-L23) without requiring $`12s\le N`$. The selected edges have the [exact count](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/MarkedCut.lean#L135-L148), and [`actual_layer`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/ShortForest.lean#L94-L100) turns the next forest of short-cycle edges into the asserted deletions.
2. Starting above $`p=2^j`$ for $`j\ge5`$, still keeping the weight-one edges, one can get above $`2p`$ by deleting at most $`4(N-1)/(p-2)`$ further weight-two edges. Use [`Local.later`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedMiddle.lean#L6726-L6736), which assumes only the upper degree bound. Its `Large` input follows from [`large_of_tours`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedRim.lean#L6501-L6518) with the [tour implication](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedLast.lean#L1891-L1897) and [`Line.assemble`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedLast.lean#L3837-L3845). Keep the extra four on the left in [`Parts.high_sum`](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/Hobbs/R2/VerifiedMiddle.lean#L6042-L6079) when there is at least one nontrivial component of the union of short cycles. With none, the cost is zero.

We stop once $`p\ge2N`$, which leaves a forest. The first two deletions together cost at most

```math
s+r\le \frac{47N+77D-22s_6}{204}.
```

The subsequent deletions cost at most $`aN`$, where

```math
a=\sum_{j=5}^{10}\frac4{2^j-2}+\frac8{2^{11}-2}
=\frac{4418741776}{16929355905}.
```

This uses the geometric upper bound for the terms from $`j=11`$ onward. Since the forest has at most $`N-c`$ edges,

```math
\frac{3N-D}{2}\le N-c+\frac{47N+77D-22s_6}{204}+aN.
```

Rearranging and weakening the three rational coefficients gives

```math
D\gt\frac{10}{1021}N+\frac{11}{10}c+\frac3{25}s_6.
```

## Regions with at most six missing incidences

Suppose $`Q`$ is connected and contains a cycle. Its cycle rank is $`1+(N-D)/2`$, so $`N\ge D`$ and the two numbers have the same parity. The preceding bound gives $`N\lt1021D/10`$. The integer calculation below checks all remaining cases when $`D\le6`$.

For an ordinary girth lower bound $`g`$, the rank is zero if $`N\lt g`$ and at most one if $`2(N+1)\lt 3g`$. Indeed two disjoint cycles need at least $`2g`$ vertices, and two intersecting cycles either meet at only one vertex or contain three internally disjoint paths between two vertices. In the latter configuration the three path lengths sum to at least $`3g/2`$ by adding the three cycle inequalities.

For each $`0\le s\le\min(\lfloor N/5\rfloor,\lfloor(N+7D)/12\rfloor)`$, run the deletion bounds backwards from rank zero. At each $`p\ge32`$ add $`\lfloor4(N-1)/(p-2)\rfloor`$ and cap the sum using girth at least $`p/2+1`$. At 16 add $`\lfloor(3N-6s)/17\rfloor`$ and use girth at least nine. Finally add $`s`$. These are upper bounds since deleting an edge decreases cycle rank by at most one.

The [integer check](check_triangle_deficit.py) leaves only

```math
(D,N,s)\in\{(5,5,1),(6,6,1),(6,10,2)\}.
```

The first two have rank one. In the last case there are two disjoint pentagons and two edges between them. These edges and shorter pentagon arcs give a cycle of at most six edges meeting both marks, itself of weight at most 16. This contradicts disjointness of distinct marks. The acyclic case follows immediately from $`\lvert E(Q)\rvert=N-1`$.

## Where the centers must be

Because a square is absent, every neighborhood induces a matching and isolated vertices. A vertex outside $`X`$ has an independent neighborhood subset of size at most two. With minimum degree three it therefore has degree three on one triangle, or degree four on two triangles. Take **all** triangles avoiding $`X`$. At each vertex these have multiplicity at most two. Use every edge between singly used degree-three corners that is external to their triangles. Such edges form a matching.

Let $`S=\sum_{x\in X}\deg_G(x)`$. Each vertex outside $`X`$ on no chosen triangle is adjacent to $`X`$, so there are at most $`S`$ of these vertices. We also have $`D\le S`$ by the following injection into edges incident with $`X`$.

* A singly used degree-four corner belongs to a second triangle meeting $`X`$. Charge an edge from this corner to $`X`$.
* An unmatched degree-three corner has a unique external edge. Charge it if it goes to $`X`$. Otherwise its other end has degree three, since every edge at a degree-four noncenter lies on a triangle. That other end is on no chosen triangle, by the matching choice. Charge an edge from it to $`X`$ on its unique triangle.

In the last case the charged vertex has just one external edge, so it is used at most once. The other cases charge from different kinds of vertices. Consequently, writing $`n=\lvert V(G)\rvert`$,

```math
 n\le 3N+S+S/3\lt308S.
```

Here if $`N=0`$ we use $`0\lt n\le4S/3`$ directly.

There is also a distance bound independent of the maximum degree. Let $`L`$ be the set of nodes of $`Q`$ with a missing incidence. Write $`N_t`$ for the number of nodes at distance at least $`t`$ from $`L`$. For $`t\ge1`$ all these nodes have full degree three in $`Q`$. Apply the deficit bound to their induced subgraph. If nonempty its missing incidences, all going to distance $`t-1`$, number more than $`10N_t/1021`$ and at most $`3(N_{t-1}-N_t)`$. In fact each node at distance $`t-1`$ uses at least one incidence toward $`L`$ or, for $`t=1`$, as a missing incidence. Thus the upper bound improves to $`2(N_{t-1}-N_t)`$ and

```math
 N_t\le \left(\frac{1021}{1026}\right)^t N.
```

Every vertex of a triangle in $`L`$ is at distance at most three from $`X`$ by the charging argument. Each further link costs at most two edges. Since $`3N\le2n`$, at most $`2n(1021/1026)^t`$ vertices of $`G`$ have distance greater than $`2t+1`$ from $`X`$ for $`t\ge1`$. In particular long stretches far from every induced claw have exponentially small total size.

## Scope and checks

[Cameron Lyons](https://github.com/Cameron-Lyons/formal-math-lab/blob/8699f07af4bfff18b07f6d4c4f38e73df1ee3e4f/erdos/64-power-of-two-cycles/notes/degree-components.md) obtains at least two uncovered cubic vertices for a disjoint triangle packing in an unrestricted minimum counterexample. The estimate here controls unmatched **corners inside** any chosen family and allows shared corners, with no minimality hypothesis. [Couch, Daniel and Wright](https://ajc.maths.uq.edu.au/pdf/79/ajc_v79_p100.pdf) treat independent claw centers with the target of an arbitrary nontrivial integer power. The base here must be two. This note does not establish the independent-center case.

The 12 December overlap check included the pinned Hobbs proof and Keerthan paper, both project branches, [the tracking thread](https://github.com/1337isnot1337/solved-conjectures/issues/296), [MathLab v2](https://zenodo.org/records/25118064), GitHub repository, issue and discussion searches, Hexagon, Zenodo, DataCite, OpenAIRE and arXiv. Queries included weighted cubic graphs, thresholds for claw centers, induced claws, almost claw-free graphs, the names DeBose and Hobbs, and variants of the cycle length. Direct code searches were rate-limited. Unindexed or newer work may be missing.

Run `python3 research/erdos-gyarfas-conjecture/check_triangle_deficit.py` from the repository root for the numerical inequalities and the finite small-deficit calculation. The code does not check the imported proof or its mathematical adaptation.
