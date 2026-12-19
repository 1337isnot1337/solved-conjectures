# Bollobás–Eldridge–Catlin: linear positive deviations with small deficits

**Status:** Proved exact-product packing for the structured profiles below. No neutral-part hypothesis, no minimum size of either sign class, and no complement matching capacity beyond the mandatory pairs. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let both degree caps be N−1, and let both graphs have order $`N^2-1`$. Suppose each graph has a partition into N parts. Fix an integer $`s\ge1`$ and assume $`N\ge256s^2`$. Every negative deviation from N has magnitude at most s, but every positive deviation may be as large as $`N/(64s)`$. If both exterior maximum degrees are at most $`cN/s`$ for a sufficiently small absolute positive c, the graphs pack. For fixed s the allowed positive deviations and exterior degrees can both be linear in N.

## Route the double cells

Write $`U_H,U_F`$ for the positive-deviation sums in the two graphs, and put $`R=U_H+U_F+1`$. Each deficit total is one larger than its positive total. In particular $`U_H,U_F\le Ns-1`$. Choose the mandatory nonedge pairs in each positive part by the [elementary complement matching argument](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md). It applies since the internal complement has minimum degree at least the positive deviation and each deviation is at most N/16.

If $`R<N/4`$, each graph has at most $`2U+1\le2R-1<N/2`$ nonneutral parts. The [two-sided neutral-carrier argument](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) therefore applies: the neutral count exceeds N/2, dominates four times every deviation, and its carrier loads are at most $`4s`$. The assumed exterior bounds meet that argument by choosing c small enough.

If $`R\ge N/4`$, use the greedy two-orientation construction of the [sign-free forced-carrier theorem](https://github.com/1337isnot1337/solved-conjectures/blob/75272fcbe05140de9329fb1f6b237e956b4fa621/research/bec-sign-free-forced-carriers.md). Here the routing degrees themselves are enough: set $`k_H=\max(1,\lceil2U_H/N\rceil)`$ and $`k_F=\max(1,\lceil2U_F/N\rceil)`$, each at most 2s. First color H pairs into the N target columns, then F pairs into the N source rows. Each step forbids fewer than N/2 saturated carriers and at most $`N/(64s)+2cN/s`$ further colors for same-part or exterior edges. The F step additionally forbids at most $`k_H\le2s\le N/8`$ occupied cells in its column. For small c there is always an available carrier. This gives disjoint double orientations, at most $`2k_H`$ H pins per column and at most $`2k_F`$ F pins per row; each carrier's pins form an independent set in their graph.

## Split the deletion demands from the forbidden degrees

For each row the deletion degree is its negative deviation plus the number of F doubles arriving there; columns use their negative deviation and incoming H doubles. Both totals are R. Thus the deletion maxima X,Y are at most 3s. On the other hand a forbidden cell is one of either orientation, so the row and column forbidden maxima P,Q can be much larger, but are at most $`N/(64s)+2s`$.

The [forbidden-cell flow lemma](https://github.com/1337isnot1337/solved-conjectures/blob/b6a9e264aba3b8dd0e8f7e22c9bf24d14eb352f4/research/bec-mixed-grids-without-neutral-parts.md) requires $`X(Q+Y)+Y(P+X)\le R`$. Unlike a uniform maximum on all four degrees, this split bound grows only linearly with the large positive deviation:

~~~math
X(Q+Y)+Y(P+X)\le 6s\bigl(N/(64s)+5s\bigr)
             =3N/32+30s^2\lt N/4\le R .
~~~

The strict inequality follows from $`N\ge256s^2`$. Hence the deletions avoid all double cells and produce the intended row and column counts. Every resulting double carries the required nonedge of its designated side.

The [two-sided pin conflict audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) applies to these carriers. The load is at most 2s, no position pins both sides, and the exterior bounds are small multiples of N divided by the load. Its only free-pool requirement is the same reciprocal-size bound, because the free pool size in a positive part of order N+d is N−d, and in other parts it is their full size. Thus the graphs pack.

For example, fix $`s=1`$ and an integer $`p\ge128`$, let $`N=p(d+1)+1`$ with d growing, and in each graph take p parts of deviation +d and N−p parts of deviation −1. The total deviation is −1. These profiles have no neutral parts and only a fixed number of positive parts. The corridor condition of the [opposite-sign theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8f9e1652f909a236e789f082e0f9ea3e1bc0efe3/research/bec-opposite-sign-carriers.md) fails in either orientation for large d because the positive sign class is too small. The theorem here still applies.

**Attribution.** Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. Classical inputs are integral bipartite flow and [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for their general asymptotic threshold and exact bounded-cap case. The restricted graph classes here do not imply unrestricted BEC. A targeted primary-source check did not settle priority.
