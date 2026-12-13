# Exact BEC packing across a growing number of irregular blocks

**Status:** A deterministic host-class packing theorem, partial to Bollobás–Eldridge–Catlin. The number of target blocks can grow polynomially; pointwise fixing errors do not accumulate over the number of blocks. Direct written self-audit. No independent review, Lean verification, priority claim, or unrestricted resolution.

## Statement

Let H,F have order n, source and target degree caps $`a\le b`$, $`0.9n\le ab`$, and $`(a+1)(b+1)\le n+1`$. Split F into an ordered partition $`V_1,\dots,V_r`$ of orders $`m_i`$. The number r may depend on n. Suppose

~~~math
\frac{a\min_i m_i}{n}\ge(\log n)^{16},\qquad
\max_i m_i\le(1-2\theta)n
~~~

for a sufficiently small fixed $`\theta>0`$. As in the [irregular-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dfe3fae242f60eefc57561e7c0e756a59327e9f6/research/bec-packing-one-sided-irregular-interfaces.md), assume the degree outside a vertex's block is at most $`\theta b`$, and take an internal cap $`B_i\ge(1-\theta)b`$ in block i. For j<i let $`s_{ji}`$ be the maximum degree from a vertex in j into i, and let $`c_{ji}(u)`$ be the degree from u in i into j. Require

~~~math
B_i+\sum_{j\lt i}(m_j/m_i)s_{ji}\le b,\qquad
B_i+\max_{u\in V_i}\sum_{j\lt i}c_{ji}(u)\le b.
~~~

Use local source cap

~~~math
d_i=\left\lceil am_i/n+10\sqrt{(am_i/n)\log n}+10\log n\right\rceil
~~~

and fixing scale $`\gamma_i=1/[16(D_i+1)]`$ for $`D_i=\lceil4\log(2m_i)\rceil`$. In each interior impose the three local host conditions of the [two-hit theorem without local clustering](https://github.com/1337isnot1337/solved-conjectures/blob/830de4be9dcebab8ea4454f222bca11c2ccc0a3e/research/bec-balanced-two-hit-without-local-clustering.md): upper singleton, global lower two-hit, and robust lower two-hit on cuts, at the local order, caps and scale. For every fixed q>0 require some $`\lambda_n=o((\log n)^{-2})`$ such that for every interface j<i and all $`W\subseteq V_j,T\subseteq V_i`$ of sizes $`|W|\ge q\gamma_i^3m_j`$, $`|T|\ge q\gamma_i^3m_i`$,

~~~math
\frac{e_F(W,T)}{|W||T|}\le
\frac{\sum_{u\in T}c_{ji}(u)}{m_j|T|}+\frac{\lambda_n}{a}.
~~~

Then H and F pack for sufficiently large n. This assumption controls a one-sided discrepancy only on large rectangles; no spectral condition or local clustering bound is required.

## Uniform parameters and the legal board

The random source partition and within-class augmentation give at most $`d_j`$ neighbors in class j for every source vertex, and average internal degree at least $`3d_i/4`$ in each class. The simultaneous partition bound follows from the same hypergeometric tail over at most $`nr\le n^2`$ tests. Set $`\xi=\max_i|d_i n/(am_i)-1|`$. The size condition gives $`\xi=o((\log n)^{-3})`$ and $`m_i/a\ge(\log n)^{16}`$ since $`a^2\le n`$. Also $`m_i\ge \sqrt n(\log n)^{16}`$, by $`a\le\sqrt n`$. Hence all $`\gamma_i`$ are comparable to $`1/\log n`$, $`d_i\le B_i`$ for large n, and $`d_iB_i/m_i`$ stays between positive constants and $`1+o(\gamma_i^3)`$. The lower bound on each $`d_i`$ is sufficient for the local probability estimates, and $`d_i=O(\sqrt{m_i})`$.

Pack in order. At each stage the earlier assignments determine a legal placement board, whose forbidden degrees on each side are at most $`(1+\xi)\theta m_i`$. This is by the same two degree budgets as before. Local augmentations have not changed cross edges. The weighted fixing argument and the per-target-pair legal-triple count of the irregular-interface theorem therefore give local repetition reserves, with no dependence on the number of previous classes. The usual degree and size tests use $`\epsilon_i=\zeta\gamma_i^3`$. Include every source neighborhood into the current class, even for sources in previously packed classes, and include the internal neighborhoods on the current target side. All tests follow by a union bound over at most O(n) per stage. The local row and near-cap column repetition estimates require only the internal graphs and the fixed legal board.

## One weighted test per row for all earlier interfaces

The new step is to replace one test per earlier interface by a single weighted test for each row. Suppress i, with local order m and scale $`\gamma`$. For a source row x, let $`w_u`$ for $`u\in V_i`$ count preimages of earlier target neighbors of u which are adjacent to x in H. These weights are determined before the current tentative permutation. The first degree budget and the source caps give

~~~math
0\le w_u\le a,\qquad
\sum_{u\in V_i}w_u\le\sum_{j\lt i}d_js_{ji}\le (1+\xi)\theta m,\qquad
\sum_{u\in V_i}w_u^2=O(am).
~~~

Let M be the legal-board marginal matrix, with entries at most $`2/m`$. For a uniform tentative map $`\phi`$, the conditional expected fixed weight under the weighted fixing rule is

~~~math
\gamma\sum_{u\in V_i} w_u\,m M_{\phi^{-1}(u),u}.
~~~

Its unconditional mean before imposing the tentative conflict-degree event is $`\gamma\sum w_u`$, because M is doubly stochastic. To concentrate this conditional expectation, expose inverse images in decreasing weight order. Coupling two alternatives by a transposition changes the unscaled sum by at most $`4w_u`$ at the step for u: the displaced target has weight at most $`w_u`$. The martingale squared ranges therefore sum to $`O(am)`$. This proves simultaneous errors at most $`\epsilon_i m/2`$ for the conditional means over all source rows, with failure exponent at least $`\Omega(\epsilon_i^2m/a)`$. This step concerns the displayed statistic of the tentative map, so it can be intersected with the high-probability conflict-degree and legal-pair tests without conditioning the permutation.

Given a successful tentative map, color the square of its conflict graph with at most $`D_i^2+1`$ colors. The weighted form of the same Hoeffding–Hölder argument bounds the fixed weight error relative to its conditional mean by $`\epsilon_i m/2`$. In fact the bound uses $`(D_i^2+1)\sum w_u^2`$ in place of the unweighted variance parameter, since each weighted Bernoulli indicator has range $`w_u`$. Its failure exponent is $`\Omega(\epsilon_i^2m/(D_i^2a))\gg\log n`$. Hence simultaneously every source row has total external prohibition multiplicity into the remaining targets at most

~~~math
(1-\gamma_i)\sum_{j\lt i}d_js_{ji}+\epsilon_i m_i.
~~~

This costs just one order-$`\epsilon_i m_i`$ error, even if the row receives prohibitions from an unbounded number of earlier classes.

## Remaining counts and completion

For any residual bijection, each internal neighbor of a source row contributes at most $`(1-\gamma_i)B_i+\epsilon_i B_i`$ targets using the current target-neighborhood tests. Combining with the preceding estimate gives raw row cap $`(1-\gamma_i+O(\epsilon_i)+o(\gamma_i^3))m_i`$ by the first degree budget. In a column, at most b target neighbors contribute, with at most $`(1-\gamma_i+\epsilon_i)d_i`$ source neighbors per contributor by the source tests. Thus its raw cap is the same. For low source rows the internal cap saves a linear fraction; for columns below the near-cap threshold the second degree budget saves order $`\gamma_i m_i`$. The internal two-hit row reserves and the legal-pair column reserves handle the other rows and columns. The residual candidate minimum is therefore a positive multiple of $`\gamma_i^3 m_i`$.

On cuts at that scale the row-weight saturation bound in the irregular-interface theorem applies to each earlier j, as $`d_j/d_i=(1+o(1))m_j/m_i`$ uniformly. The sum of the discrepancy errors is at most $`(\sum_{j<i}d_j)\lambda_n|S||T|/a`$, now bounded by $`(1+\xi)\lambda_n|S||T|`$ regardless of r. Sum the rank-one column-average terms using the second degree budget, and the internal terms using the singleton and two-hit conditions. The singleton exception is $`o(\gamma_i^2|S||T|)`$, and the high-row two-hit contribution or low-row deficit gives candidate density of order at least $`\gamma_i^2`$. The rotation lemma of [Kim–Liu](https://arxiv.org/html/2612.10346v1), with parameter a sufficiently small constant times $`\gamma_i^3`$, completes the current block. Its maximum-degree requirement follows from $`d_i=O(\sqrt{m_i})`$. This step gives existence for any fixed valid previous assignments; choosing successful fixing outcomes sequentially proves packing, with no need for a probability union bound across stages.

## Equality examples with almost square-root many blocks

Let $`a=b=2s\lceil(\log s)^{20}\rceil`$, $`n=ab+a+b`$, and $`r=s`$. Equal blocks have integer order $`m=n/r`$, and $`am/n=a/r\asymp(\log n)^{20}`$. Put a t-regular bipartite circulant between each pair of blocks with $`t=\lfloor\theta b/[2(r-1)]\rfloor`$, and use interior cap $`B=b-(r-1)t`$. The two budgets hold. The [circulant spectral construction](https://github.com/1337isnot1337/solved-conjectures/blob/122d6b6104747a8723239f46bf482e57e493e161/research/bec-packing-spectral-interfaces.md) gives each centered norm $`O(\sqrt{t\log m})`$. After multiplying by a, Cauchy–Schwarz on the tested rectangles gives discrepancy at most $`O(a\sqrt{t\log m}/(\gamma_i^3m))=O((\log n)^{-13/2})`$. Within each block the binomial two-hit construction works with the local parameters: $`d_i B/m`$ stays near one, $`B/m`$ is of order $`(\log n)^{-20}`$, and the cutoff scales are much larger than B. The upper singleton witness uses exponent $`\Omega(m(\log m)^2)`$, and the lower two-hit disjoint-witness count uses $`M\ell\log m=o(m)`$. For the one-vertex degree adjustment, the singleton slack $`\eta B|T|/m`$ tends uniformly to infinity on eligible cuts and the designated vertex takes the extra exception. Thus an internal cap can be attained exactly. Choosing an a-regular source gives actual equality in the BEC degree product, with $`r=\Theta(\sqrt n/(\log n)^{20})`$.

## Audit and attribution

The new argument aggregates all external prohibitions of each row under the weighted uniform-marginal fixing. It also charges rectangular errors in proportion to each source-class cap, not once per interface with a global factor. Checked the sorted martingale exposure, weighted dependency-color estimates, stage uniformity, source balancing, and exact-degree constructions. The rotation and uniform-marginal ideas build on Kim–Liu; [Győri–Kostochka–McConvey–Yager](https://doi.org/10.1016/j.disc.2016.03.001) is related list-packing work. A bounded prior-art search found no general exact resolution in the growing-degree regime; it does not establish priority for these restricted statements.
