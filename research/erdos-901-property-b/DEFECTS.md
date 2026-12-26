# How many edges can the greedy coloring miss?

Wade Davis and OpenAI Codex · 26 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Research candidate awaiting independent review.** The [published square-root bound](https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS.md), called **Rounds** below, rules out obstructions up to one small constant times $`2^n\sqrt n`$. What happens for an arbitrary fixed constant? The following argument would bound the number of surviving monochromatic edges by a constant and spread the possible defects over many different edges. It gives no way yet to eliminate all of them. The order suggested by [Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) remains open.

## A common set of orders

Let $`V`$ be finite and let $`\mathcal A`$ consist of $`m`$ distinct $`n`$-sets on $`V`$. Given a permutation of $`V`$, process the vertices in order, giving a vertex the positive sign unless this completes a positive edge of $`\mathcal A`$. Call an $`n`$-set missed if all its vertices end up negative. A test set need not be an edge. Write $`u`$ for the uniform distribution on permutations.

**Claim.** For all sufficiently large $`n`$, uniformly in $`V`$ and $`\mathcal A`$, there is a set $`G`$ of permutations with $`u(G)\ge0.95`$ such that for every $`n`$-set $`F\subseteq V`$,

```math
 \Pr_u(F\text{ missed}\mid G)\le C_0 D,\qquad
 D=\frac{m}{n4^n},\quad C_0=2\cdot10^{25}.                            \tag{1}
```

The same $`G`$ works for tests chosen after $`G`$ is specified, before drawing the order. If $`m=0`$ take every permutation. Henceforth assume $`m>0`$.

**Why restrict the orders?** Take disjoint sets $`L_0,F`$ of sizes $`n-1,n`$ and the $`n`$ edges $`L_0\cup\{x\}`$ for $`x\in F`$. For $`n\ge2`$ the first vertex of $`F`$ is negative exactly when all of $`L_0`$ precedes it. Then all of $`F`$ is negative. Thus under the unrestricted uniform law,

```math
 \Pr_u(F\text{ missed})=\binom{2n-1}{n}^{-1}
 \sim 2\sqrt{\pi n}\,4^{-n}.
```

Here $`D=4^{-n}`$, so no absolute constant suffices under the unrestricted uniform law.

## Reduction to weighted tests

Give every vertex an independent uniform rank on $`[0,1]`$ and sort. Ties have probability zero. Allow also an independent offset for a grid. For each probability measure $`\mu`$ on the $`n`$-sets let

```math
 Z_\mu=\sum_F\mu(F)\mathbf1_{\{F\text{ missed}\}} .
```

We will construct an event $`H_\mu`$ in this enlarged space satisfying

```math
 \Pr(H_\mu)\ge0.98,\qquad
 \mathbb E[Z_\mu\mathbf1_{H_\mu}]\le6\cdot10^{24}D .                   \tag{2}
```

This suffices. The order law conditional on $`H_\mu`$ belongs to the polytope of probability laws $`q`$ with $`q(\pi)\le u(\pi)/0.98`$ at every permutation. Minimize the expectation of $`Z_\mu`$ over this polytope and maximize over the test simplex. The payoff is bilinear on two compact convex polytopes, so finite minimax interchanges the extrema. By (2) a **single** $`q`$ gives every test failure probability at most $`6\cdot10^{24}D/0.98`$. Take $`G=\{\pi:q(\pi)\ge u(\pi)/2\}`$. Then

```math
 1\le \frac{1-u(G)}2+\frac{u(G)}{0.98},\qquad
 u(G)\ge\frac{0.98}{2-0.98}>0.95 .
```

On $`G`$ we have $`u(\pi)\le2q(\pi)`$. Multiplying the bound under $`q`$ by $`2/0.95`$ proves (1).

## The cuts for arbitrary family size

We give the changes to **Rounds**, using its section and equation numbers explicitly. Use natural logarithms, and put

```math
 \eta=2^{-20},\qquad l=(\eta/m)^{1/n},\qquad p_*=1-l,\qquad
 L=\log n,\quad b=\log L .
```

Exclude from $`H_\mu`$ any sample with an edge of $`\mathcal A`$ entirely below $`l`$. Its probability is at most $`ml^n=\eta`$. All vertices up to $`l`$ are then positive. If $`\lvert l-1/2\rvert\ge0.09`$, this exclusion alone suffices, since for every test the probability of all ranks above $`l`$ is

```math
 p_*^n=\frac{nD}{\eta}\left(4l(1-l)\right)^n\le D
```

for all sufficiently large $`n`$, by uniform exponential decay. Otherwise $`0.41\lt l\lt0.59`$. At scales $`a=2^{-j}\ge1/(4b)`$ with integer $`j\ge0`$ set

```math
 h_a=l(na^2)^{1/n},\qquad h=h_1 .
```

Uniformly we have $`l\lt h_a\le h\lt0.60`$, $`h-l\le2L/n`$ and

```math
 mh_a^n=\eta na^2,\qquad
 (1-h_a)^n\le\frac{D}{\eta a^2},\qquad p_*^n\le\frac{nD}{\eta}.
```

These follow from $`t(1-t)\le1/4`$. Also exclude any sample with more than $`an/256`$ edges entirely below $`h_a`$ at any scale. Markov's inequality costs at most $`256\eta\sum_a a\le512\eta`$ in probability.

Fix a test $`F`$. Write $`T_x`$ for the rank of $`x`$. Each negative $`x\in F`$ in a missed set needs a witness $`E\in\mathcal A`$ meeting $`F`$ just at $`x`$, with all its other vertices earlier and positive. As in **Rounds** §1, for each $`x`$ take the earliest completion time of such a link $`E\setminus\{x\}`$ ignoring signs, clamped to $`[l,h]`$ and set to $`h`$ for an empty link family. Call this $`b_x`$. Outside ranks determine the box $`T_x\ge b_x`$ required of all ranks inside $`F`$ on the retained event. Put

```math
 P=\prod_{x\in F}(1-b_x),\qquad R=\frac1n\sum_{x\in F}(1-b_x)^n .
```

A vertex of $`F`$ is active at $`y`$ if a link is entirely below $`y`$. There are at most $`m`$ links across this test. Integrating the expected active count against $`(1-y)^{n-1}`$ gives

```math
 \mathbb E R\le (1-h)^n+m(h-l)4^{1-n}
 \le D(\eta^{-1}+8L).
```

The next two discards are charged to **expected weighted loss**, without further restricting $`H_\mu`$. For $`P\lt R/L`$ use the ordinary conditional box probability $`P`$ and sum with weights $`\mu(F)`$. This costs at most $`D(\eta^{-1}/L+8)`$.

For $`P\ge R/L`$ sort $`b_1\le\cdots\le b_n`$ and choose the first $`k\ge\lceil n/(4b)\rceil`$ with $`n\log(1-b_k)\ge\log P+4\log(n/k)-6`$. The Jensen argument of **Rounds** §1 uses only $`R\le LP`$ and the identity $`\sum_i\log(1-b_i)=\log P`$. Choose the scale with $`an/2\lt k\le an`$. With a common independent uniform offset in $`[0,1/n)`$ let $`y`$ be the first point of the grid of spacing $`1/n`$ at or above $`b_k`$. Write $`p=1-y`$. Since $`p\ge1/3`$, the rounding loses at most $`3`$ in the logarithm, giving

```math
 P\le e^9 (k/n)^4 p^n .
```

If $`y\ge h_a`$ charge at most $`e^9 a^2 D/\eta`$ per scale after weighting. There is just one selected point for each test given its outside ranks and the offset. Otherwise at least $`k`$ vertices are active and, on the retained event, at most $`an/256`$ early edges avoid $`F`$, where early means entirely at or below $`y`$. These are the outside conditions for the terminal estimate.

## Changing the query weights

For each scale run **Rounds** §§2–3 on the support of $`\mu`$, with the same ranks at every scale. The edge family used to determine signs, links and early edges stays $`\mathcal A`$. The queried family consists of **tests**. At any prefix replace $`Y_F/m`$ everywhere by

```math
 v_F=\mu(F)Y_F,\qquad
 Y_F=p_*^{-j_F}\mathbf1_{\{\text{all queried members of }F\text{ exceed }l\}},
```

where $`j_F`$ counts the queried members of $`F`$ on this path. The root has weight one. At a node of family $`\mathcal G`$ and entry weight $`w`$ use the updated values

```math
 S=1+\frac{\sum_{F\in\mathcal G}v_F}{w},\qquad
 W_x=\frac{\sum_{F\in\mathcal G:\ x\in F}v_F}{w S}.
```

For clarity, depth is $`i`$, the sum of the positive refinement levels along the path is $`s`$, and $`q=1+j+s`$. Stop at a leaf for $`q>T=\lfloor L/32\rfloor`$. Use exactly the rounds, blocks, child prefixes and parameters in **Rounds** §2, in particular

```math
 B=10^4q,\quad J=\left\lfloor\frac{an}{128\,2^i}\right\rfloor,
 \qquad d=\frac{10^{16}q\,2^i}{an}.
```

A round queries fresh vertices with $`W_x>d`$ until none remain. It counts tests with at most $`J`$ contacts this round. For overruns the covering argument depends only on the contacts before the first excess query and on the spacing of the cumulative squared weights $`Q`$. It applies verbatim when $`Q\le B`$, since every retained miss has positive weight along its path. The prefixes used to start children are defined before looking for an overrun. Thus a counted test has at most $`an/64`$ queries in all rounds together, and each fixed path uses fresh ranks. See also the [stopping-time audit](https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS-AUDIT.md).

Here are the checks for transferring the simultaneous estimate of **Rounds** §3.

* The multiplier of $`S`$ is still $`1+W_x X`$, with $`X=\mathbf1_{\{T_x>l\}}/p_*-1`$ centered and $`2/3\le\lvert X\rvert\le1.5`$. Its range has length at most $`2.5`$. Thus the square-root supermartingale there gives the same $`\sqrt2 e^{-B/192}`$ bound for exceeding $`B`$, and the block Hoeffding bound (4) is unchanged.
* For a test with positive entry weight the endpoint ratio $`v_F^{\mathrm{end}}/v_F^{\mathrm{start}}`$ equals the corresponding $`Y_F`$ ratio. Under that tilt each fresh query in $`F`$ answers above $`l`$ and contributes at least $`2d/3`$ to the sum of $`W_xX`$. The block membership threshold and the count after omitting the first step are unchanged. The tilted small-sum bound is therefore $`e^{-2500(q+r)}`$ at level $`r`$. Summing it with the entry weights, whose sum is $`w`$, gives the same expected child weight bound $`we^{-2500(q+r)}`$ on the small-sum event.
* Markov's inequality and the label count in **Rounds** §3 now give probability at least $`0.99`$ that every expanded round stays within $`B`$ and every child weight is at most $`we^{-400(q+r)}`$. Intersect this event with the two earlier probability exclusions to define $`H_\mu`$. Its probability is at least $`0.99-513\eta>0.98`$.

Every reached node on this event has $`w\le e^{-400s}`$. Keep only this **entry** condition when estimating its contribution, without conditioning on $`H_\mu`$. At a leaf the conditional expected weight in the original measure $`\mu`$ of tests entirely above $`l`$ is $`p_*^nw`$. Since $`s\ge q/2`$ for leaves at large $`n`$, their combined cost is at most

```math
 \frac{nD}{\eta}\sum_{q>T}4^qe^{-200q}=o(D).
```

## Terminal estimates

Fix an expanded label and a grid point $`l\le y\lt h_a`$. Given the terminal history and outside ranks, a counted test contributes at most $`e^9(k/n)^4p^n v_F`$, by the box calculation of **Rounds** (5). Retain the outside conditions and the selection of this cut and scale. At least $`k/2`$ active vertices are unqueried. Redrawing the ranks in $`F`$ under their ordinary conditional laws makes at least $`k/8`$ of those vertices early with probability at least $`1/2`$, by independence and $`y>0.4`$. We may pay a factor two and count only these successful redraws. After averaging, the ordinary sample can be shared across all tests.

Let $`D_F`$ count early edges containing a queried member of $`F`$. For each $`E\in\mathcal A`$, **Rounds** (6) applies to any $`n`$-set test $`F`$ because it uses only the first common query. Before this step the product of the two likelihoods is a martingale, at this step its mean multiplier is $`\rho=(y-l)/(yp_*)=O(L/n)`$, and later it is a supermartingale. Thus $`\mathbb E[Y_F D_F]\le my^n\rho`$, dropping the entry and terminal restrictions. Charging $`D_F>an/256`$ costs at most

```math
 512 e^9\,p^n\frac{my^n\rho}{an}\sum_F\mu(F)
 \le512e^9 D\,\rho/a .
```

This sums to $`o(D)`$ over $`O(L n^{1/20})`$ label and grid point pairs since $`1/a\le4b`$.

For the remaining successful redraws write $`A_y`$ for the early vertex set. Form $`U`$, the number of early edges, and $`m_x`$, the number through $`x`$, **only from** $`\mathcal A`$. Define

```math
 \gamma_x=\frac{n m_x(U-m_x)}{(n+U)(n+U-m_x)},\qquad
 \Gamma(A_y)=\sum_x\gamma_x .
```

There are at least $`k/8`$ edges with distinct singleton contacts in $`F`$, so $`U\ge k/8`$ and $`U-m_x\ge k/16`$ for $`x\in F`$. At most $`2an/256`$ edges avoid all unqueried members of $`F`$, by the disjoint-edge condition and the bound on $`D_F`$. Hence the unqueried members have total incidence at least $`U/2`$ and total $`\gamma_x`$ at least $`k^2/(306n)`$ by **Rounds** §4. This calculation never requires $`F\in\mathcal A`$.

The total weight of tests through each unqueried vertex is at most $`wSd`$ at termination. Sum the last inequality against $`v_F`$, using $`(k/n)^4\le a^2(k/n)^2`$. Including the redraw factor gives the following replacement for **Rounds** (7), with no factor $`m`$ from the test side,

```math
 612 e^9\,p^n\frac{a^2 d}{n}\,
 \mathbb E\left[\mathbf1_{\{\text{reached},\,w\le e^{-400s}\}} w S\Gamma(A_y)\right].
```

Conditional on the starting history, $`S-1`$ is a convex combination of the same terminal likelihood ratios as before, with coefficients $`v_F^{\mathrm{start}}/w`$. Under each ratio a fresh queried rank in $`F`$ changes from $`t`$ to $`l+p_*t`$, with all decisions using the new answers. This only shrinks $`A_y`$. The nested-set comparison in **Rounds** §5 gives an upper bound of $`3 e^{-400s}\mathbb E\Gamma(A_y)`$ for the displayed expectation by averaging over entry histories. The derivative identity in that section, applied to $`\mathcal A`$, gives

```math
 \int_l^h y^{-n}\mathbb E\Gamma(A_y)\,\frac{dy}{y}\le m .
```

Averaging the shifted grid contributes $`n`$ times the integral in $`dy`$. Using $`(yp)^n\le4^{-n}`$, $`i\le s`$ and at most $`4^s`$ labels per root for given $`s`$, the total is bounded by

```math
 \begin{aligned}
 10^8 m4^{-n}\sum_{\mathrm{expanded}}a^2d e^{-400s}
 &\le 10^{24}D\sum_{j,s\ge0}2^{-j}(1+j+s)8^s e^{-400s}
 \\ &\le5\cdot10^{24}D .
 \end{aligned}
```

The two expected discards cost at most $`D(\eta^{-1}/L+8+4e^9/(3\eta))`$. Adding the uniform $`o(D)`$ errors proves (2).

## Consequences and the repair problem

**Two families.** For any family $`\mathcal B`$ of $`t`$ tests, the expected number missed on $`G`$ is at most $`C_0mt/(n4^n)`$. Thus if every signing has a positive member of $`\mathcal A`$ or a negative member of $`\mathcal B`$, then $`mt\ge n4^n/C_0`$. Compare the [earlier degree estimate](SIGNED.md), which involves the maximum degree of the opposite family. In particular the complete bipartite graph with parts of sizes $`m,t`$ is $`n`$-choosable whenever $`mt\lt n4^n/C_0`$. Take the vertices of the hypergraph to be the colors in the lists, discard repeated lists on each side, and use one family per side. Choose a negative color in each left list and a positive color in each right list. This is the usual [connection with Property B, §8](https://arxiv.org/pdf/1704.07907#page=28).

**Disjoint sets of defects.** Take $`\mathcal B=\mathcal A`$ and assume $`m\le C2^n\sqrt n`$ for fixed $`C>0`$. The positive set is independent. Thus the expected number of monochromatic edges on $`G`$ is at most $`C_0 C^2`$. If no proper two-coloring exists, put $`K=\lceil 2 C_0 C^2\rceil`$. Each order gives a nonempty set of defects and any particular edge is defective with probability at most $`K/(2m)`$.

Suppose we have chosen $`r`$ pairwise disjoint sets of defects, each arising from one order and each of size at most $`K`$. The next order drawn uniformly from $`G`$ has more than $`K`$ defects with probability at most $`1/2`$. By the union bound the chance of repeating any of the previous defects is at most $`rK^2/(2m)`$. Thus while $`r\le m/(4K^2)`$ we can find another such order. We obtain at least $`\lfloor m/(4K^2)\rfloor+1`$ pairwise disjoint nonempty sets of defects. No assertion of vertex disjointness is made. In particular, for fixed $`C`$ a list of $`o(m)`$ exceptional edges cannot meet every such outcome.

Every vertex in a defect has a witness whose other vertices are positive, preventing a single flip. The open step is to change the signs on and off those edges simultaneously without creating a new defect. A bound on the number of defects alone does not achieve this.

## Evidence and limits

Run `python3 research/erdos-901-property-b/check_defects.py` from the repository root. The [finite checker](check_defects.py) counts all 33,097 interleavings of the two vertex classes of the single star for $`2\le n\le9`$. It then uses two disjoint copies for $`n=3`$, testing all 120 triples on all 14,400 pairs of internal orders. Every pair has equally many interleavings and the two blocks do not interact.

The numbers of distinguished petal triples missed, zero, one and two, have probabilities 0.81, 0.18 and 0.01. In a law capped at $`u/0.98`$, the average of the two distinguished failure probabilities is minimized by retaining the cheapest 98 percent of the mass first. This gives a lower bound of $`0.085/0.98=17/196`$ for the worst test. Retaining all zero outcomes, $`17/18`$ of each one outcome and no two outcomes, then normalizing, attains this bound on **all** triples. The threshold $`q\ge u/2`$ keeps 99 percent of orders and the worst conditional probability is $`1/11`$. The script checks both certificates with rational arithmetic.

The [block tests](check_rounds.py) and [restart tests](check_restarts.py) apply to the underlying procedure. These finite checks do not establish the asymptotic estimates or replace independent review. The source and duplicate checks for the open order question are recorded in the [review of Rounds](ROUNDS-AUDIT.md) and the [reservation](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8080020651). A further bounded search for greedy colorings with few monochromatic edges and for bipartite list coloring found no matching common-order estimate. This note makes no priority claim for the list-coloring corollary. The argument extends the work of OpenAI Codex and Cinna Davis in **Rounds**. There is no Lean verification or external refereeing.
