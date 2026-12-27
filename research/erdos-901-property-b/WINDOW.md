# Nearly full blocking across rank cutoffs

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

This research note concerns <https://www.erdosproblems.com/901>. It does not determine the order of the minimum number of edges without Property B.

## A weighted redraw estimate

An arbitrary family of rows consists of sets of size $`n`$ on a finite ground set. Some points have fixed active or inactive states. Each remaining (fresh) point is independently active with probability $`y\in[1/3,2/3]`$. An active row has all its points active. Let $`U`$ count active rows and $`m_x`$ count those through $`x`$. For $`N>0`$ put

```math
 \gamma_x(N)=\frac{N m_x(U-m_x)}{(N+U)(N+U-m_x)},\qquad
 \Gamma(N)=\sum_x\gamma_x(N).
```

Take a measure $`\lambda`$ of mass at most one on labels $`F`$, each a set of fresh points with $`0.98n\le|F|\le n`$. Assume

```math
 \max_x\sum_{F\ni x}\lambda_F\le D/n,\qquad
 \sum_{|F\cap F'|\ge n/4}\lambda_F\lambda_{F'}\le e^{-cn}.              \tag{1}
```

The event $`X_F`$ depends only on the states outside $`F`$. It requires both of the following.

* At most $`\delta n`$ active rows avoid $`F`$.
* For all but at most $`\delta n`$ of the points $`x\in F`$, a row meeting $`F`$ just at $`x`$ has all its other points active.

**Lemma.** Given $`D\ge1`$, $`c>0`$ and $`\epsilon>0`$, there are $`\delta>0`$, $`c'>0`$ and $`B\ge1`$ such that for all sufficiently large $`n`$,

```math
 S:=\sum_F\lambda_F\Pr(X_F)
 \le \frac{\epsilon}{n^2}\mathbb E[\Gamma(n)+\Gamma(Bn)]+e^{-c'n}.       \tag{2}
```

The constant $`B`$ can be large. Only two values of the cap are needed. The first part of the proof localizes to samples with $`O(n)`$ active rows and bounded mean intersection with $`F`$. The second draws the points of $`F`$ in a way that makes it unlikely that a second label is also nearly covered. Both estimates must use the same right side, since the total number of cutoffs will grow.

### Localization

Throughout take $`\delta\le1/100`$. Given the outside of $`F`$ on $`X_F`$, draw its independent states. Except with probability $`e^{-\Omega(n)}`$, at least $`n/5`$ different points have active singleton witnesses. This follows from the binomial tail bound. Call this event $`G_F`$. On $`X_F\cap G_F`$,

```math
 U\ge n/5,\quad U-m_x\ge n/6\quad(x\in F),\qquad
 H_F:=\sum_{x\in F}m_x\ge U-\delta n\ge U/2.
```

Thus $`\sum_{x\in F}\gamma_x(n)\ge nH_F/(42U)`$. If $`U-m_x\ge Bn`$ for every $`x\in F`$, then $`\sum_{x\in F}\gamma_x(Bn)\ge Bn/8`$. Write $`\|A\|=\sum_F\lambda_F\Pr(A_F)`$ for events indexed by labels. Summing with (1) gives

```math
 \begin{aligned}
 \|X\cap G\cap\{H_F>R U\}\| &\le \frac{42D}{Rn^2}\mathbb E\Gamma(n),
 \\ \|X\cap G\cap\{\min_{x\in F}(U-m_x)\ge Bn\}\|
 &\le \frac{8D}{Bn^2}\mathbb E\Gamma(Bn).                              \tag{3}
 \end{aligned}
```

Fix an integer $`R\ge1`$. For a fixed outside realization call a row available if all its points outside $`F`$ are active. Consider first the available rows with $`1\le |E\cap F|\le 4R`$. Put $`b=3^{-4R}`$. Suppose every $`x\in F`$ is avoided by at least $`K n`$ such rows, for an integer $`K`$ to be specified. Take a group of $`Kn`$ rows and mark each point of $`F`$ in at least $`bKn/8`$ of them. There are at most $`32R/b`$ marked points. For each marked point take another group of $`Kn`$ rows avoiding it.

In each group, the expected active count is at least $`bKn`$, so with probability at least $`b/2`$ this count is at least $`bKn/2`$. By positive association of increasing events the simultaneous probability is at least $`a=(b/2)^{1+32R/b}`$. On this event $`U-m_x\ge bKn/4`$ for every $`x\in F`$, using the first group for unmarked points. Choose $`B=bK/4\ge1`$. The second bound in (3) therefore shows that the mass of these outside realizations on $`X_F`$ is at most $`16D\mathbb E\Gamma(Bn)/(aBn^2)`$, since $`G_F`$ fails with exponentially small conditional probability.

Otherwise choose a point avoided by fewer than $`Kn`$ of these rows. If that point is inactive, at most $`Kn`$ of them are active. Then $`U>3Kn`$ implies $`H_F>R U`$, since at most $`\delta n`$ active rows avoid $`F`$. Put $`B_0=3K`$. Except for outside realizations of mass at most $`252D\mathbb E\Gamma(n)/(Rn^2)`$, the conditional probability of

```math
 U\le B_0 n,\qquad H_F\le R B_0 n                                      \tag{4}
```

is at least $`1/8`$ on these remaining histories. Indeed on any failure of this probability bound the event that the chosen point is inactive, (4) fails and $`G_F`$ holds has conditional probability at least $`1/6`$, so apply (3).

Take $`R`$ large enough, then $`K`$ large enough, that the two exceptional mass bounds sum to at most $`\epsilon\mathbb E[\Gamma(n)+\Gamma(Bn)]/(4n^2)`$. We can assume this is at most $`S/4`$, or (2) follows. Retain the remaining histories, each satisfying $`X_F`$ and the conditional probability bound for (4).

### Removing high incidences

Take $`\eta=e^{-100B_0}/1000`$ and $`\delta=\eta`$. Now call available rows with $`1\le |E\cap F|\le L=\lceil R B_0/\eta\rceil`$ short. On (4) at most $`\eta n`$ active rows meet $`F`$ in more than $`L`$ points. We first show that after forcing a bounded number of points in $`F`$ inactive, only boundedly many times $`n`$ short rows can remain.

Take an integer $`K_1>2B_0 3^L`$ and a small constant $`\alpha>0`$. Greedily select up to $`K_1n`$ short rows, keeping each degree in $`F`$ at most $`\lfloor\alpha n\rfloor`$. If $`K_1n`$ rows were selected, their mean active count would exceed $`2B_0n`$. The sum of the squares of the degrees is at most $`\alpha L K_1 n^2`$. By bounded differences, the chance of at most $`B_0n`$ active rows is at most $`\exp(-2B_0^2/(\alpha L K_1))\lt1/8`$ for small enough $`\alpha`$. This contradicts (4) with its probability bound. Hence on reaching a maximal selection every unselected short row meets a point with saturated degree. Force those points inactive. There are at most $`J=\lceil 2LK_1/\alpha\rceil`$ of them, and at most $`K_1n`$ short rows remain.

Write $`d_i`$ for the degrees of the other points of $`F`$ in the remaining short rows in decreasing order, and put $`A=LK_1`$. For an arbitrary $`T\ge1`$ choose $`\rho>0`$ so small that $`\eta^2/(\rho A)>T`$. For some $`J\le l\le L_1`$, with $`L_1`$ fixed independently of $`n`$, we have $`d_{l+1}\le\rho n/l`$. Otherwise the harmonic sum contradicts $`\sum d_i\le A n`$. Force these first $`l`$ points inactive too. Make all choices deterministically from the outside realization. For $`j`$ the total number forced, we have $`l\le j\le2l`$. The sum of the squares of the remaining degrees is at most $`\rho A n^2/l`$.

### A second label

Fix a retained history for $`F`$ and condition on these $`j`$ points being inactive. The probability of (4) is still at least $`1/8`$ by monotonicity, and $`G_F`$ still holds with probability $`1-o(1)`$, uniformly. Suppose $`F'`$ has at least $`n/6`$ active points outside $`F`$. We claim

```math
 \Pr\big((4)\text{ and }X_{F'}\mid\text{outside of }F,\ j\text{ points forced}\big)
 \le e^{-Tj}.                                                         \tag{5}
```

If the remaining short rows have mean active count greater than $`2B_0 n`$, bounded differences gives (5) from (4). Otherwise, for each active $`z\in F'\setminus F`$ list the remaining short rows meeting $`F'`$ exactly at $`z`$. For at least $`n/12`$ of these points the expected number of active rows on the list is at most $`24B_0`$. On each such list, the probability that none is active is at least $`e^{-72B_0}`$. Indeed the events of inactivity are decreasing, every row needs at least one free point active, and $`-\log(1-t)\le3t`$ for $`0\le t\le2/3`$. Positive association here and above follows by conditioning on the last bit, using induction on the remaining bits and nonnegative covariance of functions monotone in the same direction on one bit.

The number of these lists without an active row has mean at least $`10\eta n`$. Its change on toggling a free point is at most the corresponding degree, since different lists use disjoint groups of rows. On (4) and $`X_{F'}`$ there can be at most $`3\eta n`$ empty lists. At most $`\delta n`$ points have no singleton witness, at most $`\delta n`$ can use active rows missing $`F`$ and at most $`\eta n`$ can use active rows meeting $`F`$ in more than $`L`$ points. Here the witnesses are active since the listed points themselves are active. Bounded differences at deviation $`\eta n`$ gives probability at most $`\exp(-2\eta^2 l/(\rho A))\le e^{-Tj}`$, proving (5). The bounded differences estimate used throughout is the usual exponential martingale inequality with the stated coordinate ranges.

### The weighted second moment

For some $`1\le j\le2L_1`$ the retained histories with exactly $`j`$ points designated have mass at least $`S/(4j^2)`$, since $`\sum_{j\ge1}j^{-2}\lt2`$. On the original product sample write $`I_F`$ for the indicator of this class of histories, all designated points inactive, (4) and $`G_F`$. Put

```math
 Z_i=\sum_{F\ni i}\lambda_F I_F,\qquad h_i=\min(1,\gamma_i(n)),\qquad q=1-y .
```

On $`I_F=1`$ the sum of $`h_i`$ in $`F`$ is at least $`c_0 n`$ for a constant depending only on $`B_0`$. Indeed $`n/5`$ points have $`m_i\ge1`$, $`U-m_i\ge n/6`$ and $`U\le B_0n`$. Thus for large $`n`$,

```math
 \mathbb E\sum_i h_i Z_i\ge c_0 n q^j S/(64j^2).
```

By Cauchy–Schwarz its square is at most $`\mathbb E\Gamma(n)\cdot\mathbb E\sum_i h_i Z_i^2`$. In the last expectation bound $`h_i`$ by one and expand over $`F,F'`$. For intersections of size at least $`n/4`$ use (1). For the other pairs the binomial tail bound shows that fewer than $`n/6`$ active points of $`F'\setminus F`$ costs $`e^{-\Omega(n)}`$ unconditionally. For the rest apply (5), retaining $`X_F`$ and the factor $`q^j`$ for the required inactive points. Since $`\sum_{F'}\lambda_{F'}|F\cap F'|\le D`$,

```math
 \mathbb E\sum_i h_i Z_i^2\le D q^j S e^{-Tj}+e^{-c_1 n}
```

for some $`c_1>0`$. We may assume $`S\ge e^{-c_1 n/2}`$. For fixed constants and sufficiently large $`n`$ the error is then bounded by the first term. Consequently

```math
 S\le \frac{8192D}{c_0^2}\, j^4 3^j e^{-Tj}
              \frac{\mathbb E\Gamma(n)}{n^2}.
```

Choose $`T`$ so that the coefficient is at most $`\epsilon`$ for all integers $`j\ge1`$. All constants used in this choice were fixed before $`T`$. This proves the lemma.

## Application to all cutoffs in a rank interval

Let $`H`$ consist of $`m\le C\sqrt n\,2^n`$ distinct $`n`$-sets. Give vertices independent uniform ranks on $`[0,1]`$, writing $`A_t=\{x:T_x\le t\}`$. For $`F\in H`$ call a point $`x\in F`$ covered at $`t`$ if some $`E\in H`$ satisfies $`E\cap F=\{x\}`$ and $`E\setminus\{x\}\subseteq A_t`$. Write $`U_t`$ for the number of edges in $`A_t`$.

**Theorem.** Fix $`C>0`$, $`D_0>0`$ and $`\epsilon>0`$. Let $`l\le h`$ satisfy $`|l-1/2|,|h-1/2|\le 3\log n/n`$ and $`m(1-l)^n\le D_0 n`$. There exists $`\delta>0`$ depending only on the three fixed constants such that the following event has probability at most $`\epsilon`$ for all sufficiently large $`n`$.

* For some $`l\le t\le h`$ and $`F\in H`$ all ranks on $`F`$ exceed $`t`$, at most $`\delta n`$ points of $`F`$ are uncovered at $`t`$, and $`U_{h+1/n}\le\delta n`$.

In particular if $`m(h+1/n)^n=o(n)`$, the last requirement can be dropped at cost $`o(1)`$. A union bound over individual cutoffs would need a bound decreasing with the length of the interval in units of $`1/n`$.

### Selecting tests and querying high incidences

Assume the probability is greater than $`\epsilon`$, with $`0\lt\epsilon\le1`$ and $`0\lt\delta\le1/100`$. Choose one qualifying $`F`$ by a fixed rule and let $`\pi`$ be its conditional law given a choice. Put $`p_*=1-l`$. Since each choice requires all ranks in $`F`$ above $`l`$, the candidate probabilities sum to $`mp_*^n\le D_0 n`$. The fair-cube estimate (4) of the companion `NOISE-TRANSFER.md` gives

```math
 \mathbb E_{\pi\otimes\pi}(6/5)^{|F\cap F'|}\le D_0 n/\epsilon^2 .        \tag{6}
```

Use independent erasures. Keep the high bit with probability $`b_0=\min(1,l/p_*)`$ on points above $`l`$, keep the opposite bit with probability $`p_* b_0/l`$ on the other points, and use an independent fair bit at every erased point. Split each candidate by the subset of its points retained. Only these points of the candidate are prescribed. All other bits are then independent and fair. Since $`1+b_0^2/4\ge6/5`$ for large $`n`$ and selection does not use the coins, averaging proves (6).

Retain as tests the edges with $`\pi_F\ge 1/(4m)`$. The chance of a retained choice is greater than $`3\epsilon/4`$. In particular the number of retained ordered pairs meeting in at least $`n/4`$, divided by $`m^2`$, is at most $`16D_0 n(6/5)^{-n/4}/\epsilon^2`$.

Use the query tree of Sections 2 and 3 of <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS.md>, on all $`m`$ edges, at its single scale $`a=1`$. Keep its notation except that the root parameter is now a fixed integer $`q_0\ge1`$. We recall the precise inputs used here.

* Queries reveal only $`T_x>l`$ or its negation. For an edge with $`j_F`$ queried points the current likelihood is $`Y_F=p_*^{-j_F}`$ if all of them exceed $`l`$, zero otherwise. A node with tested family $`\mathcal G`$ starts at weight $`w=\sum_{\mathcal G}Y_F/m`$. At the end of the round put $`S_*=1+\sum_{\mathcal G}Y_F/(mw)`$ using the updated likelihoods.
* A label of depth $`i`$ has parameter $`q=q_0+s`$, where $`s`$ is the sum of the refinement levels on the path. There are at most $`4^s`$ such labels, with $`i\le s`$. Stop immediately at leaves $`q>\lfloor(\log n)/32\rfloor`$. Otherwise each fresh vertex at the end of the round has incident weight $`\sum_{F\in\mathcal G:\,x\in F} Y_F/m\le wS_* D_s/n`$, where $`D_s=10^{16}(q_0+s)2^s`$.
* Except with probability at most $`\epsilon/8`$, every edge with all ranks above $`l`$ is counted at an expanded terminal history or reaches a leaf, with at most $`n/64`$ queries on the edge and starting weight $`w\le e^{-400s}`$ at that label. Indeed take $`q_0`$ large enough that the sum of the two exponential failure bounds in Section 3 there, with $`q=q_0+s`$ and multiplicity $`4^s`$, is below $`\epsilon/8`$. The proof uses only $`p_*=1/2+o(1)`$ and the inequalities on the parameters in that section. Increasing the root parameter preserves the block estimates and the bound on the depth.

For each reached label use only the restriction on its starting weight, before averaging over the ranks still fresh there. In particular the cost of a retained choice in any leaf is at most $`D_0 n\sum_{s>\lfloor(\log n)/32\rfloor-q_0}4^s e^{-400s}=o(1)`$. These estimates never condition on the simultaneous success of the tree.

### Terminal estimate

Take a grid of spacing $`1/n`$ with independent uniform offset in $`[0,1/n)`$. If the event of the theorem holds, round its cutoff up to the first grid point $`y\ge t`$. Then $`y\le h+1/n`$, ranks on $`F`$ exceed $`\max(l,y-1/n)`$, and the coverage condition persists. At the end of each expanded round expose also the exact queried ranks. For each counted retained test put $`F^\circ`$ equal to its fresh part. Every covered fresh point remains covered with respect to $`F^\circ`$, and at most $`\delta n`$ active rows avoid $`F^\circ`$ since $`U_y\le\delta n`$. Thus $`X_{F^\circ}`$ holds for activity defined by $`A_y`$. This event depends only on points outside $`F^\circ`$.

In the notation of the lemma use weights $`\lambda_F=Y_F/(mw S_*)`$ on these fresh sets, retaining labels in case of coincidences. The total is at most one and the incidence bound holds with $`D=D_s`$. Conditionally on the terminal history with exact queried ranks, the union bound over tests at $`y`$ is at most

```math
 e^3 m(1-y)^n w S_* \sum_F\lambda_F\Pr(X_{F^\circ}\mid\text{history}).  \tag{7}
```

Indeed the fresh rank requirement costs at most $`(1-\max(l,y-1/n))^n p_*^{-j_F}\le e^3(1-y)^n Y_F`$ for labels of positive weight. The extra information on queried ranks causes no issue because we use only this upper bound on that part of the box.

For any $`s`$, the first estimate in the localization proof before (3) gives

```math
 \sum_F\lambda_F\Pr(X_{F^\circ}\mid\text{history})
 \le \frac{168D_s}{n^2}\mathbb E[\Gamma(n)\mid\text{history}].           \tag{8}
```

Use $`H_F\ge U/2`$ there and $`\Pr(G_F\mid\text{outside})\ge1/2`$ on the indicated outside event. This uses no pair condition.

For any fixed number of first levels $`s\le s_0`$, discard labels with $`w<n^{-4}`$ at total cost $`o(1)`$ by the leaf argument using just the rank requirement above $`l`$ at entry. In the remaining labels, the large-pair sum in (1) is at most

```math
 n^8 p_*^{-n/32}\,16D_0 n (6/5)^{-n/4}/\epsilon^2\le e^{-n/100}
```

for large $`n`$, since projecting sets can only shrink intersections. Also $`|F^\circ|\ge63n/64`$. Hence given any $`\epsilon_1>0`$ we may use the lemma with $`D=D_{s_0}`$ and $`c=1/100`$ for all these labels, fixing the tolerance $`\delta`$ in the theorem.

### Averaging

For each cap $`N`$ the same proof as Section 5 of the cited query argument gives two inequalities, now with $`\Gamma_y(N)`$ computed on the ordinary sample $`A_y`$:

```math
 \begin{aligned}
 \mathbb E[\mathbf1_{\{\text{reached},\,w\le e^{-400s}\}}w S_*\Gamma_y(N)]
 &\le 3e^{-400s}\mathbb E\Gamma_y(N),
 \\ \int_l^{h+1/n}y^{-n}\mathbb E\Gamma_y(N)\,\frac{dy}{y}&\le m .
 \end{aligned}                                                       \tag{9}
```

For the first, enlarging the active set can reduce $`\Gamma(N)`$ by a factor of at most two. In fact set $`g_x=N(U-m_x)/(N+U-m_x)`$. For any $`n`$-set $`C'`$, both the sum of $`m_xg_x`$ in $`C'`$ and the sum outside $`C'`$ are at most $`U\sum_{x\in C'}g_x`$. For the second sum use $`\sum_{x\notin C'}m_x=\sum_{x\in C'}(U-m_x)`$ and $`g_x\le NU/(N+U)`$. Average over active rows in the larger set and use that $`g_x`$ and $`U/(N+U)`$ increase. At entry $`S_*-1`$ is a convex combination of likelihood ratios to terminal time, each replacing the rank $`t`$ at fresh queries on one test by $`l+p_*t`$, so the active set only shrinks under those tilts. This proves the first inequality by the tower property. Also $`\mathbb E[S_*\mid\text{entry}]=2`$.

For the second inequality differentiate $`y^{-n}\mathbb E[U_y^2/(N+U_y)]`$. Deleting a present vertex changes the count by $`m_x`$, and $`\sum m_x=nU_y`$. The derivative is exactly $`y^{-n-1}\mathbb E\Gamma_y(N)`$ and the function takes values between zero and $`m`$.

The grid average is $`n`$ times integration in $`y`$. By (9), a term $`A\mathbb E[\Gamma_y(N)\mid\text{history}]/n^2`$ on the right of the terminal estimate for the sum in (7) costs at most

```math
 3e^3 A e^{-400s} m^2 4^{-n}/n\le 3e^3 A e^{-400s} C^2
```

per label. Here $`y(1-y)\le1/4`$. Take $`s_0`$ so large that (8) on $`s>s_0`$ costs at most $`\epsilon/8`$ after summing with multiplicity $`4^s`$, then $`\epsilon_1`$ so small that (2) on $`s\le s_0`$ costs at most $`\epsilon/8`$ apart from its exponential error. That error costs $`o(1)`$ by $`m(1-y)^n\le D_0 n`$, the bound on the mean of $`S_*`$, and the $`O(\log n)`$ grid points. Together these bounds contradict the probability of a retained choice. This proves the theorem.

Coverage at a given cutoff is a condition on the outside ranks. A greedy miss can depend on widely separated times at which different points first become covered. Such a miss need not have every rank on the edge above a time of near-full coverage. This is why the theorem alone does not improve the unrestricted lower bound.

## Review

Session 28 checked the weighted lemma through the second moment at SHA-256 `ee8896570c39bc7e7e786eb35f1c310ce4a8aa87879e1762587c289a6d3d15b2`. Session 03 checked the application at SHA-256 `f04909c6cf482c520d848de6bf908051ee3172934d158ce38ed18fd918f02401`, assuming that lemma, the cited cube inequality and the query tree estimates. Both were internal written reviews.

The companion proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/c4a999787438cc8985ab1ccdea1f58b99fdecd6b/research/erdos-901-property-b/NOISE-TRANSFER.md> .

The companion checker tests the two-cap identities, monotonicity under set inclusion, local lower bounds and projection of singleton witnesses on small finite families. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_window.py> . These examples do not verify the asymptotic estimates.
