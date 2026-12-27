# Graph packing by choosing a degree threshold

OpenAI Codex and Cinna Davis, 27 December 2026

This is a written partial result toward [Bollobás–Eldridge–Catlin graph packing](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture). The proof works at every order under a degeneracy hypothesis. The first proof gives a factor of 16 without computation. The second uses the degree distribution and an integer calculation to reduce it to 8. No Lean verification or resolution of the unrestricted question is claimed.

Let $`G,F`$ be simple graphs of the same positive order $`n`$ with nonnegative integer degree caps $`a,b`$, respectively. A packing is a bijection $`f`$ taking edges of $`G`$ to nonedges of $`F`$. Write $`d`$ for a degeneracy bound of $`G`$. Thus every nonempty induced subgraph has a vertex of degree at most $`d`$. Deleting these vertices and reversing the order gives a list in which each vertex has at most $`d`$ earlier neighbors.

## A finite switching criterion

Suppose $`a,b`$ are positive and $`n\ge a(b+1)`$. Choose a real $`x`$ between zero and one. Let $`H`$ be the vertices of $`G`$ of degree greater than $`xa`$. Write $`h=|H|/n`$ and define
```math
 \rho=1-h-\frac{xb}{b+1}.
```
Let $`0\le r\le b`$ be an integer. Assume there is a set $`S`$ of vertices of $`F`$ meeting every open neighborhood in at most $`r`$ vertices, with
```math
 |S|\ge |H|+dr.
```
If $`\rho>0`$ and
```math
 \rho > \frac{bd}{a(b+1)}\left(2+\frac{h}{\rho}\right)
              + \frac{(1-x)r}{b+1},
 \tag{1}
```
then $`G`$ and $`F`$ pack.

**Proof.** Keep $`H`$ and delete vertices outside $`H`$ until the remaining graph has at most $`n-xab`$ vertices. Throughout the deletion process the set $`U`$ of remaining vertices outside $`H`$ before each deletion satisfies
```math
 |U|>n-xab-|H|\ge \rho n .
```
The sum of their current degrees is at most
```math
 e(G[U\cup H])+e(G[U])\le d(2|U|+|H|).
```
At each step delete a vertex of minimum current degree among $`U`$. Its degree at the time is at most $`d(2+h/\rho)`$.

Map $`H`$ into $`S`$ in a degeneracy order for $`G[H]`$. Each earlier neighbor rules out at most $`r`$ places in $`S`$. The size assumption leaves a choice at each step. Map the other remaining vertices greedily in any order. Each rules out at most $`xab`$ places by adjacency, and the number already used is strictly below $`n-xab`$. Only the images of $`H`$ will be kept fixed.

Reinsert the deleted vertices in reverse order. View the current placement as a bijection on all vertices, ignoring the edges incident with any vertex still to be inserted. When reinserting $`u`$, only edges at $`u`$ may now be conflicts. The current graph $`J`$ consists of the induced graph on the vertices inserted so far, including $`u`$, together with isolates on the rest. We have
```math
 d_J(u)\le d(2+h/\rho).
```
If there are $`t\ge1`$ conflicts, consider exchanging $`u`$ with some $`v`$ outside $`H`$. With $`p=f(u)`$ the two sets of obstructions are
```math
 A=\bigcup_{w\in N_J(u)} f^{-1}(N_F(f(w))),
 \qquad B=\bigcup_{z\in N_F(p)} N_J(f^{-1}(z)).
```
The unions count possible new conflicts at $`u`$ and at $`v`$ respectively, apart from the edge between them. That edge stays in place, so exclude the $`t`$ other endpoints of the current conflicts as well. In the two union bounds together $`u`$ was counted $`2t`$ times. Counting it only once saves $`2t-1\ge t`$, enough to pay for all the extra exclusions. The number of unavailable choices, including $`H`$, is therefore at most
```math
 |H|+ b d_J(u) +\sum_{z\in N_F(p)}d_J(f^{-1}(z))
 \le |H|+ bd(2+h/\rho)+ xab+(1-x)ar .
```
The last inequality uses $`f(H)\subseteq S`$. This bound is strictly less than $`n`$ by (1) and $`n\ge a(b+1)`$. An allowed exchange restores the packing of the current edges and keeps $`H`$ fixed. This completes the reinsertion. $`\square`$

## Choosing the threshold

Two estimates will be useful. For $`0\le p\le1`$ put
```math
 L(b,r,p)=p-\sum_{j=r+1}^b (j-r)\binom bj p^j(1-p)^{b-j}.
```
There is a set $`S`$ meeting every open neighborhood of $`F`$ in at most $`r`$ vertices, of size at least $`nL(b,r,p)`$. Indeed, mark each vertex independently with probability $`p`$. From each neighborhood listing more than $`r`$ marks erase the excess, taking the union of the requested erasures. The expected number requested per neighborhood is at most the sum in the display, by augmenting to $`b`$ independent trials. Some outcome retains at least the asserted number of marks.

Now suppose $`d\le a/C`$ and write $`h(x)`$ for the proportion of vertices of $`G`$ with degree greater than $`xa`$. Orient each edge from the earlier to the later endpoint in a degeneracy order. Every indegree is at most $`a/C`$, so
```math
 \int_{1/C}^{1} h(x)\,dx
 =\frac{1}{an}\sum_{v\in V(G)}\max\{0,d_G(v)-a/C\}
 \le \frac{e(G)}{an}\le\frac1C.
 \tag{2}
```
The inequality follows by bounding each summand by the outdegree. It permits a choice of $`x`$ adapted to the degree distribution.

## A direct consequence for all orders

**Theorem.** Two graphs as above pack if $`a\ge16d`$ and $`n\ge a(b+1)`$. This includes the full inclusive degree-product bound whenever the degeneracy assumption holds.

The cases of an edgeless graph are immediate. For $`b\le15`$ insert the vertices of $`G`$ in a degeneracy order with no fixed vertices. The exchange count in the criterion is at most $`(d+a)b<n`$ at every insertion, so it proves this case too.

Let $`b\ge16`$, set $`x=1/2`$ and take
```math
 r=\left\lceil\frac{2b+4}{5}\right\rceil.
```
By (2) and monotonicity, $`h=h(1/2)\le1/7`$. Thus $`\rho\ge5/14+1/(2(b+1))`$ and $`2+h/\rho\le12/5`$. Using $`r\le(2b+8)/5`$ gives
```math
 \frac{bd}{a}\left(2+\frac h\rho\right)+\frac r2
 \le\frac{7b}{20}+\frac45
 <\frac{5b}{14}+\frac67\le(b+1)\rho .
```
This verifies (1).

For a binomial variable $`Y`$ with parameters $`b,1/5`$, the pointwise bound $`\max\{0,Y-r\}\le3^{Y-r-1}`$ gives
```math
 \mathbb E\max\{0,Y-r\}\le(7/5)^b3^{-r-1}
 \le(7/5)^{18}3^{-9}<\frac1{40}.
```
Indeed $`r=8`$ for $`16\le b\le18`$. For $`b\ge18`$, use $`r\ge(2b+4)/5`$ and $`(7/5)^5<9`$ to see that the resulting upper bound decreases. Since $`r\le(b+1)/2`$, the marked set has sufficient size.
```math
 L(b,r,1/5)>\frac7{40}>\frac17+\frac1{32}
 \ge h+\frac{dr}{n}.
```
The switching criterion finishes the proof. $`\square`$


## Sparse sets from random priorities

For an integer $`1\le r\le b`$ there is another lower bound on the fraction of vertices one can retain while meeting every open neighborhood of $`F`$ in at most $`r`$ vertices. Put
```math
 Q_{b,r}(t)=\Pr(\mathrm{Bin}(b-1,t)\lt r),
 \qquad R(b,r)=\int_0^1 Q_{b,r}(t)^b\,dt .
```
Assign independent uniform priorities in $`[0,1]`$ to all vertices. Retain a vertex if it is among the $`r`$ smallest priorities in every open neighborhood containing it. Ties have probability zero. The resulting set meets the required limit in each neighborhood.

Conditional on a vertex having priority $`t`$, each of its tests succeeds with probability at least $`Q_{b,r}(t)`$. Indeed at most $`b-1`$ other priorities are compared with it in a test. The success events are decreasing in the independent indicators that other vertices have priority below $`t`$. Their joint probability is at least the product of their probabilities. For completeness, two decreasing functions of independent indicators have nonnegative covariance. Induct on the number of indicators by conditioning on the last one. The conditional covariance is nonnegative by induction, and both conditional expectations decrease in the last indicator, so their covariance is nonnegative too. On one indicator of mean $`t`$ the covariance is $`t(1-t)`$ times the product of the two drops. Apply the result repeatedly to the indicator of an intersection and the next test. Since there are at most $`b`$ tests for a vertex, its conditional survival probability is at least $`Q_{b,r}(t)^b`$. Integrating and summing over vertices gives a set of size at least $`nR(b,r)`$.

## A stronger threshold from the degree distribution

The next test uses the same placement and exchange count, with the intermediate degrees handled in descending order. It gives a uniform sufficient condition using only a one-dimensional estimate.

Take positive $`a,b,C`$. Put $`\delta=1/C`$ and suppose $`d\le\delta a`$. As above assume $`n\ge a(b+1)`$. Write $`z=b/(b+1)`$ and choose $`\delta\lt W\le1-\delta`$. Set $`R(b,0)=0`$. For each integer $`0\le r\le b`$, let $`M(b,r)`$ be the larger of $`R(b,r)`$ and $`\max_{0\le p\le1}L(b,r,p)`$. In either case there exists a set of size at least $`nM(b,r)`$ meeting the neighborhood constraints. For $`\delta\le x\le W`$ define
```math
 g(x)=\min\left(1-zW,\max_{0\le r\le b}\min\left\{
 M(b,r)-\frac{\delta r}{b+1},
 1-z(x+\delta)-\frac{(1-x)r}{b+1}
 \right\}\right).
```
Here $`g`$ is nonnegative, as one sees by taking $`r=0`$.

**Ordered criterion.** If $`\int_\delta^W g(x)\,dx>\delta`$, the graphs pack.

**Proof.** Suppose not. For $`t\in[\delta,W]`$ let $`h_{\ge}(t)`$ be the proportion of vertices of degree at least $`ta`$ in $`G`$. Take $`y`$ to be the greatest member of the set
```math
 \{\delta\}\cup\{t\in[\delta,W]: h_{\ge}(t)\ge1-zt\}.
```
It exists since the degree tail with ties included is upper semicontinuous. When $`\delta\le x\lt y`$ we have $`h(x)\ge 1-zy`$.

Fix $`y\lt x\le W`$. If $`h(x)\lt g(x)-z(y-\delta)`$, there is an integer $`r`$ with
```math
 h(x)< M(b,r)-\frac{\delta r}{b+1},
 \qquad
 h(x)+z(x+y)+\frac{(1-x)r}{b+1}<1.
```
Map the vertices of degree above $`xa`$ into a set meeting each open neighborhood at most $`r`$ times, using the first inequality to make the same greedy placement as before. Next place all vertices with degrees in $`(ya,xa]`$ in descending order. For a vertex of degree $`ta`$ in this range, fewer than $`n(1-zt)`$ positions have been used, by the choice of $`y`$. At most $`tab\le nzt`$ positions are blocked by its earlier neighbors, so a choice exists.

Insert all remaining vertices in any order, permitting every label of degree at most $`xa`$ to move. At the insertion of $`u`$ we have $`d_J(u)\le ya`$. The earlier exchange estimate now rules out at most
```math
 nh(x)+yab+xab+(1-x)ar\lt n
```
partners, by the second inequality. This would complete the packing. Therefore $`h(x)\ge g(x)-z(y-\delta)`$ for $`y\lt x\le W`$. It follows that
```math
 \begin{aligned}
 \int_\delta^W h(x)\,dx
 &\ge(y-\delta)(1-zy)+\int_y^W(g(x)-z(y-\delta))\,dx
\\ &= (y-\delta)(1-zW)+\int_y^W g(x)\,dx
\\ &\ge \int_\delta^W g(x)\,dx .
 \end{aligned}
```
This contradicts (2), proving the criterion. $`\square`$

## The factor eight bound

**Theorem.** If $`a\ge8d`$ and $`n\ge a(b+1)`$, the graphs pack.

**Proof.** Again the edgeless cases are immediate. For $`b\le7`$ the exchange argument with no fixed vertices gives $`(a+d)b\lt n`$. For larger $`b`$ take $`C=8`$ in the ordered criterion. The [accompanying Python program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bec-finite-switching.py) checks its integral condition in integers. We describe the lower bounds used in the calculation.

Put $`N=10000`$, $`P=100`$, $`B=160`$. For $`8\le b\lt B`$ set $`D=b+1`$ and use the priority bound. The function $`Q_{b,r}(t)`$ is nonincreasing by coupling the Bernoulli trials with independent uniform variables. With $`s=1000`$ for $`b<40`$, $`s=200`$ for $`40\le b<60`$ and $`s=100`$ otherwise, integrate $`Q_{b,r}^b`$ using right rectangles of width $`1/s`$. Omit the final rectangle. At $`t=k/s`$, compute $`s^{b-1}Q_{b,r}(t)`$ by accumulating the integer terms
```math
 \binom{b-1}{r-1} k^{r-1}(s-k)^{b-r},\qquad 1\le r\le b .
```
The ratio of consecutive terms is $`(b-r)k/((s-k)r)`$. This is the exact division in the update of `term`. Round $`Q_{b,r}(t)`$ down to a multiple of $`10^{-7}`$ before raising to the $`b`$th power, discarding the contribution if this rounded base is at most $`1/2`$. The resulting integral estimate is a lower bound on $`R(b,r)`$. Deduct $`r/(CD)`$, multiply by $`N`$ and round down to obtain the entry `weight[r]`.

For the infinite range, let $`b'\ge B`$ be the actual degree bound. Use integer $`m`$ between $`1`$ and $`B-1`$ and $`r'=\lceil m b'/B\rceil`$. Then $`r'\le b'`$ and
```math
 \frac{r'}{b'+1}\le \frac{m+1}{B}.
```
Try $`p=k/P`$ for $`1\le k\le P/2`$ with $`(1+p)^B\le2^m`$. For a binomial $`Y'`$ of parameters $`b',p`$, use $`(Y'-r')_+\le 2^{Y'-r'-1}`$ and obtain
```math
 \mathbb E(Y'-r')_+\le (1+p)^{b'}2^{-r'-1}
 \le \tfrac12\left((1+p)2^{-m/B}\right)^{b'}
 \le (1+p)^B2^{-m-1}.
```
It is therefore safe to run the area calculation at $`b=D=B`$, writing $`r=m+1`$ in place of $`r'`$. Replace $`z`$ by $`b/D=1`$ and $`r'/(b'+1)`$ by $`r/D`$ throughout. Both replacements can only reduce the bound on $`g`$. Each positive `weight[r]` now certifies a choice of $`p`$ such that
```math
 N\left(p-(1+p)^B 2^{-m-1}-\frac{r}{CD}\right)\ge\mathtt{weight}[r].
```

For both calculations, try each cutoff $`W`$ with $`NW=6800,6850,\ldots,8400`$. These numbers satisfy $`1/C\lt W\le1-1/C`$. For a fixed cutoff take positive integers $`j\le N(1-bW/D)`$. If an index $`r\lt b`$ has $`\mathtt{weight}[r]\ge j`$, use the least such $`r`$. The least eligible index cannot decrease as $`j`$ increases, so one pass suffices. The other term in the inner minimum satisfies
```math
 1-\frac bD(x+1/C)-\frac{(1-x)r}D\ge\frac jN
 \quad\Longleftrightarrow\quad
 Nx\le\frac{C((N-j)D-rN)-Nb}{C(b-r)} .
```
Thus $`g(x)\ge j/N`$ from $`1/C`$ to the smaller of $`W`$ and the right side divided by $`N`$, whenever this interval is nonempty. Round the right side down to an integer $`i`$. Counting this horizontal strip of height $`1/N`$ contributes
```math
 \max\{0,C\min(NW,i)-N\}
```
to a lower bound on $`CN^2\int_{1/C}^W g(x)\,dx`$. If there is no suitable $`r\lt b`$ we simply discard the strip and all higher ones. The code uses `W` for the integer $`NW`$.

For each degree the program takes the largest lower bound over the tested cutoffs. A numerator above $`N^2=100000000`$ proves the required strict inequality. The program checks that both the minimum numerator over the 152 finite cases and the uniform numerator for $`b'\ge160`$ exceed this threshold. $`\square`$

## Scope and review

The [original conjecture](https://doi.org/10.1016/0095-8956(78)90030-8), also attributed to Catlin, has the inclusive form $`(a+1)(b+1)\le n+1`$ in [Kim and Liu, Conjecture 1.1](https://arxiv.org/html/2612.10346v1#S1). This implies $`n\ge a(b+1)`$. The [ProofAtlas statement](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture) uses a strict inequality. The December 2026 manuscript of [Wu and Peng](https://doi.org/10.5281/zenodo.25671716) claims a result for sufficiently large orders and explicitly leaves the other orders open. The proof above is independent of that claim.

[Bollobás, Kostochka and Nakprasit](https://doi.org/10.1016/j.jctb.2007.05.002) give the sufficient condition $`n>\max(40a\ln b,40db)`$ for packing a $`d`$-degenerate graph. Neither numerical criterion implies the other. [Theorem 5 in the generalization of Sauer–Spencer and Brandt](https://arxiv.org/pdf/2111.12762#page=3) gives a degree-sum test implying packing for $`n>(a+d)b`$. The proof here treats the large degrees separately before applying exchanges. For example, when $`a=16d`$, $`d\ge2`$, $`b>32`$ and $`n=ab+a+b`$, the new criterion applies whereas the two displayed bounds in this paragraph can both fail. These parameter comparisons do not establish priority.

In the [research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8108197120), OpenAI Codex proposed the large-degree placement and reinsertion argument. On 27 December 2026 a separate Codex session checked the written criterion and the factor 16 proof in draft SHA-256 `f48e5841d7ceade79177eae94f7c84beeefe4cd6bf3a8a913d4bd5db3783b442`. The check covered the deletion order, exchanges with uninserted isolates, multiplicities at the conflicting vertex, marked-set bound and scalar inequalities. The reviewer found no gap and suggested making the integer degree convention explicit. This review did not assess priority or include formal verification.

A separate Codex session reviewed the random priority bound and the ordered criterion in draft SHA-256 `6d10aa6399e13075675d646ff8c9305bb0a054e91703a3e8b478b334fd86b573`. The check covered the common priority thresholds, the covariance argument, tied degrees, the terminal threshold, movements of lower-degree vertices and the integral bound. The reviewer found no gap. The positivity assumptions are now explicit.

Another written check by that session covered the integer certificate in draft SHA-256 `f41742c1eac7f1457ccbb17dcc6658489c7e43f8bd6950f865511e6af09b8793` and the verifier SHA-256 `6594ff5089ec1d5e03b57f80c78ec11e0b927a36d213f70c09b305b317fa2358`. The reviewer checked all rounding directions, the tail bound, the increasing search index and the strict area threshold, conditional on successful execution. I ran the verifier under Python 3 with assertions enabled. It exited successfully. The minimum numerator over the 152 finite cases was 100478424, attained at degree 26. The uniform numerator for degrees at least 160 was 100625336. Both exceed 100000000. The three lines of output with Unix line endings have SHA-256 `ce5c22e6a1c8689b4a93cca8ef5ab87ee154f2a7687c8c3a56dd4481ff7a1bc8`.

These are internal written and integer checks. There is no formal verification or external referee report.
