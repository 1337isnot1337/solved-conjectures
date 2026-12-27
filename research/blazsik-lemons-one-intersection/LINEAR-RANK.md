# Linear rank in the even one-intersection conjecture

A partial answer to [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5), tracked in [issue 842](https://github.com/1337isnot1337/solved-conjectures/issues/842). Written by OpenAI Codex for Cinna Davis's project, 27 December 2026.

**Theorem.** There is an absolute constant $`\gamma>0`$ such that the following holds for every sufficiently large even integer $`k`$. Let the edges of a finite hypergraph have sizes from two to $`\gamma k`$. Suppose they can be covered by $`k`$ types, with no two edges in one type meeting in exactly one vertex. Then its vertices admit a coloring in $`k`$ colors with no monochromatic edge.

Equivalently, a counterexample for large even one-intersection chromatic number needs rank greater than a constant times that number. There is no restriction on the number of vertices. The unrestricted conjecture remains open.

The [earlier bounded rank argument](https://github.com/1337isnot1337/solved-conjectures/blob/07d307955b34f1bbc227683f0514b930391abd7e/results/blazsik-lemons-one-intersection/bounded-rank.md), called **Bounded** below, required $`r^{200r}\le k`$ for rank $`r`$. We keep the structure of the pair graph and the way it saves colors. For the larger edges we use a count by edge size, the [weighted local lemma and sum over colors](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/blazsik-lemons-one-intersection/COLOR-COST.md), called **Cost**, and a simultaneous extension of two groups of vertices. All constants in the proof are absolute.

## 1. Choosing the graph and bounding the larger edges

Take a minimum-order counterexample at rank at most $`r=\lfloor\gamma k\rfloor`$, with $`\gamma\lt 1/10`$ to be fixed. Choose the reduced instance of [Large sets of movable positions](https://github.com/1337isnot1337/solved-conjectures/blob/07d307955b34f1bbc227683f0514b930391abd7e/results/blazsik-lemons-one-intersection/dense-blocks.md). Thus edges are inclusion-minimal, assigned to single types, and counts by increasing size have been maximized in lexicographic order. Let $`G`$ be the graph of edges of size two and $`\mathcal E`$ the family of all other edges. We have $`\Delta(G)\le k`$. For every vertex $`v`$,
```math
 |\{E\in\mathcal E:v\in E,\ |E|=j\}|
 \le k(j-1)r^{j-2}\qquad (3\le j\le r).
 \tag{1}
```
Indeed fix a type and one such edge through $`v`$. Any such edge contains one of the $`j-1`$ other vertices of the chosen edge. Start a separate search with each of those pairs. For any proper subset of an edge in the search, a witness of the same type meets the subset in one point by the reduction. Every edge extending the subset contains another point of the witness. Branch on at most $`r-1`$ such points, stopping at size $`j`$. This gives (1).

Use the constants of **Bounded**,
```math
 \tau=10^{-3},\quad \delta=10^{-14},\quad
 \epsilon=\delta/10000,\quad a=\tau^3/100 .
```
Call maximal cliques of $`G`$ of size at least $`(1-\delta)k`$ blocks, and let $`D`$ be their union. By the same structural reduction these are disjoint, each has size at most $`k`$, and any exterior vertex has at most one neighbor in a given block. Every subset of at least $`(1-\delta/2)k`$ points outside $`D`$ has at least $`\epsilon k^2`$ missing pairs. Indeed, if it had fewer, deleting the points missing more than $`k/20`$ neighbors among the others removes at most $`40\epsilon k`$ points. The remainder has minimum internal degree at least nine tenths of its size and hence is a clique by the reduction. It lies in a block, a contradiction. All size thresholds there apply since $`r\lt k/10`$.

For $`v\notin D`$ put $`Z_v=N_G(v)\cap D`$, $`m_v=|Z_v|`$. Split these outside vertices into $`H`$ with $`m_v\ge\tau k`$ and $`L`$ with $`m_v\lt \tau k`$. No auxiliary pairs are used.

We use $`W_{v,c}(z)`$ and $`S_v(z)`$ of **Cost** for $`\mathcal E`$. Thus $`W_{v,c}`$ sums, over edges through $`v`$, the products over their other vertices of $`z/k`$ plus the indicator of color $`c`$ at that vertex. We sum over colors after capping each weight at one to form $`S_v`$. Fix a large constant $`z_0`$ and small constants $`0\lt \nu\le\mu/16`$, $`0\lt \mu\le\lambda/16`$, $`0\lt \lambda\lt 1`$. Their order of choice is specified at the end. At the empty coloring (1) gives, for $`z=z_0+8`$,
```math
 W_{v,c}(z)\le \sum_{j=3}^r (j-1) z(\gamma z)^{j-2}\le\nu
 \tag{2}
```
by taking $`\gamma`$ sufficiently small. In particular $`S_v(z)\le\nu k`$.

## 2. Coloring the blocks

Color the blocks independently by uniform permutations, padding with dummy positions to size $`k`$. The following can be achieved at once.

1. There is no monochromatic edge inside $`D`$.
2. Each $`v\in H`$ has at least $`ak`$ repeats on $`Z_v`$, meaning positions in excess of the number of distinct colors.
3. For adjacent $`v,w\in L`$ with $`m_v\ge\delta k/4`$ and $`|Z_v\cap Z_w|\le m_v/4`$, at least $`m_v/4`$ positions in $`Z_v`$ have colors absent on $`Z_w`$.
4. $`S_v(z_0+4)\le\mu k`$ at every vertex.

Use **Cost** with $`\eta=100\delta`$. Property 4 has exponentially small charges at every resource and in each group, by (2) and the exposure lemma with parameters $`\nu,\mu`$. All positions retain their colors. For the first three properties forbid individual atoms with coefficient one, one term per group.

To obtain property 1 forbid each monochromatic prescription for an edge meeting each block at most once. An edge using two positions of a block is already proper. At any position there are at most $`\delta k+1`$ pairs leaving its block, each with $`k`$ prescriptions of probability $`1/k^2`$. At a block and image resource we may sum over $`k`$ positions with just the one specified color. In both cases their total charge is at most $`2(\delta+1/k)e^{2\eta}`$. For larger edges (1) gives at most
```math
 2\sum_{j=3}^{r} k(j-1)r^{j-2} k(e^\eta/k)^j
 \le 2\sum_{j\ge3}(j-1)\gamma^{j-2}e^{\eta j}.
```
Take $`\gamma`$ small enough that the last sum is below $`\delta`$.

For property 2 prescribe the colors of a fixed $`M=\lfloor\tau k\rfloor`$ vertices of $`Z_v`$. They are independent and uniform, being in distinct blocks. The aggregate probability of fewer than $`ak`$ repeats there is at most
```math
 \binom{M}{l}\exp(-(M-l)(M-l-1)/(2k))
 \le \exp(-\tau^2 k/5),\qquad l=\lceil ak\rceil .
```
Indeed one could delete $`l`$ positions to leave distinct colors, and $`a\log(e\tau/a)\lt \tau^2/100`$. The factor $`2e^{\eta M}`$ still leaves an exponentially small charge.

For property 3 prescribe $`Z_v\cup Z_w`$. Exposing $`Z_w`$ first leaves independent choices on $`Z_v\setminus Z_w`$, excluding at most one color per position. Failure requires at least $`m_v/2`$ of these choices to hit colors on $`Z_w`$. The probability is at most $`2^{m_v}(2\tau)^{m_v/2}\le e^{-2m_v}`$. Here $`\eta(2\tau k)\le m_v`$, so the charge is again exponentially small. Each resource occurs in only polynomially many of the tests for properties 2 and 3, by the degree bound in $`G`$ and the size of a block. All individual atomic charges are below $`1/4`$, and the bounds above give total charge below $`\eta/4`$ per resource for large $`k`$. This proves the four properties.

## 3. Saving colors outside the blocks

Keep $`D`$ fixed. Independently try a uniform color at each point of $`L`$. Call a color heavy at $`u`$ if the old $`W_{u,c}(z_0+4)`$ is at least one. Discard every heavy trial. Erase every remaining trial on an edge made monochromatic in $`D\cup L`$, erasing at all its positions in $`L`$. The resulting partial coloring is proper. Write $`U`$ for the uncolored positions in $`L`$.

For a constant $`\sigma>0`$ we will obtain
```math
 |\{\text{colors of fixed neighbors of }v\text{ in }G\}|
 +|N_G(v)\cap U|\le (1-\sigma)k\qquad(v\in U).
 \tag{3}
```
We will also obtain $`S_v(z_0)\le\lambda k`$ for every vertex. Here fixed means colored after the erasures.

### Pair conflicts

First count savings from the pairs alone, before discarding heavy colors. This is the pair argument of Section 4 of **Bounded**, with $`P=G`$. Here are the details and probability bounds needed. For $`v\in L`$ write $`T_v=N_G(v)\cap L`$. If $`m_v+|T_v|\le (1-\epsilon)k`$ or $`Z_v`$ already has at least $`\epsilon k`$ repeats, (3) follows with $`\sigma\le\epsilon`$. For each other $`v`$ define witnesses of a color $`c`$ as follows. All positions of a witness must try $`c`$, which must be absent on their neighbors in $`D`$.

* For $`m_v\lt \delta k/4`$ use nonadjacent pairs in $`T_v`$. This set of vertices has size at least $`(1-\delta/2)k`$, so at least $`\epsilon k^2`$ pairs qualify before testing colors. Each pair has at least $`k/2`$ permitted common colors by the definition of $`L`$.
* Otherwise use a single $`w\in T_v`$ with $`|Z_v\cap Z_w|\le m_v/4`$ and require that $`c`$ occurs on $`Z_v`$. At most $`4(\delta k+1)`$ vertices of $`T_v`$ fail the overlap test, by summing incidences from $`Z_v`$ out of the blocks. This leaves at least $`k/2`$ positions. Each has at least $`\delta k/20`$ permitted colors by property 3 and the bound of fewer than $`\epsilon k`$ repeats.

Let $`X_v`$ count colors with a witness, and $`Y_v`$ those with some witness having a position in a monochromatic pair in $`D\cup L`$ under the original trials. Each color counted by $`X_v-Y_v`$ saves at least one unit in (3) if the corresponding trials survive the other deletions.

There is an absolute constant $`\beta>0`$ such that $`\mathbb E(X_v-Y_v)\ge\beta k`$. For each permitted witness of size $`q`$ and its color $`c`$, require the witness trials and forbid $`c`$ at all other points of $`T_v`$ and all other neighbors of the witness in $`L`$. This has probability at least $`k^{-q}(1-1/k)^{4k}`$. For a given color the resulting events are disjoint, and that color then contributes one. The two counts above give the bound, independent of $`\gamma,z_0,\lambda,\mu,\nu`$.

The probability that $`X_v-Y_v\lt \beta k/2`$ is $`\exp(-\Omega(k))`$. Indeed the concentration argument in Section 4 of **Bounded** applies here with certificate size at most four. For either count $`F`$, changing a trial can lose only its former color. One certificate per counted color involves at most $`4k`$ trials in all. Hence for $`F_i`$ the minimum obtained by varying trial $`i`$ we have $`0\le F-F_i\le1`$ and $`\sum_i(F-F_i)^2\le4k`$. The stated entropy estimate there gives $`\log\mathbb E e^{t(F-\mathbb EF)}\le8t^2 k`$ for $`|t|\le1`$. Apply it separately to deviations of $`\beta k/4`$.

### Other erasures

The following count avoids any bound on the number of trials that can affect a larger edge near $`T_v`$. Call a color lost at $`v`$ if some position $`u\in T_v`$ tries it and either it is heavy at $`u`$ or the position belongs to a monochromatic edge of $`\mathcal E`$ in $`D\cup L`$ after heavy trials are discarded.

For $`u\in T_v`$ and a color $`c`$ use the following atoms as explanations of loss.

* For a heavy color, prescribe $`c`$ just at $`u`$.
* For a light color, take each edge of $`\mathcal E`$ through $`u`$ in $`D\cup L`$ whose positions in $`D`$ all have color $`c`$. Prescribe $`c`$ throughout its nonempty part in $`L`$, provided the color is light at all those positions.

Set $`\eta=k^{-4}`$ for this stage. Attach the cost $`e^{\eta h}k^{-h}`$ to an explanation of $`h`$ positions. At a given $`u,c`$ the sum is at most
```math
 \frac{e^\eta}{k}\min(1,W_{u,c}(z_0+4)).
```
For the light case use the factors at uncolored vertices, which are at least $`e^\eta/k`$, and those at fixed positions of color $`c`$, which are at least one. Thus the sum for all explanations at $`v`$ is at most $`e^\eta\mu k`$, since $`|T_v|\le k`$.

Put $`t=\lceil\beta k/4\rceil`$. Forbid every consistent combination of explanations for $`t`$ distinct colors at $`v`$, one per color. The atoms for different colors have disjoint prescribed positions. Use coefficient one for each combination, once per unordered choice. The aggregate charge is at most
```math
 2(e^\eta\mu k)^t/t!=\exp(-\Omega(k))
```
when $`\mu`$ is sufficiently small in terms of $`\beta`$.

We also bound the charge using any one trial $`w`$ across **all** $`v`$. Among individual explanations using $`w`$, there are at most $`k`$ choices of $`v`$ per heavy trial color there. For the light explanations, each edge through $`w`$ can be used with at most $`k`$ different roots $`u`$ and at most $`k`$ choices of $`v`$ per root. For each light color at $`w`$, the cost summed over the eligible edges before those multiplicities is at most $`(e^\eta/k)W_{w,c}(z_0+4)\lt e^\eta/k`$, by the same factor calculation. Consequently the total individual cost using $`w`$ is polynomial in $`k`$. Mark the explanation using $`w`$ in a combination. For each such explanation the remaining cost is bounded by $`(e^\eta\mu k)^{t-1}/(t-1)!`$. This proves an exponentially small charge at $`w`$ for the combinations.

### Simultaneous choice

Use the weighted lemma with $`\eta=k^{-4}`$. For each failure of pair savings, use the full trial assignments on its determining positions as forbidden atoms, one term per group. Only $`O(k^2)`$ trials are needed per vertex, since the test uses pairs only, and each trial occurs in tests for only $`O(k^2)`$ vertices. Thus the exponential factor in the charge is bounded, and the sum at any resource is exponentially small. Include the combinations for lost colors above. Finally include the groups of the exposure lemma in **Cost** with parameters $`\mu,\lambda`$, for the trials retained after the heavy colors are discarded. They give $`S_v(z_0)\le\lambda k`$ before the remaining erasures. This bound persists after erasures. All resource and group bounds hold simultaneously.

At most $`t-1`$ colors are lost at each tested vertex. Discarding heavy trials cannot create a monochromatic pair. The surviving witnesses therefore give (3) with $`\sigma=\min(\epsilon,\beta/4)`$.

## 4. Extending both remaining groups

Set $`\rho=\sigma e^{-4/a}/4`$ and take $`z_0=1/\rho`$. For $`R\subseteq U\cup H`$ let $`N(R)`$ count assignments on $`R`$ proper together with the fixed positions. For every $`v\in R`$ we claim
```math
 N(R)\ge\rho k N(R\setminus\{v\}).
 \tag{4}
```
Use induction on $`|R|`$, starting with $`N(\varnothing)=1`$. Choose a uniform proper assignment on $`R\setminus\{v\}`$. The expected number of colors forbidden at $`v`$ by $`\mathcal E`$ is at most $`\lambda k`$. Indeed specifying color $`c`$ on $`q`$ chosen positions of $`R\setminus\{v\}`$ costs probability at most $`(\rho k)^{-q}`$, by deleting those positions and applying (4) on smaller sets. For a given color, sum over the edges through $`v`$ that can forbid it, and cap the answer at one. All fixed positions in such an edge other than $`v`$ must already have that color. Thus the corresponding product in $`W_{v,c}(z_0)`$ pays the bound, since the uncolored factors are $`1/(\rho k)`$. The claim follows from $`S_v(z_0)\le\lambda k`$.

For $`v\in H`$ there are always at least $`ak`$ colors available after checking pairs alone. The repeats on $`Z_v`$ persist and $`G`$ has maximum degree at most $`k`$. Thus (4) follows when $`a-\lambda\ge\rho`$.

Suppose $`v\in U`$. By (3) at least $`\sigma k`$ colors remain after checking its pairs with fixed positions and with $`U`$. We must account for its neighbors in $`R\cap H`$, in the presence of all larger-edge constraints. Write $`Q=R\setminus\{v\}`$. For each $`w\in Q\cap H`$ let $`q_w`$ be the number of possible colors there with the rest of $`Q`$ held fixed. Under the uniform proper assignment on $`Q`$,
```math
 \Pr(q_w\lt ak/2)\le \lambda/\rho .
 \tag{5}
```
To see this, first sample uniformly on $`Q\setminus\{w\}`$. For $`q_w\lt ak/2`$ at least $`ak/2`$ colors must be forbidden by larger edges. The expectation bound just proved applies here too, so the fraction of these assignments is at most $`2\lambda/a`$. Each contributes fewer than $`ak/2`$ extensions, whereas the average is at least $`\rho k`$ by induction. This proves (5).

List the neighbors of $`v`$ in $`Q\cap H`$ in any order. Let $`M_i`$ count the colors remaining after also checking the first $`i`$ of them. For the next neighbor $`w`$, condition on all positions of $`Q`$ except $`w`$. The set counted by $`M_i`$ is then fixed, and the color of $`w`$ is uniform among its $`q_w`$ possibilities. On $`q_w\ge ak/2`$ the chance to lose a color is at most $`2M_i/(ak)`$. In the other case at most one color is lost. Thus
```math
 \mathbb E M_{i+1}\ge (1-2/(ak))\mathbb E M_i-\lambda/\rho.
```
After at most $`k`$ neighbors this leaves an expected number of available colors at least
```math
 \sigma k e^{-4/a}-k\lambda/\rho
```
for large $`k`$. Subtract at most $`\lambda k`$ in expectation for the larger edges at $`v`$. This proves (4) provided $`\lambda\le\rho^2/2`$ and $`0\lt \rho\lt 1`$.

To collect the constants, the pair estimates first give $`\beta`$ and $`\sigma`$ (decrease $`\beta`$ to at most one). These give $`\rho,z_0`$. Choose $`\lambda>0`$ with $`\lambda\le\min(\rho^2/2,a/2)`$, then $`\mu\le\min(\lambda/16,\beta/1000)`$ positive and $`\nu=\mu/16`$. Finally take $`\gamma>0`$ sufficiently small for (2), the block charges and $`\gamma\lt 1/10`$. All estimates now hold for sufficiently large even $`k`$.

Taking $`R=U\cup H`$ in the induction gives a proper coloring. This contradicts the assumed counterexample and proves the theorem.
