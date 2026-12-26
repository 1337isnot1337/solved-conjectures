# Crossings of the origin in the one-sided Erdős–Ney interval model

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the crossing criterion

Erdős and Ney asked how many intervals cross the origin in Question 2′ of *Some Problems on Random Intervals and Annihilating Particles*, Annals of Probability **2** (1974), 828–839, <https://doi.org/10.1214/aop/1176996551>. We answer the almost sure finite-or-infinite question of their Section 5 for the one-sided model and give an asymptotic count in the infinite case. The model and question are on pp. 828–829, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2>.

Site $`i\in\mathbb Z`$ represents $`[i,i+1)`$. A white interval extends its left end by one with probability $`p`$, a black interval with probability $`q`$. Throughout the proof

```math
0\lt q\lt p\le1.
```

The choices are independent at distinct boundaries and fresh at each integer step. All moves are simultaneous. Equivalently, each site whose right neighbour has a different colour takes that neighbour's old colour with the probability for that colour. Other sites keep their colour. A run of length one translates if both its ends move. It vanishes if its right end alone moves.

Write $`C(t)`$ for the number of changes of colour at site zero in steps $`1,\ldots,t`$. This is the crossing interpretation by changes of state on p. 829. The initial colours at $`i\ge0`$ are independent with white probabilities $`u_i\in[0,1]`$ and are independent of the updates. Sites to the left have no influence on site zero. The original proof uses independence of initial colours in its block estimates on pp. 831 and 837, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=10>.

Set

```math
R=\frac pq,\qquad
\theta=\frac{q(1-p)}{p(1-q)},\qquad
\rho=1-\theta=\frac{p-q}{p(1-q)},\qquad b_i=\rho u_i.
```

Let $`T_a(k)`$ be the number of independent Bernoulli trials of parameter $`a`$ through the $`k`$th success. Use independent trial sequences for the two waiting times in the next probability. For integers $`1\le i\lt j`$ put

```math
\begin{aligned}
h(i,j)&=\Pr\bigl(T_q(i+1)\lt T_p(j)\bigr),
\\ w_i&=\sum_{j>i} b_i b_j\left(\prod_{i\lt k\lt j}(1-b_k)\right)h(i,j),
\\ W(t)&=\sum_{1\le i\le t} w_i,\qquad W(\infty)=\sum_{i\ge1}w_i .
\end{aligned}
\tag{1}
```

The empty product is one. The coefficients before $`h(i,j)`$ sum over $`j`$ to at most $`b_i`$, by telescoping.

**Theorem 1.** For every such profile the following conclusions hold almost surely.

- If $`W(\infty)\lt\infty`$, there are only finitely many changes. The final colour is black when $`\sum_i u_i\lt\infty`$ and white when $`\sum_i u_i=\infty`$.
- If $`W(\infty)=\infty`$, each colour occurs arbitrarily late and
  $`C(t)\sim 2W(t)`$.

This includes **every deterministic colouring** by taking $`u_i`$ equal to zero or one. For any random initial colouring independent of the dynamics, condition on that colouring and use its zero-one sequence in (1). The resulting test can depend on the realised sequence. Marginal probabilities alone need not suffice for dependent colours.

The strict inequality in (1) compares the departure of the last white site of one growing interval with the arrival of the first white site of the next. Ties leave no black time. The main issue is that the two intervals can meet before reaching the origin. We prove that the independent comparison in (1) still gives the right sum, with summable errors across dyadic scales.

### The logarithmic threshold

Erdős and Ney proved infinitely many crossings under $`\sum_i u_i=\infty`$ and an upper bound $`a\log\log i/i`$ with $`a\lt q/p`$. They proved finiteness for a lower bound of the same form with a sufficiently large constant. See pp. 830 and 839, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=12>. All profile bounds here are eventual and all logarithms are natural. Define

```math
a_* = \frac{1}{\rho\log R}.
```

**Theorem 2.** If $`u_i=O(\log\log i/i)`$, crossings occur infinitely often almost surely exactly when

```math
\sum_{i\ge3} b_i\exp\left(-\sum_{i\lt k\le Ri} b_k\right)=\infty .
\tag{2}
```

In particular, suppose $`a>0`$, $`c\in\mathbb R`$ and

```math
u_i=\frac{a\log\log i+c\log\log\log i+O(1)}{i}.
\tag{3}
```

There are infinitely many crossings almost surely precisely when

```math
a\lt a_*\qquad\text{or}\qquad a=a_*\ \text{ and }\ c\le 2a_* .
```

Otherwise the origin eventually stays white almost surely. At the pure critical profile $`u_i=a_*\log\log i/i`$ for all sufficiently large $`i`$,

```math
C(t)\sim \frac{(\log\log t)^2}{\log R}\qquad\text{almost surely}.
\tag{4}
```

An upper bound $`u_i\le a_*\log\log i/i`$ together with $`\sum_i u_i=\infty`$ suffices for infinitely many crossings. A lower bound $`u_i\ge a\log\log i/i`$ for any $`a>a_*`$ suffices for eventual white. At $`u_i\sim a_*\log\log i/i`$ either behaviour is possible, as (3) shows.

## 2. Descendants of a single white site

Write white as one. Independently at each site and step choose one of three instructions acting on the current site and its right neighbour.

| New value | Probability |
| --- | --- |
| Current site | $`1-p`$ |
| Right neighbour | $`q`$ |
| Maximum of the two | $`p-q`$ |

On inputs $`(0,1)`$ the probability of one is $`p`$. On $`(1,0)`$ the probability of zero is $`q`$. Each instruction preserves unions of white sets. Thus we can run all singleton starts in the **same** array of instructions and take the union of the descendants of initially white sites. This holds also for infinite sets, since any observation at finite time uses only finitely many inputs.

From a single white site $`i`$ the descendants form an interval of integer sites $`[L_i(t),R_i(t)]`$ until extinction. The endpoints start at $`i`$. At each step the left endpoint moves left with probability $`p`$ and the right endpoint moves left with probability $`q`$. The update sites $`L_i-1`$ and $`R_i`$ are distinct even at length one, so these trials are independent. Zero length is extinction. Extending the walks with fresh independent steps after extinction gives unrestricted walks with these laws.

This is the asymmetric directed compact percolation rule described by J. W. Essam and D. Tanlakishani, *Directed Compact Percolation II*, p. 70, <https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/6-jwe.pdf#page=4>, following Essam (1989), <https://doi.org/10.1088/0305-4470/22/22/020>. In the tilted coordinate $`y=2i+t`$ the two single-parent wetting probabilities are $`p_u=1-q`$ and $`p_d=p`$. The length grows with probability $`p(1-q)`$ and decreases with probability $`q(1-p)`$. Their (2.16) gives extinction probability $`\theta^m`$ for one initial run of length $`m`$, <https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/6-jwe.pdf#page=9>.

**Lemma 3.** The events that the respective singletons survive forever are independent, each with probability $`\rho`$. There are constants $`K,\eta>0`$ depending only on $`p,q`$ such that for every $`i,s`$ with $`s\ge0`$,

```math
\Pr(\text{singleton }i\text{ is alive at }s\text{ but eventually dies})
\le K e^{-\eta s}.
\tag{5}
```

We give the finite-set extinction argument explicitly. It adapts the product law and martingale argument of R. Sun, J. M. Swart and J. Yu, *Universality of the Brownian net*, Lemmas 4.3–4.4 and Proposition 4.5, especially (4.16)–(4.19), <https://arxiv.org/pdf/2401.09370v2#page=23>, <https://arxiv.org/pdf/2401.09370v2#page=24> and <https://arxiv.org/pdf/2401.09370v2#page=25>. For $`p\lt1`$, draw arrows from each new site to its inputs. Include displacements zero and one independently with probabilities $`\rho(1-q)`$ and $`\rho p`$ and condition on at least one arrow. The probability of that conditioning event is $`\rho`$, giving exactly the three instructions above. This one-sided kernel lacks the irreducibility on $`\mathbb Z`$ assumed in Lemma 4.4 and Proposition 4.5. We verify the needed fluctuation directly.

**Proof.** Suppose $`p\lt1`$. Start from a finite white set $`F`$, and let $`Z_t`$ be the size of its descendant set. With $`m`$ current runs the conditional increment is the sum of $`m`$ independent copies of $`X-Y`$, with independent Bernoulli variables of parameters $`p,q`$. All $`2m`$ growth and loss sites are distinct. At a one-site gap the growth trial uses the gap itself and the loss trial uses the white site immediately to its left. Since

```math
\mathbb E\theta^{X-Y}=(1-p+p\theta)(1-q+q/\theta)=1,
```

$`\theta^{Z_t}`$ is a bounded martingale. A strictly positive limit forces $`Z_t`$ eventually constant by discreteness. Whenever $`Z_t=k>0`$ the conditional probability that every run grows and none loses is at least $`[p(1-q)]^k`$. Thus the conditional probability of staying at $`k`$ for another $`n`$ steps is at most $`(1-[p(1-q)]^k)^n`$. Taking a countable union over starting times and positive $`k`$ excludes eventual constancy at a positive size. The martingale limit is therefore the indicator of extinction, giving extinction probability $`\theta^{|F|}`$.

By preservation of unions and finiteness of $`F`$, extinction from $`F`$ occurs exactly when each of its singleton starts eventually dies. The formula for every finite $`F`$ gives independence by inclusion-exclusion. When $`p=1`$ every singleton survives since its length cannot decrease.

Extinction at step $`r`$ requires the unrestricted length walk $`1+\sum_{v=1}^r(X_v-Y_v)`$ to equal zero then. Its increments are bounded with mean $`p-q>0`$, so the probability is exponentially small in $`r`$ by Hoeffding's inequality. Summing over $`r>s`$ proves (5). ∎

For $`p+q=1`$ the finite-set formula also follows from M. Katori, N. Konno and H. Tanemura, *Survival Probabilities for Discrete Time Models in One Dimension*, Theorem 1 and (1.6), <https://arxiv.org/pdf/cond-mat/9911388#page=3> and <https://arxiv.org/pdf/cond-mat/9911388#page=4>. Set $`p_1=p,p_2=1`$. A full start stays full, so (1.6) sums the binomial expansion with just the empty term omitted, giving survival probability $`1-(1-1/\alpha)^{|F|}`$ with $`\alpha=p^2/(2p-1)`$ and $`1-1/\alpha=\theta`$. The product law in this case is also the discrete backbone law of R. Sun and J. M. Swart after reversing time, *The Brownian net*, Proposition 1.14(i), <https://arxiv.org/pdf/math/0610625#page=15>. The independence in Lemma 3 concerns the survival indicators. Paths from different seeds share instructions.

Call a site **retained** if it is initially white and its singleton survives forever. The retentions are independent with probabilities $`b_i`$. Almost surely only finitely many eventually extinct singletons from $`i\ge0`$ ever contribute at the origin, by (5) and the fact that reaching zero takes at least $`i`$ steps. Each such contribution ends in finite time. A fixed surviving singleton also eventually leaves zero, since its unrestricted right endpoint has positive leftward speed $`q`$. Consequently changing finitely many initial colours under the same instructions has only a transient effect at zero.

## 3. Black gaps and local counts

If $`\sum_i u_i\lt\infty`$ there are almost surely only finitely many initial whites to the right, and $`W(\infty)\le\sum_i b_i\lt\infty`$. The preceding observations give eventual black. We henceforth assume $`\sum_i u_i=\infty`$. Almost surely there are infinitely many retained sites, by independence. We may omit the start at zero by the finite-modification observation.

For each retained $`i\ge1`$, let $`H_i`$ be the first time $`L_i`$ reaches zero and $`K_i`$ the first time $`R_i`$ reaches $`-1`$. Both are finite almost surely. Its times of covering zero form the nonempty integer interval $`[H_i,K_i)`$. Indeed, when the right end exits, the left end is already at most $`-1`$ and must have visited zero earlier. Each of $`H_i,K_i`$ is nondecreasing in the retained index. Left ends cannot pass one another, since they take unit steps or wait and on equality use the same instruction. The same reasoning applies to right ends.

Since $`H_i\ge i`$, these intervals are locally finite in time and white occurs arbitrarily late. The interior black runs in their union's complement are precisely

```math
[K_i,H_j),\qquad i\lt j\text{ consecutive retained sites},\quad K_i\lt H_j.
\tag{6}
```

Each completed gap gives two changes. This description ignores only a finite initial segment of the actual history, by (5).

### Selection within a block

Let $`N=2^n`$ and let $`G_N`$ count the gaps (6) with $`N\le i\lt 2N`$. Fix $`1\lt d\lt R`$ and $`B>8/q`$. Put $`M=\lceil BN\rceil`$. Below, positive constants in estimates may depend on the fixed rates and these choices. They are uniform in the profile.

Erdős and Ney already used multiplicative blocks, walk comparisons and early growth of separated seeds, particularly on pp. 830–831 and 837. Here two reductions bound the number of comparisons per block for every profile.

1. For $`i\lt j\le di`$ the probability that both are retained and $`K_i\lt H_j`$ is $`O(e^{-\eta i})`$ for some $`\eta>0`$. At time $`\lfloor i(d/p+1/q)/2\rfloor`$, a gap requires that the right end from $`i`$ has already exited or the left end from $`j`$ has yet to arrive. Both events on survival are bounded by unrestricted binomial tails with deviations of order $`i`$. This uses only the marginal walks and also bounds $`h(i,j)`$. There are $`O(N^2)`$ such pairs in the block.
2. Except on an event of probability $`O(Ne^{-\eta N})`$, all retained $`i`$ in the block have $`K_i\le M`$, by the same tail bound with a possibly smaller $`\eta`$. A successor $`j>M`$ then gives a gap since $`H_j\ge j`$. Uniformly for these pairs $`1-h(i,j)=O(e^{-\eta N})`$, since $`T_p(j)\ge j`$. The total successor weight for each $`i`$ is at most one, even if the successor is arbitrarily far away.

Take the increasing list of retained sites in $`[N,M]`$. Select consecutive pairs $`i,j`$ with $`N\le i\lt 2N`$ and $`j>di`$. If the last member of the list is in the block, select it too and count it as a gap without a comparison. It has an almost sure successor beyond $`M`$. For **any** list the number of selections is at most

```math
D=2+\left\lceil\frac{\log 2}{\log d}\right\rceil ,
```

since successive selected starts increase by a factor greater than $`d`$. This includes the possible last member.

### Truncation in time

Let $`s=\lceil A\log N\rceil`$ with $`A`$ large enough that the sum of (5) over $`[N,M]`$ is $`O(N^{-4})`$. For large $`N`$, $`s\lt N/2`$. Replace the list by the initially white singletons in $`[N,M]`$ still alive at $`s`$. Make the same selections. Count a selected pair if the right end from $`i`$ first reaches $`-1`$ at some $`r\le M`$, both intervals are alive through $`r`$ and $`L_j(r)>0`$. Count the selected last member as before. Denote this count by $`Y_N`$. For the finitely many small blocks we may set $`Y_N=0`$.

The early list differs from the retained list only if some early survivor dies later. Combining (5) with the two reductions gives

```math
0\le Y_N\le D,\qquad \Pr(Y_N\ne G_N)=O(N^{-4}).
\tag{7}
```

In particular $`Y_N=G_N`$ eventually almost surely. The advantage of $`Y_N`$ is independence across sufficiently separated scales. A singleton from $`k\in[N,M]`$ uses at update $`r\le M`$ only sites $`k-r\le x\le k`$. Including initial colours with $`r=0`$, all inputs obey

```math
N\le x+r\le 2M.
```

These deterministic bands are disjoint within each residue class of $`n`$ modulo a fixed integer $`l`$ with $`2^l>2(B+1)`$. Within each class the variables $`Y_{2^n}`$ are independent.

## 4. Comparison with two independent walks

We prove

```math
\left|\mathbb E Y_N-\sum_{N\le i\lt 2N}w_i\right|
=O\left(\frac{\log N}{\sqrt N}\right).
\tag{8}
```

This is summable over dyadic $`N`$. The proof conditions only on the initial colours and the instructions through time $`s`$. Call this information $`\mathcal F_s`$. It determines the early list and all the selections.

For a selected pair write $`x=R_i(s)`$, $`y=L_j(s)`$. We have

```math
i-s\le x\le i,\qquad j-s\le y\le j,\qquad
y-x>(d-1)N-s>1
```

for all sufficiently large $`N`$. Starting at $`x,y`$ at elapsed time zero, run two walks $`U,V`$ left at probabilities $`q,p`$. Use the actual steps of the respective inner ends until either interval dies or $`V-U\le1`$. After that step supply fresh independent trials. Before stopping, the sites $`U`$ and $`V-1`$ used for the next step are distinct and determined by the past. Thus given $`\mathcal F_s`$ these free walks are independent with the stated step probabilities. This argument applies separately to each selected pair.

Let $`\tau`$ be the first elapsed time with $`U=-1`$. The free test is $`V(\tau)>0`$. Its probability given $`\mathcal F_s`$ is $`\Pr(T_q(x+1)\lt T_p(y))`$. We compare the two tests in three steps.

**Contact.** Suppose both singletons survive. If they ever overlap or become adjacent, their union is then an interval and remains one, by preservation of unions and the evolution of a single interval. At the exit of the right end from $`i`$, a gap would require $`R_i=-1`$ and $`L_j\ge1`$, impossible after such contact. Thus a true gap has no prior contact and passes the free test. A free success can fail the actual test only through contact by $`\tau`$, a late exit $`s+\tau>M`$, or a later death of some early survivor. The late exit has exponentially small conditional probability by the binomial tail bound. We charge later deaths **after averaging**, using (5) for the whole list.

**A free success after contact.** For $`m=\lceil A'\log N\rceil`$, first consider exits with $`1\le V(\tau)\le m`$. Conditional on $`\mathcal F_s`$, the time $`\tau`$ is independent of the full walk $`V`$ and satisfies

```math
\Pr(\tau=r\mid\mathcal F_s)
=q\Pr(\mathop{\mathrm{Bin}}(r-1,q)=x)
\le \frac{K}{\sqrt N}.
\tag{9}
```

Indeed a nonzero mass requires $`r-1\ge x\ge N/2`$, and the largest binomial atom is $`O((r-1)^{-1/2})`$ by Stirling's bounds for fixed $`0\lt q\lt1`$. The expected number of times $`V`$ spends at levels one through $`m`$ is at most $`m/p`$, by geometric waiting times. Summing over $`r`$ therefore bounds this exit probability by $`Km/(p\sqrt N)`$.

At first contact the free difference $`V-U`$ equals one. If subsequently $`V(\tau)>m`$, the difference must have risen by at least $`m`$ since contact. Its increments have mean $`q-p\lt0`$ and are bounded. For small fixed $`\lambda>0`$ their exponential moment at $`\lambda`$ is less than one. Starting afresh at first contact, the exponential of $`\lambda`$ times the change in the difference is a nonnegative supermartingale. The maximal inequality on finite horizons, followed by passage to the limit, bounds the chance of this rise by $`e^{-\lambda m}`$. Choose $`A'`$ so this is at most $`N^{-3}`$.

**Returning to the original starts.** Couple the two shorter waiting times $`T_q(x+1),T_p(y)`$ to the longer ones in (1) by appending $`i-x`$ and $`j-y`$ independent geometric waits respectively. Given the added durations $`a,b`$ and the shorter $`p`$-time $`v`$, a change of strict order requires the shorter $`q`$-time to lie in $`[v-a,v+b]`$. There are at most $`1+a+b`$ possible integers and $`\mathbb E(a+b\mid\mathcal F_s)\le s/q+s/p`$. By independence and (9), the cost is $`O((1+s)/\sqrt N)`$.

There are at most $`D`$ comparisons given $`\mathcal F_s`$. Summing the bounds and averaging gives (8) with the ideal sum temporarily replaced by the expected sum of $`h(i,j)`$ over early selections, counting a selected last member as one. Replacing the early list by the retained list costs $`O(DN^{-4})`$. For retained sites the probability of being consecutive is exactly

```math
b_i b_j\prod_{i\lt k\lt j}(1-b_k).
```

The last-member term collects the entire successor mass beyond $`M`$, since there are infinitely many retentions almost surely. Restoring the short pairs and replacing one by $`h(i,j)`$ for the far pairs costs only exponentially small errors by Section 3. This proves (8).

## 5. From gaps to the number of crossings

If $`W(\infty)\lt\infty`$, (8) gives $`\sum_n\mathbb E Y_{2^n}\lt\infty`$. By (7) the number of gaps is finite almost surely. Under our current assumption $`\sum_i u_i=\infty`$ white occurs arbitrarily late, so the final colour is white.

Suppose now that $`W(\infty)=\infty`$. In each independent residue class of Section 3 let $`S_k`$ be the sum of the first $`k`$ local counts and $`m_k=\mathbb E S_k`$. Then $`\mathop{\mathrm{Var}} S_k\le Dm_k`$. If the means diverge, take the first deterministic index $`k_r`$ with $`m_{k_r}\ge r^2`$. Chebyshev's inequality bounds

```math
\Pr\bigl(|S_{k_r}-m_{k_r}|>\varepsilon m_{k_r}\bigr)
\le \frac{D}{\varepsilon^2 r^2}.
```

By Borel–Cantelli, $`S_{k_r}/m_{k_r}\to1`$ almost surely. The overshoot in the mean is at most $`D`$, so $`m_{k_{r+1}}/m_{k_r}\to1`$. Monotonicity interpolates between these indices. A class of finite total mean contributes only finitely much almost surely. Summing the finitely many classes, using the eventual equality in (7) and the summable errors in (8), gives the gap asymptotic at complete dyadic blocks.

A partial last block costs $`O(1)`$ almost surely in the count by (7) and $`O(1)`$ in weight by (8). Thus the number of gaps indexed by $`i\le t`$ is asymptotic to $`W(t)`$. To count gaps that have begun by time $`t`$, replace $`i\le t`$ by $`K_i\le t`$. We have $`K_i\ge i+1`$, and the second reduction of Section 3 and Borel–Cantelli give $`K_i\le (B+1)i`$ eventually. Apart from finitely many exceptions the discrepancy comes from $`t/(B+1)\lt i\le t`$, meeting a bounded number of blocks. It too is $`O(1)`$ almost surely. At most one started gap is unfinished at time $`t`$. Counting two changes for each complete gap proves Theorem 1.

### What the boundary process counts

For the alternating particles of the one-sided interval representation, place a boundary at $`k`$ between different colours at $`k-1,k`$, of the colour at $`k`$. It moves left precisely when site $`k-1`$ changes. A stationary boundary and an incoming one at the same destination annihilate. Indeed, if $`D_k`$ records an old boundary and $`M_k`$ its move, the new boundary indicator at $`k`$ is

```math
(D_k-M_k)+M_{k+1}\pmod 2,
```

because the two adjacent sites flip with indicators $`M_k,M_{k+1}`$. This also handles consecutive simultaneous moves.

Write $`C_z(t)`$ for the count at site $`z`$, so $`C_0=C`$. Let $`P(t)`$ count distinct particles reaching zero by time $`t`$, either requiring a surviving landing or including attempts annihilated on arrival. Every departure from zero requires an earlier successful arrival or the initial occupant. Every attempt from one changes site zero. Allowing either convention for the initial occupant yields

```math
C_{-1}(t)-1\le P(t)\le C_0(t)+1.
\tag{10}
```

Translate the proof to site $`-1`$, omitting the transient starts at $`-1,0`$. For the original indices $`i,j\ge1`$ the waiting times now require $`i+2,j+1`$ successes. The corresponding sum differs from $`W(t)`$ by $`O(1)`$ uniformly in $`t`$. For $`j\le di`$ both comparisons cost exponentially little. For $`j>di`$ the two extra geometric waits cost $`O(N^{-1/2})`$ per pair by (9) and the shift argument of Section 4. Their weights sum to at most $`D`$ per block by counting consecutive retained pairs, including a possible successor beyond $`M`$. A unit shift of the index cutoff costs at most one. Hence (10) gives the same dichotomy and divergent-case equivalent $`2W(t)`$ for these counts.

The counts can differ at finite times. We do not count repeated waiting times at zero or give the distribution of the finite total. This conclusion concerns only the boundary dynamics just specified. If black is faster one can exchange colours. If $`q=0\lt p`$, white is irreversible and there is at most one change at zero. In that case any initial white at a nonnegative site reaches zero almost surely.

Equal rates, the symmetric single-type Question 1, two-sided motions and the continuous-time processes of Section 4 of the original paper are outside the theorem. For a different setting with a common continuous-time walk kernel see D. Griffeath, *Annihilating and coalescing random walks on* $`\mathbb Z^d`$ (1978), <https://doi.org/10.1007/BF00535688>.

## 6. The sparse criterion and both equality cases

Assume $`u_i=O(\log\log i/i)`$. If $`\sum_i b_i\lt\infty`$ both series converge. Otherwise replace $`h(i,j)`$ in (1) by $`\mathbf 1_{\{j>Ri\}}`$. We show that this replacement has bounded total absolute error.

Outside the window $`|j-Ri|\le\sqrt i\log i`$, the error in the probability is $`O(\exp(-\eta\log^2 i))`$. At either edge of the window the two means $`(i+1)/q,j/p`$ differ by order $`\sqrt i\log i`$ and are both of order $`i`$. Split the comparison at their rounded midpoint and use binomial tails. Monotonicity in $`j`$ extends the bounds outwards. Multiply by the successor weights, of total mass at most one for each $`i`$. Inside the window the entire error at $`i`$ is at most

```math
b_i\sum_{|j-Ri|\le\sqrt i\log i} b_j
=O\left(\frac{(\log\log i)^2\log i}{i^{3/2}}\right).
```

Both errors are summable. There is almost surely a successor, so the step comparison asks exactly for retention at $`i`$ and no retention in $`(i,Ri]`$. Hence

```math
W(t)=\sum_{1\le i\le t} b_i\prod_{i\lt k\le Ri}(1-b_k)+O(1).
\tag{11}
```

On the tail $`b_k\to0`$ and $`\sum_{k>i} b_k^2=o(1)`$. Expanding the logarithm of the product gives $`\exp(-\sum_{i\lt k\le Ri} b_k+o(1))`$. This proves (2).

For (3) put $`\Lambda_i=\log\log i`$ and set $`\alpha=a\rho\log R`$, $`\gamma=c\rho\log R`$. Both iterated logarithms in (3) vary by $`o(1)`$ uniformly over $`(i,Ri]`$. Since $`\sum_{i\lt k\le Ri}1/k=\log R+O(1/i)`$,

```math
\sum_{i\lt k\le Ri} b_k=\alpha \Lambda_i+\gamma\log \Lambda_i+O(1).
```

The summand in (2) is therefore within fixed positive factors of

```math
\frac{(\log\log i)^{1-\gamma}}{i(\log i)^\alpha}.
```

With $`v=\log\log x`$ the corresponding tail integral becomes $`\int^\infty e^{(1-\alpha)v}v^{1-\gamma}\,dv`$. It diverges for $`\alpha\lt1`$ and converges for $`\alpha>1`$. At $`\alpha=1`$ it diverges exactly for $`\gamma\le2`$, including the integral of $`1/v`$ at equality.

For the pure critical formula the exponent sum is $`\Lambda_i+o(1)`$. The term in (11) is asymptotic to $`\Lambda_i/(i\log i\log R)`$, giving (4) by integration and Theorem 1. For the exact two-term formula with $`a=a_*,c=2a_*`$ and zero remainder, the exponent sum is $`\Lambda_i+2\log \Lambda_i+o(1)`$. The same calculation gives $`C(t)\sim 2\log\log\log t/\log R`$ almost surely.

Finally, use the same independent uniform variables for initial colours in two ordered profiles and the same instructions thereafter. The white sets stay ordered. Finite initial exceptions have only transient effects by Section 2. Below the pure critical profile black occurs arbitrarily late by comparison, and divergent white mass supplies arbitrarily late white by retention. Above a strictly supercritical profile eventual white follows by comparison from below. This proves Theorem 2.

### Relation to fixed gaps

In the coordinate $`s=\log i`$, the step comparison in (11) looks for an empty interval of length $`\ell=\log R`$ following a point. S. Asmussen, J. Ivanovs and A. Rønn Nielsen, *Time inhomogeneity in longest gap and longest run problems*, Theorem 3.1 and Remark 3.1, <https://arxiv.org/pdf/1510.00579#page=4> and <https://arxiv.org/pdf/1510.00579#page=5>, give the corresponding first-gap test for an inhomogeneous Poisson process. For infinite total intensity their integral is

```math
\int_0^\infty \mu(s)\exp\left(-\int_s^{s+\ell}\mu(v)\,dv\right)ds.
```

With $`\mu(s)=\rho(a\log s+c\log\log s)`$ on the tail this already gives the same two critical coefficients in the fixed-gap problem. Here the reduction to (11) requires control of moving, interacting ends.

For arbitrary starts such a reduction can fail. Take $`p=1,q=1/2`$ and place whites exactly at the positive powers of two. Every white is retained and each successor has $`j=2i=Ri`$, so the strict step comparison always fails. Yet

```math
h(i,2i)=\Pr\bigl(\mathop{\mathrm{Bin}}(2i-1,1/2)\ge i+1\bigr)\longrightarrow\tfrac12
```

by symmetry and the binomial atom bound. Theorem 1 gives $`C(t)\sim\log_2 t`$ almost surely. Counting all ties in the step comparison would instead double the leading term. The independent waiting times in (1) retain the fluctuations at this spacing.
