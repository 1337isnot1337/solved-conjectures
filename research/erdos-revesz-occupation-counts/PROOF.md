# Sites visited exactly r times by a simple random walk on the line

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`S_0=0`$ and let the increments be independent fair signs. For integers $`n\ge0`$ and $`r\ge1`$ write

```math
L_n(a)=\#\{0\le j\le n:S_j=a\},\qquad
f_r(n)=\#\{a\in\mathbb Z:L_n(a)=r\}.
```

Let $`B(n)`$ count the undirected edges crossed exactly once in the first $`n`$ steps. Use natural logarithms and set $`h_n=\log(n+2)`$ and $`\ell_r=1+\log r`$.

Erdős and Révész ask for the lower and upper limits of $`f_r(n)`$, allowing $`r`$ to depend on $`n`$. See *Problems and Results on Random Walks* (1987), pp. 59, 62–63, §2.4, Question 13, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. The explicit ranges in this paper give a partial answer. A separate block test gives a necessary and sufficient condition for each unscaled upper threshold, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/CRITERION.md>. Theorem 1 compares many levels on the same path. Theorems 2 and 3 concern the counts themselves for prescribed levels.

**Theorem 1 (simultaneous comparison).** There is an absolute $`C`$ such that almost surely, for all sufficiently large $`n`$ and every $`1\le r\le n+1`$,

```math
\left|f_r(n)-\frac{B(n)}2\right|
 \le C\left(\sqrt{B(n)\ell_r h_n}+\ell_r h_n\right). \tag{1}
```

On one event of probability one, $`\sup_{r\ge1} f_r(n)=O(h_n^2)`$ and every sequence of positive integers $`R(n)`$ with $`\log R(n)=o(\log n)`$ satisfies

```math
\max_{1\le r\le R(n)} |f_r(n)-f_1(n)|=o((\log n)^2). \tag{2}
```

On that event, for every $`1\le r(n)\le R(n)`$, the set of subsequential limits of $`f_{r(n)}(n)/(\log n)^2`$ is $`[0,1/16]`$. Both choices may use the whole path. This includes every fixed multiplicity.

**Earlier results.** Major proved the singleton order and discussed fixed and growing levels in Remark 4, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=2> and <https://www.renyi.hu/~major/articles/random-walk.pdf#page=10>. The numerical endpoint comes entirely from Chenxu Feng and Chenxu Hao, Theorem 1.1, <https://arxiv.org/pdf/2511.21602v2#page=2>. The edge limsup $`1/8`$ and its factor of two relative to the singleton limsup are due to the earlier Kiwi proof S1264, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/b030974a84e5cad39b7a5ba1c3996634f488f03e/results/analysis-probability-and-optimization/s1264-once-crossed-edge-limsup/PROOF.md#L3-L12>. We prove (1), (2) and the unscaled results without using either numerical constant.

## 1. Reading the path outwards from its endpoint

Fix an integer $`x`$ and a positive integer $`k`$. Stop at $`T(x,k)`$, the time of visit $`k`$ to $`x`$. Recurrence makes all these times finite almost surely. We work with this stopped walk without conditioning on its duration. At each site place an independent stack of independent fair arrows, reading the next unused arrow at each departure. This produces the required walk. The following crossing chains are the discrete Ray–Knight construction. Compare B. Tóth, §3, <https://math.bme.hu/~balint/cikkek/favo2_ap.pdf#page=5>.

Suppose $`x>0`$. Write $`D_a`$ for the number of crossings from $`a+1`$ to $`a`$. Exactly $`k-1`$ arrows have been used at $`x`$. These determine both $`D_{x-1}`$ and the number of departures to the right from $`x`$. For $`0\le a\lt x`$ net flow gives $`D_a+1`$ departures to the right from $`a`$. The last departure there is to the right. Thus $`D_{a-1}`$ is the number of left arrows before the $`(D_a+1)`$st right arrow. At each step the required number of right arrows depends only on stacks strictly above $`a`$.

Consequently $`X_t=D_{x-1-t}`$, $`0\le t\le x`$, is a Markov chain on nonnegative integers with kernel

```math
P(i,j)=\binom{i+j}{i}2^{-i-j-1}. \tag{3}
```

Every visit to $`a`$ in this interval, including the initial visit to zero, has a departure. Its local time is $`1+D_a+D_{a-1}`$. Each transition $`i\to j`$ therefore contributes one site to level $`1+i+j`$. Its corresponding edge has $`2i+1`$ crossings. Edges outside the interval from zero to $`x`$ have zero net flow and hence an even number of crossings. Thus

```math
B(T(x,k))=\#\{0\le t\lt x:X_t=0\}. \tag{4}
```

To the left of zero start with $`D_{-1}`$ and to the right of $`x`$ start with the right departures from $`x`$. Read each side outwards. At a site reached $`i`$ times from its inner neighbor, there are $`i`$ departures back to that neighbor. The last departure is inward if $`i>0`$. The fresh stack gives the number $`j`$ of outward departures with law

```math
Q(i,j)=\binom{i+j-1}{i-1}2^{-i-j}\quad(i\ge1),\qquad Q(0,0)=1. \tag{5}
```

The site's local time is $`i+j`$. The only site still to count is $`x`$, with local time $`k`$. For $`x=0`$ the middle chain is empty, $`B=0`$, and the starting populations on the two sides come from the first $`k-1`$ origin arrows. Conditional on these populations the two chains are independent because they use disjoint fresh stacks. Reflection handles $`x\lt0`$.

## 2. Visits to a state before hitting zero

The offspring generating function is $`g(s)=1/(2-s)`$. In $`Q`$ the next population is the sum of the offspring of the current particles. In $`P`$ one extra parent joins them before reproduction. Iterating and telescoping gives

```math
g_t(s)=g^{\circ t}(s)=1-\frac{1-s}{1+t(1-s)},\quad
\sum_j P^t(i,j)s^j
  =g_t(s)^i\prod_{b=1}^t g_b(s)
  =\frac{g_t(s)^i}{1+t(1-s)}. \tag{6}
```

For $`Q^t`$ the generating function is just $`g_t(s)^i`$. The extra factor in (6) is a geometric generating function with largest atom $`1/(t+1)`$. Convolution cannot increase that maximum, so

```math
P^t(j,0)=\frac1{t+1}\left(\frac t{t+1}\right)^j,\qquad
P^t(j,j)\le\frac1{t+1}. \tag{7}
```

In particular $`P^t(0,0)=1/(t+1)`$, including $`t=0`$. The sum diverges. If the return probability were less than one, the number of visits from zero would have a geometric distribution with finite expectation. Thus zero is recurrent and irreducibility gives almost sure hitting from every state.

For either chain let $`G(i,j)`$ be the expected number of visits to $`j\ge1`$ before first hitting zero, counting the initial state. We claim

```math
\sup_i G(i,j)\le G(j,j)\le C(1+\log j). \tag{8}
```

Stop at the first visit to $`j`$ for the first inequality. For $`P`$ let $`R_z=\sum_{t\ge0}z^tP^t`$, $`0\lt z\lt1`$. The generating function of the first hitting time of zero from $`j`$ is $`R_z(j,0)/R_z(0,0)`$ by decomposition at that time. By symmetry of (3) the discounted killed diagonal is

```math
G_z(j,j)=R_z(j,j)-\frac{R_z(j,0)^2}{R_z(0,0)}
  \le R_z(j,j)+R_z(0,0)-2R_z(j,0).
```

The difference is a square divided by $`R_z(0,0)`$. By (7) the upper bound is at most

```math
2\sum_{t\ge0}\frac{1-(t/(t+1))^j}{t+1}
\le 2\sum_{u\ge1}\frac1u\min(1,j/u)\le C(1+\log j).
```

Let $`z\uparrow1`$ on the killed side by monotone convergence.

For $`Q`$ each initial particle independently has surviving descendants at generation $`t`$ with probability $`p=1/(t+1)`$, by (6). Given survival, their number has mass $`p(1-p)^{b-1}`$ at $`b\ge1`$. Given any positive number of surviving families the sum has largest atom at most $`p`$. Hence $`Q^t(j,j)\le p\min(1,jp)`$. The same sum proves (8), and the survival bound gives almost sure extinction from any finite state.

## 3. One half per excursion

Fix $`r\ge1`$. Score a transition $`i\to j`$ by one when $`i+j=r-1`$ for $`P`$ or $`i+j=r`$ for $`Q`$, and by zero otherwise. By the binomial theorem,

```math
\sum_{i=0}^{r-1}P(i,r-1-i)=\frac12,\qquad
\sum_{i=1}^{r}Q(i,r-i)=\frac12. \tag{9}
```

For either chain let $`V`$ be the total score up to first hitting zero. Include the step into zero, and take $`V=0`$ if the initial state is zero. Multiply the expected visits to each positive source state by the probability of scoring from there. Only states at most $`r`$ occur in this sum. By (8) and (9), $`\sup_i\mathbb E_i V\le A=C_0\ell_r`$ for an absolute $`C_0\ge1`$.

Now start $`P`$ at zero and let $`W`$ be the score up to the first **return** to zero, including a possible immediate loop. Before that return the expected number of visits to each state is one. For zero this counts the starting time. For $`i>0`$ sum over paths from zero to $`i`$ with no intervening zero, allowing previous visits to $`i`$. Reversal preserves each path probability by (3) and gives exactly the first-hit paths from $`i`$ to zero. These have total probability one. Thus $`\mathbb EW=1/2`$ by (9), for every $`r`$.

For every integer $`p\ge1`$,

```math
\sup_i\mathbb E_i\binom Vp\le A^p,\qquad
\mathbb E\binom Wp\le \tfrac12 A^{p-1}. \tag{10}
```

Indeed, group the subsets of $`p`$ scored transitions by their earliest selected step. Condition through that step. The remaining score has the first-hit law from the new state, including the empty future at zero. Inductively the expected number of ways to select the other $`p-1`$ steps is at most $`A^{p-1}`$. Sum over all possible earliest choices using the respective first moments. Nonnegativity justifies the sums regardless of excursion length.

## 4. The cutoff in space and the choice of time

For independent successive $`P`$ excursions with scores $`W_b`$, (10) gives for $`u\ge1`$ and deterministic $`m\ge0`$

```math
\begin{aligned}
\mathbb P(V>3Au)&\le 2e^{-u},
\\ \mathbb P\left(\left|\sum_{b=1}^m W_b-m/2\right|>
 C(\sqrt{mAu}+Au)\right)&\le2e^{-u}.
\end{aligned} \tag{11}
```

For the first inequality expand $`\mathbb E(1+1/(2A))^V\le2`$ and use $`\log(1+1/(2A))\ge1/(3A)`$. For the second, if $`|\lambda|\le1/(4A)`$, set $`v=e^\lambda-1`$. Since $`A|v|\le2A|\lambda|\le1/2`$, absolute convergence gives

```math
\mathbb Ee^{\lambda W}\le1+\frac v2+
 \frac{A|v|^2}{2(1-A|v|)}
 \le 1+\lambda/2+C_1 A\lambda^2.
```

Thus $`\log\mathbb Ee^{\lambda(W-1/2)}\le C_1 A\lambda^2`$. For $`m>0`$ use either sign of $`\lambda`$ with magnitude $`\min(1/(4A),\sqrt{u/(C_1mA)})`$ in Markov's inequality. The exponent is at most $`-u`$ for a sufficiently large absolute $`C`$ in (11). The empty sum is deterministic.

For each fixed $`x,k,r`$ extend the middle chain beyond its length $`|x|`$ by fresh transitions from its terminal state. For $`x=0`$ start an auxiliary chain at zero with no original transitions. The original score before the first zero is bounded by the extended first-hit score. From the first zero onwards take the successive full excursion scores of the extension. Write $`B=B(T(x,k))`$. By (4) there are exactly $`B`$ excursion starts in the original transition indices. Only the last such excursion can be cut short. Consequently the score from those starts lies between

```math
\sum_{b=1}^{(B-1)_+}W_b\quad\text{and}\quad\sum_{b=1}^B W_b.
```

For $`B=0`$ both sums vanish. Bounding the sums for every deterministic index first avoids any assumption about their law given $`B`$. Their centers differ by at most $`1/2`$. The two outer chains have the first-hit bound uniformly in their initial states. The site $`x`$ adds at most one.

Fix a deterministic $`N\ge1`$ and take $`u=12\log(N+2)`$. Use (11) for the three first-hit scores and for every $`0\le m\le N`$, at each

```math
|x|\le N,\qquad 1\le k,r\le N+1.
```

The failure probability after the union bound is $`O((N+2)^{-8})`$. Each extension may be made separately since failure of the stopped comparison forces a failure of the indicated bounds on every extension. The comparisons at the stopped times use $`h_N`$ in the error term, regardless of how long the walk took. By Borel–Cantelli they hold for all sufficiently large $`N`$. Now set $`x=S_N`$ and $`k=L_N(x)`$. Then $`T(x,k)=N`$, proving (1).

## 5. The order bound and the numerical constant

First bound the edge count independently. For $`d\le N`$ let $`Y_d=\sum_{t=0}^{d-1}\mathbf1_{\{X_t=0\}}`$ in a $`P`$ chain. From (7),

```math
\sup_{i\ge0,\ 0\le d\le N}\mathbb E_i Y_d\le H_N=\sum_{j=1}^N\frac1j,
\qquad
\mathbb E_i\binom{Y_d}p\le H_N^p,
```

for all positive integers $`p`$. For the second inequality choose the earliest selected zero and restart one step later with a shorter horizon, as in (10). The first argument of (11) gives $`\mathbb P_i(Y_d>3H_Nu)\le2e^{-u}`$. Take $`d=|x|`$ in (4), use the same $`u`$ and sum over the $`O(N^2)`$ pairs $`x,k`$ in §4. The same eventual selection proves $`B(n)=O(h_n^2)`$ almost surely.

For $`r\le n+1`$ we have $`\ell_r=O(h_n)`$, and for larger $`r`$ the count is zero. This gives the uniform order bound. For $`R=R(n)`$ as in Theorem 1, eventually $`R\le n+1`$, so (1) implies

```math
\frac{\max_{r\le R}|f_r(n)-f_1(n)|}{h_n^2}
 \le C'\left(\sqrt{\ell_R/h_n}+\ell_R/h_n\right)\longrightarrow0.
```

This proves (2) path by path. The time when the right side becomes small can depend on the chosen sequence.

We now use Feng and Hao's Theorem 1.1, <https://arxiv.org/pdf/2511.21602v2#page=2>, that almost surely $`\limsup_n f_1(n)/(\log n)^2=1/16`$. At every return to zero $`B=0`$, so (1) gives $`f_1(n)=O(h_n)`$ along these infinitely many times. The normalized liminf is zero. The singleton count changes by at most one per step, and its normalized increments tend to zero since $`f_1(n)=O(h_n^2)`$. For each intermediate value, take successive crossings from below. Their overshoots tend to zero. The endpoints are subsequential limits by definition.

By (2) exactly the same subsequences give the same limits at all admissible levels. By (1) for $`r=1`$ this also holds for $`B(n)/(2(\log n)^2)`$, in agreement with S1264. No numerical input was used before the singleton limsup.

## 6. Missing a prescribed level

**Theorem 2 (unscaled lower limit).** For each deterministic sequence of positive integers $`r(n)`$, with no growth restriction,

```math
\liminf_{n\to\infty} f_{r(n)}(n)=0\qquad\text{almost surely}. \tag{12}
```

Along any prescribed infinite subsequence on which $`r(n)\to\infty`$, the zero counts have positive upper frequency almost surely, measured within that subsequence. The event of probability one may depend on the sequence and subsequence. For bounded levels (12) already follows from Bálint Tóth's multiple covering theorem, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=357>. We include an argument for that case in §10.

Here is an identity for counting sites with an atypical history. After first hitting $`a`$, consider its first $`r-1`$ excursions back to $`a`$ on the infinite walk. Let $`E_a`$ be the same event $`E`$ of those excursions in coordinates translated to start at zero, and $`D`$ their total duration under this common law. Then

```math
\sum_a\mathbb P(L_n(a)=r,E_a)
 =\sum_{d=0}^n\mathbb P(E,D=d)\,\mathbb E f_1(n-d)
 \le 2\mathbb P(E). \tag{13}
```

Indeed, after first hitting $`a`$ at time $`v`$, run the excursions and then avoid $`a`$ for $`n-v-d`$ steps. By the strong Markov property the factors for the hit and final avoidance together, summed over $`v\le n-d`$ and $`a`$, give the singleton mean at time $`n-d`$.

To check that mean, let $`H_a(z)`$ generate the first hitting time of $`a`$, with $`H_0=1`$, and $`F(z)`$ the first positive return time to zero. For $`0\le z\lt1`$,

```math
U(z)=\sum_{j\ge0}\mathbb P(S_j=0)z^j=(1-z^2)^{-1/2},
\qquad 1-F=1/U.
```

These follow from the central binomial coefficients and renewal at the first return. Since $`H_a U`$ generates the probabilities of being at $`a`$, we have $`\sum_a H_a=1/((1-z)U)`$. The tail of the first return has series $`(1-F)/(1-z)`$. Their product, $`(1+z)/(1-z)`$, gives $`\mathbb E f_1(0)=1`$ and $`\mathbb E f_1(n)=2`$ for $`n\ge1`$. In particular taking $`E`$ certain gives $`\mathbb E f_r(n)\le2`$ for every $`r`$.

## 7. Four-step bridges

Fix $`n,r`$. Reveal the positions at times divisible by four through $`n`$ and the entire final incomplete block. Given this information $`\mathcal F`$, the interiors of the complete four-step bridges are independent, each uniform given its endpoints. Put $`p_a=\mathbb P(L_n(a)=r\mid\mathcal F)`$. Let $`J_a`$ count complete blocks with both endpoints equal to $`a`$ or both equal to $`a+1`$. Then

```math
p_a\le C(1+J_a)^{-1/2}. \tag{14}
```

In each such bridge the number of interior visits to $`a`$ has atoms at zero and one of mass at least $`1/6`$. Among the six returning paths from $`a`$ use $`++--`$ and $`+-+-`$, and from $`a+1`$ use $`++--`$ and $`-++-`$. For the difference of two independent copies, each of $`\pm1`$ thus has mass at least $`1/36`$. The squared modulus of the characteristic function of one copy is at most $`1-2(1-\cos t)/36`$. Fixed boundary visits only change the phase. Multiplication over bridges bounds the modulus for $`L_n(a)`$ by $`\exp(-cJ_at^2)`$ on $`[-\pi,\pi]`$. Fourier inversion gives (14).

For any fixed positive integer $`M`$,

```math
\mathbb E\sum_{a:J_a\lt M}p_a
 \le2\mathbb P\left(\mathop{\mathrm{Bin}}(\lfloor(r-1)/4\rfloor,1/256)\lt M\right). \tag{15}
```

At each site group the first $`r-1`$ excursions in disjoint fours, discarding any remainder. A group of four consecutive excursions $`a,a+1,a`$ has probability $`4^{-4}`$ independently across groups before imposing any time constraint. If the group starts at $`u`$, the first multiple of four $`v\ge u`$ has $`v+4\le u+7`$. On $`L_n(a)=r`$ this supplies a complete returning block counted by $`J_a`$, distinct for each successful group. Thus on that event $`J_a\lt M`$ implies fewer than $`M`$ successful groups. Apply (13) to the latter excursion event and use $`\mathcal F`$-measurability of $`J_a`$ to get (15).

Set $`\delta=1/100`$. Choose $`M`$ large enough for (14) to be at most $`\delta`$ when $`J_a\ge M`$, then $`r_0`$ large enough for (15) to be at most $`\delta/4`$ for all $`r\ge r_0`$. Since $`\mathbb E\sum_a p_a\le2`$, two applications of Markov's inequality give probability at least $`1/2`$ to the data satisfying both $`\max_a p_a\le\delta`$ and $`\sum_a p_a\le8`$.

Given such data consider the events $`A_a=\{L_n(a)=r\}`$ for $`|a|\le n`$. Join distinct sites at distance at most six. A bridge interior can reach only sites within three of its starting point. Thus each event is independent of the joint collection at its nonneighbors, and the degree is at most twelve. For $`x_a=2p_a`$ we have $`p_a\le x_a\prod_{b\sim a}(1-x_b)`$ since $`(1-2\delta)^{12}>1/2`$.

The local lemma gives probability at least $`\prod_a(1-x_a)`$ of avoiding all the events. Indeed, induct on the size of a set of other events being avoided to bound the conditional probability of $`A_a`$ by $`x_a`$. First condition on avoiding the nonneighbors, which leaves probability $`p_a`$. If neighbors remain, dividing by the conditional probability of avoiding them costs at most $`\prod_{b\sim a}(1-x_b)^{-1}`$ by the induction hypothesis applied successively. This also ensures all conditioning events have positive probability. Multiply the resulting avoidance bounds. Here the product is at least $`\exp(-4\sum_a p_a)\ge e^{-32}`$. Averaging over the data yields

```math
\inf_{n\ge0,\ r\ge r_0}\mathbb P(f_r(n)=0)\ge \tfrac12 e^{-32}. \tag{16}
```

## 8. From a marginal probability to upper frequency

Uniformly over $`a\in\mathbb Z`$ and $`r\ge1`$,

```math
\mathbb P(L_n(a)=r)\le C/\sqrt{n+1}. \tag{17}
```

In §6's notation $`F=zH_1`$ by the first step and symmetry, $`H_a=H_1^{|a|}`$ by nearest-neighbor motion, and $`(1-F)/(1-z)=(1+z)U`$. The series of the left side is therefore

```math
H_a F^{r-1}\frac{1-F}{1-z}
 = z^{r-1}(1+z)H_{|a|+r-1}U.
```

The coefficient is the sum of the point probabilities at $`|a|+r-1`$ at times $`n-r+1`$ and $`n-r`$, omitting negative times. A possible count requires $`2(r-1)\le n`$. The maximal binomial atom bound gives (17).

Fix deterministic $`n_1\lt n_2\lt\cdots`$ and target integers $`r_j\ge1`$. Let $`I_j`$ indicate any prescribed condition on $`f_{r_j}(n_j)`$ with $`\mathbb E I_j\ge c>0`$ eventually. Then almost surely

```math
Y=\limsup_{J\to\infty}\frac1J\sum_{j=1}^J I_j\ge c.
```

To see this, permute the first $`b`$ increments. Later positions agree and only sites in $`[-b,b]`$ can have different local times. A change of the indicator requires one of these sites to have local time $`r_j`$ on at least one of the two paths. Both paths have the original law, so by (17) the expected fraction of changed indicators is $`O_b(J^{-1}\sum_{j\le J}(n_j+1)^{-1/2})=O_b(J^{-1/2})`$. Markov's inequality and Borel–Cantelli along powers of two give convergence of this fraction to zero almost surely. Between powers of two it is at most twice the next such fraction.

Thus $`Y`$ is invariant almost surely under each finite permutation. The group is countable, so each rational cut of $`Y`$ agrees up to a null set with the intersection of its translates, an invariant event. The Hewitt–Savage zero-one law makes $`Y`$ constant almost surely. Bounded reverse Fatou gives $`\mathbb E Y\ge c`$, as claimed.

Apply this to (16) along the given subsequence. Any unbounded deterministic sequence has a deterministic subsequence tending to infinity, proving (12) in that case.

## 9. Producing a site with exactly r visits

**Theorem 3 (unscaled upper limit).** Fix $`D>0`$ and a positive integer $`m`$. There is a constant $`c(D,m)>0`$ such that for all sufficiently large $`n`$,

```math
\inf_{2\le r\le D\sqrt n}\mathbb P(f_r(n)\ge m)\ge c(D,m). \tag{18}
```

For each deterministic positive integer sequence $`r(n)`$ with $`2\le r(n)\le D\sqrt n`$ infinitely often for some fixed $`D`$, almost surely $`\limsup_n f_{r(n)}(n)=\infty`$. In fact the events $`f_{r(n)}(n)\ge m`$ have positive upper frequency within any given infinite deterministic subsequence satisfying these bounds. The infinite limsup also holds for each eventually-one sequence. In particular it holds for each deterministic $`r(n)=O(\sqrt n)`$.

We use a $`Q`$ chain $`Z`$ from §1. Write $`\mathbb P_i`$ when $`Z_0=i`$. A transition with endpoints summing to $`r`$ gives a site of local time $`r`$ at a return to zero. We need several such transitions far from the origin, with a bound on the time spent by the walk.

**Controlling the population.** For integers $`T,K\ge1`$ and $`i\le K`$,

```math
\mathbb P_i\left(\max_{0\le s\le T} Z_s>MK\right)
 \le \exp\left(-(M/3-1)K/T\right). \tag{19}
```

The offspring law has mean one and variance two. Thus $`Z`$ is a nonnegative martingale and $`\mathbb E_i(Z_T-i)^2=2iT`$ by conditional variance. For $`z=1+1/(2T)`$, (6) gives $`\mathbb E_i z^{Z_T}=(1+1/T)^i\le e^{K/T}`$. The geometric family series converge there since $`z\lt1+1/T`$. Apply the maximal inequality to the nonnegative submartingale $`z^{Z_s}`$ and use $`\log z\ge1/(3T)`$.

**A trial that can be repeated.** Let

```math
I_r=[\lceil r/4\rceil,\lfloor3r/4\rfloor]\cap\mathbb Z,\qquad r\ge2.
```

This interval is nonempty and closed under $`i\mapsto r-i`$. There is an absolute $`M\ge60`$ with the following property. For every fixed $`0\lt\eta\lt1`$, starting at any $`i\in I_r`$, the chance of finding a transition with both endpoints in $`I_r`$ and sum $`r`$ within $`t=\max(1,\lfloor\eta r\rfloor)`$ steps, before exceeding $`Mr`$, is at least $`c_\eta>0`$ uniformly in $`r`$. Stop immediately at the first such success.

For large $`r`$ with $`t\ge4`$, let $`H`$ count the desired transitions in the first $`t`$ steps, temporarily ignoring the cap. From (5),

```math
\sum_{j\in I_r}Q(j,r-j)
 =\tfrac12\mathbb P\{1+\mathop{\mathrm{Bin}}(r-1,1/2)\in I_r\}\ge1/4.
```

For $`\lceil t/2\rceil\le s\lt t`$ put $`p=1/(s+1)`$, so $`1/t\le p\le2/t\le1/2`$. For $`i,j\in I_r`$ the case of exactly one surviving family in §2 gives

```math
Q^s(i,j)\ge i p^2(1-p)^{i+j-2}
 \ge \frac r{4t^2}e^{-8r/t},
```

using $`\log(1-p)\ge-2p`$. Sum over these at least $`t/3`$ indices and multiply by the transition weights above. Since $`r/t\ge1`$, this gives $`\mathbb E_i H\ge e^{-8r/t}/48`$.

For an upper bound from an arbitrary state $`b`$, condition on the number of surviving families after $`s\ge1`$ steps. For $`p=1/(s+1)`$ and $`j\in I_r`$,

```math
Q^s(b,j)=p\sum_{a\ge1}\mathbb P(\mathop{\mathrm{Bin}}(b,p)=a)
     \mathbb P(\mathop{\mathrm{Bin}}(j-1,p)=a-1)
 \le \frac C{\sqrt{sr}}.
```

Indeed the sum of $`a`$ positive geometric sizes equals $`j`$ when the $`a`$th success occurs on trial $`j`$. The maximal atom of the second binomial is at most $`C/\sqrt{(j-1)p(1-p)}`$ by Stirling's bounds, and $`j\ge r/4`$ with $`r`$ large. The first transition contributes at most one. Thus by (9),

```math
\sup_b\mathbb E_b H\le1+C\sum_{s=1}^t(sr)^{-1/2}\le C_2.
```

After the first success the expected number remaining is at most $`C_2`$ by the strong Markov property. Hence $`\mathbb P_i(H>0)\ge e^{-8r/t}/(48(1+C_2))`$. Choose $`M\ge60`$ so $`M/3-1\ge8+\log(96(1+C_2))`$. Then (19) with $`K=r,T=t`$ costs at most half this lower bound. Since $`r/t\le2/\eta`$ here, the remaining probability is bounded below in terms of $`\eta`$. For the finitely many remaining $`r`$ at fixed $`\eta`$, use the single transition $`i\to r-i`$ of positive probability. This includes $`1\to1`$ for $`r=2`$.

We also need extinction within $`T=\lfloor\eta K\rfloor`$ steps from $`i\le K`$ without exceeding $`MK`$. For large $`K`$ the probability is at least

```math
\left(\frac T{T+1}\right)^i-e^{-(M/3-1)K/T}
 \ge e^{-K/T}-e^{-(M/3-1)K/T},
```

by (6) and (19). This has a positive lower bound depending only on $`\eta`$ since $`1\le K/T\le 2/\eta`$.

## 10. The time available before and after a return

At $`\tau_K=\inf\{s:L_s(0)=K+1\}`$, the walk has made $`K`$ excursions from zero. By §1 the starting populations to the right and left are $`i`$ and $`K-i`$, with $`i\sim\mathop{\mathrm{Bin}}(K,1/2)`$. Conditional on these counts the two chains $`Z^+,Z^-`$ are independent with law $`Q`$. Counting edge crossings in both directions gives

```math
\tau_K=2\sum_{s\ge0}(Z_s^++Z_s^-),\qquad
L_{\tau_K}(\pm a)=Z_{a-1}^\pm+Z_a^\pm\quad(a\ge1).
```

Charge each transition its starting population, including the final transition into zero. For large $`K`$ both starting populations lie in $`[0.45K,0.55K]`$ with probability at least $`1/2`$ by Chebyshev's inequality. Condition on any such pair.

Fix $`D,m`$ from (18) and $`M`$ from §9. Put $`D_*=\max(1,D)`$. Choose $`0\lt\delta\lt1`$ small and then $`0\lt\eta\lt10^{-4}`$ small so that

```math
2M\left((m+3)\eta D_*^2+60\delta^2\right)\lt1/2.
```

For $`2\le r\le D\sqrt n`$ set $`K=\max(r,\lfloor\delta\sqrt n\rfloor)`$, $`T=\lfloor\eta K\rfloor`$. For all sufficiently large $`n`$ we have $`T\ge\eta\delta\sqrt n/4`$ uniformly.

On the left require extinction by $`T`$ without exceeding $`MK`$, as above. On the right first keep the population in $`[0.4K,0.6K]`$ for $`T`$ steps. By the maximal inequality for $`(Z_s-i)^2`$ the latter failure probability is at most $`2iT/(0.05K)^2\le440\eta\lt1/2`$. Subsequent transitions on the right now represent sites farther than $`T`$ from zero.

**Entering the trial interval.** The current right state is at least $`\lceil r/4\rceil`$. If it lies in $`I_r`$ start the trials immediately. Otherwise it exceeds $`h=\lfloor3r/4\rfloor`$ and necessarily $`K>r`$. Run until first entering $`[0,h]`$. From any $`i>h`$ the probabilities $`Q(i,j)`$ are nondecreasing for $`0\le j\le h`$, by the ratio $`(i+j)/(2(j+1))`$ for $`j\lt h`$. Conditional on entering at the next step the probability of landing in $`I_r`$ is at least $`|I_r|/(h+1)\ge1/3`$. The last inequality follows by writing $`r=4a+b`$, $`0\le b\le3`$. Sum over entrance times and preceding states, using almost sure extinction. Requiring entrance within $`60K`$ steps costs at most $`K/(60K+1)`$ by survival from a starting state at most $`K`$. Requiring the maximum through entrance to be at most $`MK`$ costs at most $`1/M`$ by the martingale inequality. A positive absolute lower bound remains.

**Placing the sites.** Request $`m`$ successive successful trials from §9, each stopped at its first success. The new state is again in $`I_r`$, so the joint conditional probability is at least $`c_\eta^m`$ by the strong Markov property. Each trial takes between one and $`T`$ transitions for large $`n`$, giving distinct sites. Finally require extinction within another $`T`$ steps under the cap $`MK`$. All stages together have probability bounded below in terms of $`D,m`$. On their intersection

```math
\tau_K\le2MK\big((m+3)T+60K\mathbf1_{\{K>r\}}\big)\lt n/2,
```

because $`K\le D_*\sqrt n`$ and the extra entrance stage can occur only when $`K=\lfloor\delta\sqrt n\rfloor`$.

**Preserving the sites.** The requirements through $`\tau_K`$ concern only the stopped path. By the strong Markov property of the walk, the next $`n`$ steps start afresh at zero. The probability they stay strictly between $`-T`$ and $`T`$ is at least

```math
\cos(\pi/(2T))^n\ge \exp(-C n/T^2),\qquad T\ge2.
```

Indeed $`\psi(x)=\cos(\pi x/(2T))`$ vanishes at the endpoints, lies in $`[0,1]`$ on this interval and has one-step average $`\cos(\pi/(2T))\psi(x)`$ in the interior. Iterate for the walk killed at the endpoints, using $`\psi(0)=1`$. This lower bound is uniformly positive here. The $`m`$ chosen sites keep their counts until time $`n`$, proving (18).

**Bounded levels in Theorem 2.** Fix a positive integer $`k`$. Take $`K=\lfloor\delta\sqrt n\rfloor`$, $`T=\lfloor\eta K\rfloor`$ with fixed $`0\lt\eta\lt10^{-4}`$ and sufficiently small $`\delta>0`$. After balancing, on both sides require the first $`T`$ steps in $`[0.4K,0.6K]`$. For large $`n`$ these states exceed $`2k+1`$. Require first entrance into $`[0,2k+1]`$ to land in $`[k+1,2k+1]`$ within $`60K`$ steps under the cap $`MK`$. The preceding ratio argument gives probability at least $`1/2-1/60-1/M`$ on each side. Require the next step to be zero, of probability at least $`2^{-(2k+1)}`$.

Every positive population now exceeds $`k`$, as does $`K+1`$. Thus all visited sites have more than $`k`$ visits and the range contains $`[-T,T]`$. We have $`\tau_K\le4MK(T+60K+1)\lt n/2`$ by the choice of $`\delta`$. Confinement as above prevents new sites. This gives probability bounded below in terms of $`k`$ for all sufficiently large $`n`$. In particular, for any prescribed $`1\le r(n)\le k`$ apply §8 to $`f_{r(n)}(n)=0`$. This completes (12).

## 11. The unscaled conclusions

For each fixed $`m`$ apply §8 to (18) on the prescribed subsequence. Intersect the resulting events over positive integers $`m`$ to get infinite limsup. For an eventually-one sequence the singleton limsup theorem suffices. There is also an elementary proof. Between first hitting $`jm`$ and first hitting $`(j+1)m`$, the chance of taking $`m`$ right steps immediately is $`2^{-m}`$. These trials for $`j\ge0`$ are independent by the strong Markov property and succeed infinitely often almost surely. At each success the $`m`$ fresh sites are singletons. Again intersect over $`m`$. A sequence bounded by $`D\sqrt n`$ eventually either takes values at least two infinitely often or is eventually one. This proves Theorem 3.

The lower cutoff in (18) matters. A $`Q`$ transition of sum one must be $`1\to0`$ and ends that side. The sparse singleton obstruction is discussed in the source notes, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/REVIEW.md>.

If visits are counted from step one, a single bin changes by at most one, which suffices for the normalized assertions. For the unscaled assertions use the exact translated walk $`(S_{j+1}-S_1)_{0\le j\le n-1}`$, with horizon $`n-1`$ and target $`r(n)`$. Its increments are independent fair signs. For $`n\ge2`$ replace $`D`$ by $`\sqrt2 D`$ in the diffusive bound. The shift preserves the relative frequencies along the shifted subsequences.
