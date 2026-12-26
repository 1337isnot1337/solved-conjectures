# Exact visit counts near the upper envelope of local time

OpenAI Codex and Cinna Davis · 26 December 2026

Start at $`S_0=0`$ and take independent fair steps of size one on the integers. Write

```math
L_n(x)=\#\{0\le j\le n:S_j=x\},\qquad
f_k(n)=\#\{x\in\mathbb Z:L_n(x)=k\},\qquad
M_n=\max_x L_n(x).
```

Here $`k\ge1`$. Fix a deterministic sequence of positive integers $`r(n)`$. All almost sure assertions are for that sequence. In particular, the exceptional set can depend on it. Logarithms are natural unless a base is shown.

## Results

**Integral test.** Let $`g(t)\asymp\log\log t`$ be eventually nondecreasing. Define

```math
I(g)=\int^\infty g(t)^{3/2}e^{-g(t)/2}\,\frac{dt}{t}.
```

For any fixed $`C\ge0`$ the following implications hold.

* If $`I(g)=\infty`$ and eventually $`r(n)\le\sqrt{ng(n)}+C\sqrt{n/g(n)}`$, then almost surely $`\limsup_n f_{r(n)}(n)=\infty`$.
* If $`I(g)\lt\infty`$ and eventually $`r(n)\ge\sqrt{ng(n)}-C\sqrt{n/g(n)}`$, then almost surely $`f_{r(n)}(n)=0`$ eventually.

In the two-sided band $`r(n)=\sqrt{ng(n)}+O(\sqrt{n/g(n)})`$ the liminf is zero almost surely by the upper bound in §II alone. For the general zero liminf, even with no band assumption, see Theorem 2 of the companion proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/PROOF.md>. Neither implication above uses that theorem.

For $`g_c(t)=2\log\log t+c\log\log\log t`$, putting $`u=\log\log t`$ gives an integral comparable at infinity to $`\int^\infty u^{(3-c)/2}\,du`$. Thus the infinite limsup includes **equality at 5**. For example, any sequence eventually bounded by $`\sqrt{2n\log\log n}`$ qualifies, with no restriction on oscillations. Rounding the curves for $`c=5`$ and $`c=6`$ gives different answers even though both targets are asymptotic to $`\sqrt{2n\log\log n}`$.

**Selected intervals.** Let $`J`$ be any deterministic set of sufficiently large integers. For $`j\in J`$ choose deterministic $`H_j\asymp\log j`$, with fixed comparison constants. Write

```math
I_j=[2^j,2^{j+1})\cap\mathbb Z,\qquad
w_j=H_j^{3/2}e^{-H_j/2},\qquad
F_j=\{n\in I_j:r(n)^2\le nH_j\}.
```

* If $`\sum_{j\in J}w_j=\infty`$ and $`|F_j|\ge\delta 2^j`$ for some fixed $`\delta>0`$ on all sufficiently late selected intervals, the limsup is infinite almost surely already on $`\bigcup_{j\in J} F_j`$.
* If $`\sum_{j\in J}w_j\lt\infty`$, almost surely only finitely many $`n\in\bigcup_{j\in J} I_j`$ with $`r(n)^2\ge nH_j`$ have $`f_{r(n)}(n)>0`$. This direction has no density requirement.

These are sufficient conditions for arbitrary prescribed targets. They do not classify all sequences with sparse low values or give a sharp normalization for growing counts. A common probability-one assertion of zero liminf for every sequence would fail, since each path supplies the sequence $`L_n(0)`$.

**Question and precedents.** P. Erdős and P. Révész ask about the two limits with the multiplicity allowed to depend on time in *Problems and Results on Random Walks* (1987), §2.4, question 13, p. 62. See <https://doi.org/10.1007/978-94-009-3965-3_6>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. Question 12 concerns simultaneous avoidance of a range of visit counts. The next page discusses Major's normalized singleton result.

The leading scale for the maximum comes from H. Kesten, *An iterated logarithm law for local time*, <https://doi.org/10.1215/S0012-7094-65-03245-X>. E. Csáki's integral test for the supremum of **Wiener** local time has the same integral with $`a=\sqrt g`$ and the factor $`a^3`$. See *Probability Theory and Related Fields* **83** (1989), 207–217, equation (1.10), <https://doi.org/10.1007/BF00333148> and <https://link.springer.com/content/pdf/10.1007/BF00333148.pdf#page=3>. A large supremum alone gives no guarantee of even one site at a prescribed integer level. Here the lower bound must produce arbitrarily many distinct sites at that exact level at the same time.

**Proof guide.** Sections I–II derive the discrete maximum bound. Sections III–V give a shorter proof when nearby times offer many different targets. Sections VI–X treat repeated values by nesting intervals of no return. Section XI combines different heights in a block and proves the endpoint directly. Section XII proves the selected-interval result and deduces the integral test, including jumps of $`g`$. An appendix supplies the estimates at smaller multiplicities. We use the strict ballot identity, reflection, Stirling bounds, the strong Markov property, standard martingale inequalities, Borel–Cantelli and the Hewitt–Savage zero-one law.

## I. Returns to a site

At horizon $`N`$ use a height parameter $`h`$ and the scales

```math
R=\sqrt{Nh},\qquad B=N/R=R/h,\qquad W=B^2=N/h,\qquad D=B/h,\qquad RD=W.
```

Usually $`h\to\infty`$ with $`h\le C_0\log\log N`$ for fixed $`C_0`$. The upper estimates also hold uniformly above a sufficiently large absolute lower cutoff on $`h`$. Integer intervals contain all integers between the indicated endpoints. Constants may change between occurrences and may depend on fixed band widths and the fixed number $`m\ge1`$ of sites requested. In particular $`R=o(W)`$, $`\sqrt R=o(B)`$ and $`D\to\infty`$.

Let $`\tau_a`$ denote the first passage from 0 to $`a\ge0`$. Write $`T_{x,K}`$ for the first hit of $`x`$ followed by $`K`$ complete excursions from $`x`$, so $`L_{T_{x,K}}(x)=K+1`$. Successive passages over one unit add independently. Each excursion consists of one step and a return passage over one unit. Consequently

```math
T_{x,K}\ \stackrel{\mathrm{law}}{=}\ K+\tau_{|x|+K}.
```

Given the excursion signs, each side forms an independent forest. On a specified side let $`Z_s`$ count steps away from $`x`$ across the edge from distance $`s`$ to $`s+1`$. Then $`Z_0`$ is the number of excursions on that side. After each outward step, the number of further outward departures from its new site before stepping back is geometric on $`\{0,1,\ldots\}`$ with parameter $`1/2`$. Each intervening excursion returns almost surely. Independent step choices at successive visits, equivalently independent stacks of signs at each site, give independent offspring. The contribution of this forest to the count at distance $`s\ge1`$ is $`Z_{s-1}+Z_s`$. Its time cost is $`2\sum_{s\ge0} Z_s`$ by counting each crossing in both directions.

Put $`\lambda=1/B`$, $`\theta=\log\cosh\lambda`$. Tilt the path through $`T=T_{x,K}`$ by $`e^{-\theta T}/Z`$ with

```math
Z=E e^{-\theta T}=e^{-\theta K-\lambda(|x|+K)}.
```

Indeed, changing the probability of a positive step to $`p=e^\lambda/(2\cosh\lambda)`$ multiplies the probability of any first passage to $`a`$ at time $`v`$ by $`e^{\lambda a-\theta v}`$. This biased walk hits $`a`$ almost surely. Under the tilt the initial passage is independent of the excursions, the signs are still independent and fair, and each return after the first step has bias toward $`x`$. The offspring parameter becomes $`p`$ and its mean $`\rho=(1-p)/p=e^{-2\lambda}`$. Write $`P_\theta`$ for this law.

Suppose $`K=R+O(B)`$. Let $`A`$ depend only on the initial approach, signs and the forest on **one specified side**. Uniformly in $`x`$ and $`u\le N`$, with $`p_0=h^{-1/2}e^{-h/2}`$, we have

```math
\begin{aligned}
P(T\le N,A)&\le C p_0 e^{-|x|/B}\big(P_\theta(A)+e^{-cR}\big),
\\ P(T=u,A)&\le C(p_0/W)e^{-|x|/B}\big(P_\theta(A)+e^{-cR}\big).
\end{aligned}
\tag{20}
```

Condition on the data allowed in $`A`$. Except on a sign event of probability $`O(e^{-cR})`$, there are $`a\asymp R`$ roots on the unobserved side. Its time has law $`a`$ plus a passage to $`a`$ with drift $`\mu=\tanh\lambda`$. By the strict ballot identity the mass at $`a+v`$ is

```math
\frac{a}{v}P_\mu(S_v=a)
\le C a v^{-3/2}\exp\!\left(-\frac{(a-\mu v)^2}{4v}\right),\qquad v\ge a.
```

For $`v\ge2a`$ this follows from Stirling and the quadratic lower bound on binary relative entropy, even with denominator $`2v`$. For $`v\lt 2a`$ the exponential Chernoff bound absorbs $`\sqrt v`$ on weakening that exponent. The mass is $`O(RN^{-3/2})`$ uniformly. For $`v\ge c_1N`$ use the prefactor, and below that take $`c_1`$ small so the exponential is at most $`e^{-cR^2/v}`$.

Returning to the original law costs $`Ze^{\theta N}\le C e^{-h/2-|x|/B}`$ times the weight $`e^{-\theta(N-T)}`$ on $`T\le N`$, since $`\theta\le\lambda^2/2`$. The sum of the weights is $`O(W)`$ and $`RN^{-3/2}=h^{-1/2}/W`$. For a single time use just one atom. Reducing $`c`$ absorbs polynomial losses for atypical signs. This proves (20).

## II. A uniform bound for the maximum

We claim

```math
P(M_N\ge R)\le C\sqrt h\, e^{-h/2}. \tag{21}
```

Here $`C`$ is absolute for each fixed upper multiple $`C_0`$ of $`\log\log N`$ once $`N`$ is sufficiently large depending on $`C_0`$. The same estimate with a changed constant holds at $`R+O(B)`$ by applying (21) at the actual squared height divided by $`N`$.

For offspring mean $`\rho\le1`$ the generating function is $`F(z)=1/(1+\rho(1-z))`$. Iteration gives

```math
1-F^{\circ s}(z)=
\frac{\rho^s(1-z)}{1+(\rho+\cdots+\rho^s)(1-z)}.
```

For $`s=0`$ the sum is empty. At $`z=e^{-u}`$ with $`0\le u\le1`$ this is at least $`\rho^s u-C(s+1)u^2`$. Averaging over the binomial allocation of $`K`$ roots gives

```math
E_\theta e^{-uZ_s}\le \exp(-uK\rho^s/2+CK(s+1)u^2).
```

Optimizing bounds a downward deviation $`0\le v\le K`$ from $`K\rho^s/2`$ by $`\exp(-cv^2/(K(s+1)))`$.

Take $`2^J\le D\lt 2^{J+1}`$ and nested grids $`d_j\mathbb Z`$ with $`d_j=2^{J-j}`$ for $`0\le j\le J`$. Use thresholds

```math
k_j=\left\lceil R-A B\sum_{i=j+1}^\infty 2^{-i/4}\right\rceil
```

for a large absolute $`A`$. They are $`R+O(B)`$ and $`k_J\le\lceil R\rceil`$. If $`M_N\ge R`$, consider the first grid on which any site reaches its threshold. For $`j>0`$ there is a new point $`x`$ reaching $`k_j`$ whose left neighbor $`x-d_j`$ on the previous grid stayed below $`k_{j-1}`$. Use $`K=k_j-1`$. Just the completed left excursions give the neighbor $`Z_{d_j-1}+Z_{d_j}`$ visits. Under the tilt their mean is at least

```math
K\rho^{d_j}\ge K-2K d_j/B\ge K-C B2^{-j}.
```

The gap above $`k_{j-1}`$ is at least $`cB2^{-j/4}`$ for large $`A`$ since even $`B2^{-J/4}\to\infty`$. Applying the two deviation bounds and $`RD=B^2`$ gives tilted probability at most $`2e^{-c2^{j/2}}`$ of so few visits. Extra visits from the approach or continuation can only help the neighbor.

Apply the first bound of (20), using the sure event for $`j=0`$. On grid $`j`$, $`\sum_x e^{-|x|/B}\le CB/d_j\le Ch2^j`$. Now $`\sum_{j\ge1}2^j e^{-c2^{j/2}}\lt\infty`$ and $`2^J e^{-cR}=o(1)`$. This proves (21). Only absolute constants were needed once $`h`$ exceeded a fixed cutoff and $`N`$ was sufficiently large. In the two-sided band of the integral test, (21) bounds the probability of a nonzero count by $`O(\sqrt{g(n)}e^{-g(n)/2})=o(1)`$. Choose a deterministic subsequence with summable probabilities to obtain the zero liminf.

## III. Many possible levels in one forest

Work under the original law. Write $`Q`$ for the transition of the critical population chain. For $`a\ge1`$ and $`b\ge0`$,

```math
Q(a,b)=\binom{a+b-1}{a-1}2^{-a-b},\qquad Q(0,0)=1.
```

At generation $`s\ge1`$ the iterate in §II with $`\rho=1`$ shows that each initial family survives with probability $`p_s=1/(s+1)`$ and then has positive geometric size with that parameter. For $`a\ge1`$ this gives the overlap formula

```math
Q^s(b,a)=p_s\sum_{v\ge1}
 P(\mathrm{Bin}(b,p_s)=v)\,
 P(\mathrm{Bin}(a-1,p_s)=v-1).
```

Let $`\mathcal K`$ contain at least $`h^m`$ distinct integers $`k`$ with $`|k-R|\le C_1B`$. Fix an integer $`K\in[R,R+B]`$ and a right allocation $`i`$ with $`|i-K/2|\le\sqrt K`$. Put $`t=\lfloor D\rfloor`$. With probability at least $`c_m>0`$ some $`k\in\mathcal K`$ occurs as the sum of adjacent populations at least $`m`$ times among the first $`mt`$ transitions, with

```math
\max_{0\le j\le mt}|Z_j-i|\le C_m B. \tag{22}
```

To prove this, count a transition for $`k`$ only if it goes from $`a\in J_k=\{a\in\mathbb Z:|a-k/2|\le\sqrt k\}`$ to $`k-a`$. From any $`b`$ with $`|b-R/2|\le C_2B`$, for $`t/2\le s\lt t`$ and $`a\in J_k`$ we have $`Q^s(b,a)\gg1/(th)`$. Indeed both binomial means have order $`h^2`$ and differ by $`O(B/t)=O(h)`$. At least three quarters of the first mass lies within two standard deviations of its mean. At every such $`v`$ the second mass at $`v-1`$ is $`\gg1/h`$ by Stirling. For a binomial with mean $`\mu=dp`$ and $`p\le1/2`$, the entropy exponent there is bounded by $`(v-1-\mu)^2/(\mu(1-p))=O(1)`$ using $`\log x\le x-1`$. Also

```math
\sum_{a\in J_k} Q(a,k-a)
=\tfrac12 P(1+\mathrm{Bin}(k-1,1/2)\in J_k)\gg1.
```

Thus the expected number in $`t`$ transitions is $`\gg1/h`$. From **any** starting population the expectation in $`mt`$ transitions is $`O_m(1/h)`$. Indeed the first transition costs at most $`C/\sqrt R`$ by the binomial maximum. For $`s\ge1`$ the same maximum applied to the second law in the overlap formula gives $`\sup_b Q^s(b,a)\le C/\sqrt{sR}`$ on $`J_k`$. The transition sum is at most $`1/2`$ and $`\sqrt{t/R}\asymp1/h`$.

Stopping at the first occurrence and bounding the expected remainder proves a hitting probability $`\gg1/h`$ from the stated band. Take $`C_2`$ large enough to cover $`i`$ and all $`J_k`$. Since $`k-J_k=J_k`$, restarting up to $`m`$ times gives probability $`\gg_m h^{-m}`$ for the event $`E_k`$ of at least $`m`$ occurrences in $`mt`$ transitions. The uniform upper bound per hit also gives $`P(E_k)\ll_m h^{-m}`$. For two different levels, their counts use different transitions. For each of the at most $`\binom{2m}{m}`$ possible chronological orders, search greedily for its successive letters. Any occurrence of the order guarantees success of this search. Strong Markov and the same uniform upper bound give $`P(E_k\cap E_l)\ll_m h^{-2m}`$.

For $`Y=\sum_{k\in\mathcal K}\mathbf1_{E_k}`$ we obtain

```math
EY\gg_m |\mathcal K|h^{-m},\qquad
EY^2\ll_m |\mathcal K|h^{-m}+|\mathcal K|^2h^{-2m}.
```

Cauchy–Schwarz gives $`P(Y>0)\gg_m1`$. The failure probability in (22) is at most $`2imt/(C_mB)^2=O_m(C_m^{-2})`$ by the squared martingale inequality, since each parent has offspring variance 2. Take $`C_m`$ large and subtract.

## IV. A window with many possible targets

Suppose the targets at a prescribed subset of times in $`[N-W,N]`$ include $`\mathcal K`$ as in §III. We prove the existence of an event measurable by $`N`$ of probability at least $`c_m\sqrt h\,e^{-h/2}`$ on which

```math
R\le M_N\le R+C_*B,\qquad
\#\{y>B:L_n(y)=r(n)\}\ge m
\quad\text{at some prescribed time }n. \tag{23}
```

For each integer $`x\in[B,2B]`$ require a hit by $`W`$. This has probability bounded below by the central limit theorem, and the approach visits no higher site. Complete $`K`$ excursions for an integer $`K\in[R,R+B]`$, with the balanced allocation and right prefix in §III. Require the last return at $`T_{x,K}\in[N-3W,N-2W]`$ and then stay strictly below $`x`$ through $`N`$.

The initial hit, balanced signs and prefix together have probability bounded below. Conditional on these data, including the hit time, the prefix costs $`2\sum_{j\lt mt}Z_j=O_m(W)`$ steps. The remaining duration has law $`a+\tau_a`$ with $`a=K-i+Z_{mt}=R+O_m(B)`$. Indeed the known population at the last index has yet to be charged. Each of those roots and each unexamined left root costs $`1+\tau_1`$ independently, by the forest construction. In the required interval for $`\tau_a`$ every admissible $`v`$ is $`N-O_m(W)`$. Strict ballot and Stirling give

```math
P(\tau_a=v)=\frac a v P(S_v=a)\gg_m RN^{-3/2}e^{-h/2},
```

since $`a^2/(2v)=h/2+O_m(1)`$ and $`a^4/v^3=o(1)`$. There are $`\gg W`$ integers of the required parity. Thus the cost in probability of the return window is at least $`c_m p_0`$. Staying strictly below $`x`$ after the return has probability comparable to $`1/B`$ by reflection. At fixed $`x`$ the choices of $`K`$ are disjoint because $`L_N(x)=K+1`$. Summing gives at least $`c_m p_0`$ per site. Throughout the target window all counts at the marked sites to the right remain unchanged. One of the prescribed times therefore works.

We record an exclusion estimate also needed in §X. For $`K=R+O(B)`$ and any fixed $`C'`$ the tilted probability that a specified population reaches $`(R-C'B)/2`$ at any generation $`s\ge s_0=\lceil HD\rceil-1`$ is $`O(1/H)+O(e^{-cH})`$ for sufficiently large fixed $`H`$ and then large $`h`$. In fact

```math
E_\theta Z_{s_0}=K\rho^{s_0}/2\le (R-C'B)/2-cHB,\qquad
\mathrm{Var}_\theta Z_{s_0}\le CK(s_0+1)\le CHB^2.
```

The first bound follows from $`\lambda s_0\sim H/h`$, the second by iterating conditional variance with offspring variance $`\rho(1+\rho)\le2`$ and initial variance $`K/4`$. Chebyshev preserves half the gap except with probability $`O(1/H)`$. From there the nonnegative martingale $`\rho^{-Z_s}`$ gives the exponential bound, since $`F(1/\rho)=1/\rho`$.

Exclude any site at or above $`x+\lceil HD\rceil`$ with at least $`R`$ visits by $`N`$. Its visits could only come from the right excursions, forcing a population of at least $`R/2`$ from $`s_0`$ onward. Use (20) on this one-forest event, multiply by the conditional upper bound $`C/B`$ for the final meander on the return window, and sum over $`K`$. This discards at most $`Cp_0(H^{-1}+e^{-cH}+e^{-cR})`$ per site. Choose $`H`$ to retain at least half the lower bound. On a grid of spacing $`\lceil HD\rceil`$ in $`[B,2B]`$ these events are mutually exclusive. The smaller site forbids the larger one's $`K+1`$ visits. The grid has $`\gg_H h`$ points. Finally (21) at $`R+C_*B`$ discards at most $`C(1+C_*/h)e^{-C_*}\sqrt h\,e^{-h/2}`$ for fixed $`C_*`$. Taking it large proves (23). We may use the observable conditions in (23) themselves as the event.

## V. A short argument for smooth reference curves

Suppose for this section that $`g`$ is eventually differentiable, $`0\le tg'(t)\le Cg(t)`$ and $`r(n)=\sqrt{ng(n)}+O(1)`$. Start at a large integer $`N_1`$ and set $`N_{j+1}=N_j+\lceil N_j/g(N_j)\rceil`$. At $`N=N_j`$ use $`h=g(N)`$ and $`p_j=\sqrt h e^{-h/2}`$. The mean value theorem for $`\log g(e^u)`$ bounds the change of $`g`$ by $`O(1)`$ on either adjacent window $`[N-W,N]`$ or $`[N,N_{j+1}]`$. The integral over this forward interval is comparable to $`p_j`$. On the backward window the derivative of $`\sqrt{tg(t)}`$ lies between two positive constant multiples of $`1/B`$. The target therefore has net increase $`\gg B`$ with bounded jumps, so its successive record values alone supply $`\gg B\ge h^m`$ distinct integers within $`O(B)`$ of $`R`$ for large $`N`$.

In convergence any success on the forward interval forces $`M_{N_{j+1}}\ge R-O(1)`$, at squared height ratio $`h+O(1)`$. Apply (21) and Borel–Cantelli. In divergence let $`A_j`$ be (23) at $`N_j`$, with $`P(A_j)\asymp_m p_j`$. For $`i\lt j`$ write $`N=N_i`$, $`N'=N_j`$ and prime the scales at $`j`$. On $`A_i`$,

```math
P(A_j\mid\mathcal F_N)\le P(M_{N'-N}\ge R'-R-C_*B). \tag{24}
```

Indeed the full maximum is at most the sum of the old and fresh maxima, counting the junction twice. The translated future increments are independent of the history $`\mathcal F_N`$.

* For $`N'\le2N`$ put $`\Delta=(N'-N)/N`$. Monotonicity gives $`R'-R\ge\Delta R/3`$. Except for bounded $`\Delta h`$, use threshold $`\Delta R/6`$ in (21) at the fresh horizon, with squared ratio $`\Delta h/36`$. This costs $`Ce^{-c\Delta h}`$, valid also for bounded $`\Delta h`$ on enlarging $`C`$. Grid gaps are $`\gg N/h`$, so $`\Delta h\gg j-i`$ and the sum is bounded.
* For $`2N\lt N'\le Nh^3`$ the threshold is $`\gg R'`$ and the probability $`O(e^{-ch})`$. There are $`O(h\log h)`$ points by logarithmic spacing $`\gg1/h`$.
* For $`N'>Nh^3`$ we have $`(B')^2\gg Nh^2`$ by eventual increase of $`t/\log\log t`$. Thus $`R+C_*B=O(B')`$ and the squared ratio in (24) is between $`h'-O(1)`$ and $`2h'`$. This costs $`O(p_j)`$.

In each use of (21) the fresh horizon is at least $`N/h`$ and the squared ratios are at most a fixed multiple of its iterated logarithm. For the count $`U`$ of events on any finite tail interval the resulting bound is $`EU^2\le C_m(EU+(EU)^2)`$. The first moment diverges as the upper endpoint increases. Cauchy–Schwarz and decreasing tail unions give positive probability of infinitely many successes.

The event that infinitely many prescribed times have $`m`$ witnesses beyond $`n^{1/3}`$ is invariant under finite permutations of the increments. A permutation supported within the first $`b`$ steps preserves the path from time $`b`$ onward and cannot affect visits beyond $`b`$. Since $`B>N^{1/3}`$ eventually, infinitely many occurrences of (23) imply this event, giving it positive probability. Hewitt–Savage gives probability one. Intersect over $`m`$.

The same divergence argument works if, for each $`m`$, some deterministic subset of grid indices with divergent sum of $`p_j`$ supplies at least $`h^m`$ distinct targets within $`C_m B`$ of $`R`$ in the backward windows. No target restrictions at the other times enter that lower bound. A constant target over a window can defeat this count of distinct levels. The next sections handle this case.

## VI. The window lemma for repeated targets

Our first application will be the endpoint

```math
r(n)\le\sqrt{n(2\log\log n+5\log\log\log n)}+O(\sqrt{n/\log\log n})
\quad\Longrightarrow\quad
\limsup_n f_{r(n)}(n)=\infty\quad\text{a.s.} \tag{25}
```

Here and below the envelope is eventual. Fix a deterministic subset $`A`$ of at least $`\eta W`$ integer times in $`[N-W,N]`$ such that $`|r(u)-R|\le C_1B`$ for $`u\in A`$, where $`(\log\log N)^{-C_2}\le\eta\le1`$ with fixed $`C_1,C_2`$. For fixed $`m`$ and $`C_3>C_1+1`$ we will prove

```math
P\!\left(
 M_N\ge R-C_3B,\quad
 \exists u\in A:\ \#\{y>B/2:L_u(y)=r(u)\}\ge m
\right)\ge c_m\eta^2 h p_0. \tag{26}
```

If at least $`h^m`$ different targets occur on $`A`$, §IV suffices. Otherwise put $`A_k=\{u\in A:r(u)=k\}`$ and use only the fewer than $`h^m`$ values with nonempty $`A_k`$. Denote the time of the $`k`$-th visit to $`y`$ by $`T_y(k)=T_{y,k-1}`$. Call $`u=T_y(k)\in A_k`$ an **anchor** at $`y`$ for $`k`$. There is at most one per site and target. In particular $`S_u=y`$ is required.

We will find many anchors in a short spatial interval. After an anchor, the goal is to avoid returning to its site long enough for many more anchors of the same target to occur to its right. Nesting these intervals keeps all the earlier counts unchanged at the last anchor. The argument must allow the choice of a successful interval after seeing its end.

## VII. Eligible times

For $`m=1`$ go directly to §X using all of $`A`$. For $`m\ge2`$ put $`\epsilon_{m-1}=1/20`$ and $`\epsilon_{i-1}=\epsilon_i/1000`$ down to $`i=1`$. Set $`q=\lceil(\log N)^2\rceil`$ and

```math
\begin{aligned}
d_i&=\lfloor R^{1-\epsilon_i}\rfloor,\quad
a_i=\lfloor d_iR^{-\epsilon_i/10}\rfloor \qquad (1\le i\le m-1),
\\ l_i&=\lfloor R^{1-3\epsilon_i}\rfloor,\quad
U_i=q^2 d_i^2 \qquad (1\le i\le m-1),
\\ b_i&=\lceil R^{1-4\epsilon_{i-1}}\rceil \qquad(1\le i\le m).
\end{aligned}
```

Every exponent is fixed before $`N`$ tends to infinity. We have $`U_1=o(W/(\log N)^C)`$ for every fixed $`C`$, $`U_{i+1}=o(U_i)`$ and $`\sum_i d_i=o(D)`$.

Start with $`G_m(k)=A_k`$. Going backwards, let $`G_i(k)`$ consist of times $`u\in G_{i+1}(k)`$ with at least $`U_i/q`$ members of $`G_{i+1}(k)`$ in $`(u,u+U_i/2]`$. These sets depend only on the prescribed sequence. Partition the window into pieces of length $`\lfloor U_i/2\rfloor`$, with a possible final shorter piece. For each $`k`$ at most $`\lceil U_i/q\rceil+1`$ members per piece can be lost at this stage, since all later members in the piece are available. Summing over levels and targets loses $`O_m(h^m(W/q+U_1))=o(\eta W)`$ times. For the initial search alone also discard times after $`N-U_1`$. At least $`\eta W/2`$ times remain. At a level-$`i`$ time $`u\in G_i(k)`$, at least $`U_i/(2q)`$ next times are at lags in $`[100d_i^2,U_i/2]`$ since $`q\to\infty`$.

## VIII. The counts to the right of a visit

At level $`i\lt m`$ abbreviate $`(d_i,a_i,l_i,\epsilon_i)`$ to $`(d,a,l,\epsilon)`$. At the $`k`$-th visit to a positive $`y`$ call the profile good if a string of $`l`$ consecutive integer offsets $`z\in[4a,d]`$ satisfies

```math
a\le k-L_{T_y(k)}(y+z)\le3a. \tag{27}
```

For each fixed pair $`(y,k)`$ with $`k`$ in the band, the probability of failure is $`O(R^{-\epsilon/40})`$ under the original law, **without conditioning on the visit time**. The approach to $`y`$ from below adds nothing on its right. At the visit the right chain starts with $`\mathrm{Bin}(k-1,1/2)`$ and the relevant local times are sums of adjacent populations.

First we need an atom bound for this chain and for the tilted version. For $`0\le s\le d`$ under the original law, or $`0\le s\le D`$ under the tilt,

```math
P(Z_s=0)\le e^{-cR/(s+1)},\qquad
\sup_{j\ge1}P(Z_s=j)\le C/\sqrt{R(s+1)}. \tag{28}
```

At $`s=0`$ this is binomial. At $`s\ge1`$ put $`p_s=(1+\rho+\cdots+\rho^s)^{-1}`$ with $`\rho=1`$ in the original law. By §II a family survives with probability $`\rho^s p_s`$, then has positive geometric size with parameter $`p_s`$. Including allocation, the number surviving is binomial of mean $`\mu=(k-1)\rho^s p_s/2\asymp R/(s+1)`$. Indeed $`\lambda s\le1/h`$ under the tilt. We have $`p_s\asymp1/(s+1)`$ and $`1-p_s\gg1`$.

A sum of $`v\ge1`$ positive geometric sizes has maximum mass at most $`C p_s/\sqrt v`$. For $`v=1`$ this is immediate. For $`v\ge2`$ Fourier inversion bounds the mass by the integral over $`[-\pi,\pi]`$ of

```math
\left(1+2(1-p_s)(1-\cos u)/p_s^2\right)^{-v/2}.
```

Use $`1-\cos u\gg u^2`$ there and substitute $`w=u/p_s`$. The integral of $`(1+cw^2)^{-v/2}`$ on the line is $`O(v^{-1/2})`$ by the beta integral. Average over survivors, retaining the factor $`p_s`$ even on $`1\le v\lt\mu/2`$ where the binomial lower tail is exponentially small in $`\mu`$. This proves (28), keeping the zero atom separate.

Return to the original law. From $`s_0=\lceil5a\rceil`$ seek the first crossing of $`z_*=k/2-a`$ by the population from whichever side it starts, up to $`s_1=\lfloor d/2\rfloor`$. Equality counts. The initial expected distance is $`O(a+\sqrt{Ra})=O(\sqrt{Ra})`$ by the variance recursion. The expected largest absolute jump through $`d`$ is $`O(\sqrt R\log R)`$. Indeed Doob's inequality applied to $`(1+1/(2d))^{Z_s}`$ bounds the probability of exceeding $`60\lceil2R\rceil`$ in population by $`e^{-cR/d}`$, using $`E_j(1+1/(2d))^{Z_d}=(1+1/d)^j`$ from §II. From a population of order at most $`R`$, the centered geometric sum has tail $`\le2e^{-c\log^2 R}`$ beyond $`\sqrt R\log R`$ by Chernoff, since the centered log moment generating function per parent is $`O(u^2)`$ near zero. Use a union bound over the steps and Cauchy–Schwarz with $`E\sum_{s\lt d}(Z_{s+1}-Z_s)^2=O(Rd)`$ on the exception. These bounds also make a jump exceeding $`a/8`$ negligible to every polynomial order.

Stop at the crossing or $`s_1`$. Multiply $`Z_s-z_*`$ by the initial sign at $`s_0`$. On failure the stopped value is the positive distance, and on crossing it is at worst minus the largest jump. Optional stopping gives

```math
E\big[|Z_{s_1}-z_*|\mathbf1_{\{\text{no crossing}\}}\big]\le C\sqrt{Ra}.
```

For $`X=\sqrt{Rd}(a/d)^{1/4}`$ the interval within $`X`$ of $`z_*`$ excludes zero. By (28) its probability at $`s_1`$ is $`O(X/\sqrt{Rd})`$. Outside it the probability of failure is at most $`C\sqrt{Ra}/X`$. Together these are $`O((a/d)^{1/4})=O(R^{-\epsilon/40})`$. From a crossing within $`a/8`$, the squared martingale inequality bounds the chance of another displacement of $`a/8`$ within $`l`$ generations by $`CRl/a^2=O(R^{-4\epsilon/5})`$. Otherwise the next $`l`$ adjacent sums have deficits between $`3a/2`$ and $`5a/2`$, at offsets between $`4a`$ and $`d`$. This proves the profile claim.

Count bad pairs over all positive integers $`y\le4B`$ and all the specified targets. At level $`i`$ their expected number is $`O(Bh^mR^{-\epsilon_i/40})`$. Since $`4\epsilon_{i-1}\lt\epsilon_i/40`$, Markov's inequality shows that except with probability $`O_m(R^{-c_m})`$ there are fewer than $`b_i/2`$ bad pairs at every level. We will subtract this one global exception once. It can involve visits after $`N`$.

## IX. Nested intervals without returns

At a good anchor $`u=T_y(k)\in G_i(k)`$ choose the leftmost string in (27) from the observed path. Stop an attempt at the first return to $`y`$ or lag $`U=U_i`$, whichever comes first. Success requires staying strictly above $`y`$ through $`U`$ and seeing at least $`b_{i+1}`$ anchors for the same $`k`$ at sites of the string, at times in $`G_{i+1}(k)`$ in the first half. Conditional on the history at the start, the probability is at least

```math
R^{-\epsilon_i/3}/d_i. \tag{29}
```

Translate $`y`$ to 0. For a string offset $`z`$ put $`b=k-L_u(y+z)\in[a,3a]`$. At any eligible lag $`v\in[100d^2,U/2]`$ of parity $`z`$, the probability of the $`b`$-th fresh visit to $`z`$ at $`v`$ together with strict positivity through $`U`$ is at least

```math
c\,\frac1d\,\frac{a}{q^3d^3}\,\frac{a}{qd}.
```

Here are the three factors.

1. Hit $`z`$ before returning to 0 by time $`8d^2`$. Ruin and the mean exit time from $`[0,z]`$ after the first positive step give at least $`1/(2z)-z/(16d^2)\gg1/d`$.
2. Designate one of the $`b-1`$ excursions from $`z`$ before the required visit as a long positive excursion. The others together avoid 0 and have total duration at most $`8d^2`$ with probability bounded below. Their chance of reaching 0 is at most $`(b-2)/(2z)\le3/8`$. Their total time has law $`b-2+\tau_{b-2}`$ and the upper tail here is $`O(a/d)=o(1)`$ by reflection. Given the first hit and these other excursions, the required remaining duration is even and lies in $`[84d^2,U]`$. A positive excursion of that exact duration has probability $`\gg U^{-3/2}`$ by strict ballot for the return after its first step. The designations are disjoint because all other excursions together last at most $`8d^2`$. Summing gives the middle factor.
3. From $`z`$ survive above 0 for the remaining time, with probability $`\gg z/\sqrt U\gg a/(qd)`$ by reflection.

Let $`X`$ count child anchors on that string in the first half, setting it to zero unless the walk stays strictly positive through $`U`$. Each of at least $`U/(2q)`$ eligible lags admits at least $`l/3`$ offsets of its parity. Hence

```math
EX\ge c(l/d)(a/d)^2q^{-3},\qquad
E[X\mathbf1_{\{X\lt b_{i+1}\}}]\le C b_{i+1}/(qd)=o(EX).
```

The second bound uses the strict survival probability $`O(1/(qd))`$ and $`b_{i+1}/l=O(R^{-\epsilon_i})`$. Since $`X\le l`$ by uniqueness of a site's $`k`$-th visit, the conditional probability is at least $`cR^{-\epsilon_i/5}/(dq^3)`$, which gives (29).

**A simultaneous search property.** Except with probability $`O_m(R^{-c_m})`$, the following holds in every integer time interval in $`[0,N]`$ and every integer site interval in $`[1,4B]`$. Allow all specified targets or just one of them. Whenever there are at least $`b_i`$ anchors in those intervals with $`u\in G_i(k)`$ and $`u+U_i`$ still in the time interval, some such anchor gives a successful attempt.

Fix the intervals, level and target restriction first. Search greedily for the next eligible good anchor, attempt there, skip through its stopping time and resume immediately afterwards. All starts are stopping times, since only the prescribed schedule looks ahead. By (29) the probability of completing $`J=\lceil d_i R^{\epsilon_i/2}\rceil`$ unsuccessful attempts before any success is at most $`\exp(-R^{\epsilon_i/6})`$, by induction even if the search can end early.

In one attempted segment the number of skipped anchors, including its start, is at most $`h^m(1+V)`$, where $`V`$ is the largest absolute displacement from the starting site up to first return or the cap. Indeed the walk is on one side until return and each site supplies fewer than $`h^m`$ anchors. Given the past at the start, $`P(V\ge v)\le1/v`$ by ruin for integer $`v\ge1`$. For $`A_*=d_i R^{\epsilon_i/8}`$ the maximal exponential inequality for the walk also gives $`P(V>A_*)\le2\exp(-A_*^2/(2U_i))`$.

Pad missing attempts by zeros and truncate each $`1+V`$ at $`2A_*`$. Its conditional mean is $`O(\log R)`$ by the tail sum. Convexity on this interval bounds its conditional exponential moment at $`1/(2A_*)`$ by $`1+C\log R/A_*`$. Iterating at the successive starts bounds the chance of skipping at least $`b_i/2`$ anchors in the first at most $`J`$ attempts by

```math
2J e^{-A_*^2/(2U_i)}
+\exp\!\left(CJ\log R/A_*-b_i/(4A_*h^m)\right).
```

These are unconditional range bounds at each start, with no conditioning on the attempt failing. Here $`A_*^2/U_i=R^{\epsilon_i/4}/q^2`$, $`b_i/J\asymp R^{0.496\epsilon_i}`$ and $`b_i/A_*\asymp R^{0.871\epsilon_i}`$. Thus even after a union over $`O_m(N^2B^2(1+h^m))`$ deterministic searches these errors decay faster than any fixed inverse power. Subtract the global exception in §VIII separately. Fewer than $`b_i/2`$ anchors can be bad. Without success either $`J`$ attempts failed or all remaining good anchors were covered by the skipped segments. This proves the simultaneous property.

Starting with $`b_1`$ eligible initial anchors at sites in $`[B,2B+D]`$, take a successful first attempt. Apply the simultaneous property to its realized time interval and child string with its one target $`k`$. Every child has room for the next attempt since it lies in the first half and $`U_{i+1}\lt U_i/2`$. Continue until a level-$`m`$ anchor. Each new site is strictly to the right and the total increase is at most $`\sum_i d_i=o(D)`$, keeping all sites in $`[1,4B]`$. All earlier sites still have exactly $`k`$ visits at the last anchor, whose time belongs to $`A_k`$. This is a pathwise use of the simultaneous property. No Markov argument is made at a retrospectively chosen child.

## X. Finding enough initial anchors

Fix an integer $`x\in[B,2B]`$. Count anchors at sites $`y\in[x,x+\lfloor D\rfloor]`$ and the eligible initial times of §VII. For $`m=1`$ use all specified times without any margin. At such a time $`u`$ with target $`k`$, if $`u\equiv y\pmod 2`$ then

```math
P(T_y(k)=u)=\frac{y+k-1}{u-k+1}P(S_{u-k+1}=y+k-1)
\asymp RN^{-3/2}e^{-h/2}=p_0/W. \tag{30}
```

The other parity gives probability zero. This follows from §I and strict ballot, with $`y+k-1=R+O(B)`$, $`u-k+1=N-O(W)`$ and Stirling error in the exponent $`O(h^2/N)`$ beyond the quadratic term. Each parity has order $`D`$ sites. The mean count lies between $`c\eta Dp_0`$ and $`CDp_0`$.

**Excluding a second high site far to the right.** Retain anchors only if no site at or above $`x+\lceil(H+2)D\rceil`$ has at least $`R-C_3B`$ visits by $`N`$. The retained mean is still $`\gg\eta Dp_0`$ for sufficiently large fixed $`H`$. To see this at an individual anchor, discard any continuation whose fresh maximum exceeds $`C_4B`$. There are at most $`W`$ fresh steps, so (21) at horizon $`\lceil W\rceil`$ makes the conditional loss arbitrarily small for large fixed $`C_4`$. The approach to $`y`$ visits no higher site. For a violation after the first discard, some right population of the completed excursions must reach $`(R-(C_3+C_4)B)/2`$ from generation $`\lceil HD\rceil-1`$ onward. By the exclusion estimate of §IV its tilted probability is $`O(1/H)+O(e^{-cH})`$. Apply the single-time estimate of (20) and divide by (30). The conditional loss can be made arbitrarily small by increasing $`H`$ after fixing $`C_4`$.

**Pairs of anchors.** For the second moment drop the exclusion. Given $`T_y(k)=u`$ and a different site $`y'`$ in the interval, put $`s=|y'-y|\le D`$. The conditional law of $`L_u(y')`$ splits into a submeasure of maximum mass $`C/\sqrt{Rs}`$ per integer and a remainder of total mass at most $`Ce^{-cR/s}`$.

Indeed use typical signs in the single-time proof of (20) and require $`Z_{s-1}>0`$ on the side pointing toward $`y'`$. The approach can contribute to the left, so condition also on the entire initial approach. Under the tilt this gives an independent shift of $`Z_{s-1}+Z_s`$. After bounding the unobserved side's time atom, drop the typical-sign restriction. For an unshifted sum $`v\ge1`$ the tilted mass from positive $`Z_{s-1}`$ is at most

```math
\sup_{a\ge1}P_\theta(Z_{s-1}=a)
 \sum_{a=1}^v\binom{v-1}{a-1}p^a(1-p)^{v-a}
\le C/\sqrt{Rs},
```

by (28), since the sum equals $`p`$. The complement uses the zero atom in (28) and the atypical sign bound of §I. Division by (30) cancels the time-atom factor. This defines the two submeasures for the given $`y'`$ before considering any later times.

For an anchor at $`y'`$ at lag $`v\ge1`$ the new visit index must be positive. At that lag the prescribed target is fixed, so each possible new index corresponds to just one earlier count. Summing the fresh exact-visit probabilities at that time over all positive indices gives $`P(S_v=y'-y)\le C/\sqrt v`$. The first submeasure therefore contributes at most

```math
C\sum_{1\le v\le W}\frac1{\sqrt{Rsv}}\le C\sqrt{D/s}
```

expected later anchors there. Charge the remainder only once, using the deterministic bound $`h^m`$ per site. Its contribution is $`O(h^m e^{-cR/s})=O_m(1)`$ since $`R/s\ge h^2`$. At the original site the total is at most $`h^m=o(D)`$. Summing both directions and $`\sum_{s\le D}\sqrt{D/s}=O(D)`$ gives $`O_m(D)`$ later anchors per first anchor in conditional expectation.

For the retained count $`Z`$ this proves $`EZ^2\le C_mD^2p_0`$ including the diagonal. Thus

```math
P(Z\ge EZ/2)\ge (EZ)^2/(4EZ^2)\gg_m\eta^2p_0.
```

Here $`EZ/2\gg\eta Dp_0`$ tends to infinity and for $`m\ge2`$ eventually exceeds $`b_1`$, since $`D=R/h^2`$, $`p_0\ge(\log N)^{-C}`$ and $`b_1/R`$ saves a fixed power of $`R`$. On a grid of spacing $`\lceil(H+3)D\rceil`$ in $`[B,2B]`$ these events are disjoint. Each anchor has at least $`R-C_1B`$ visits by $`N`$ and the smaller grid point excludes such visits at the larger one. Sum over $`\gg_H h`$ points and, for $`m\ge2`$, subtract the single exceptional probability from §IX. It is negligible compared with $`\eta^2 h p_0`$. This proves (26). In later arguments we keep exactly the event displayed there, measurable by $`N`$ even though an auxiliary exception used a longer walk.

## XI. Different target heights in one block

We first give a bound for a fresh walk of length $`T`$. In an interval of length comparable to $`T`$ inside $`[T/3,T]`$ suppose a fixed positive fraction of times have prescribed targets $`r_t`$ with $`r_t^2/t\le H`$ and $`r_t/\sqrt t\to\infty`$ uniformly on those times. Here $`H`$ is an integer comparable to $`\log\log T`$. Call the times satisfying these requirements selected. A success means at least $`m`$ exact witnesses at one selected time, at displacement greater than $`c\sqrt{T/H}`$ to the right. We exhibit events determined by the fresh increments.

Group the selected times by $`h=\lceil r_t^2/t\rceil=H-b`$. For some $`b\ge0`$ its group occupies at least a fraction $`f=c_\delta/(1+b)^2`$ of the interval, by summability of $`(1+b)^{-2}`$ and the assumed density $`\delta`$. Fix such a group deterministically. Partition the interval into $`\lceil8H\rceil`$ pieces of nearly equal integer lengths. At least $`c fH`$ pieces, and at least one, have group density $`\ge f/2`$ by averaging. At the right endpoint $`N`$ of such a piece take the scales of §I with this $`h`$. Its times lie in $`[N-W,N]`$ and for the group

```math
0\le Nh-r_t^2\le h(N-t)+t=O(N),\qquad |r_t-R|\le CB.
```

Apply (26) at the actual group times, with $`\eta=c' f h/H\gg H^{-3}`$ since the piece length is comparable to $`T/H`$. The hypothesis holds with $`C_2=4`$ for large $`T`$. The displacement $`B/2`$ suffices. We distinguish two cases.

**Low group,** $`h\lt H/2`$. A single piece gives a probability at least $`c_m H^{-6}e^{-H/4}`$, which exceeds $`H^{3/2}e^{-H/2}`$ for large $`H`$.

**High group,** $`h\ge H/2`$. At each chosen endpoint the probability in (26) is $`\gg_m f^2\sqrt h\,e^{-h/2}`$. Add the cap $`M_N\le R+C_5(1+b)B`$. The new squared threshold divided by $`N`$ is $`h+2C_5(1+b)+C_5^2(1+b)^2/h`$, still $`O_{C_5}(\log\log N)`$. As $`1+b\le2h`$, (21) bounds the lost fraction by

```math
C_m(1+2C_5)(1+b)^4e^{-C_5(1+b)}.
```

Fix $`C_5`$ large so this is at most half uniformly in $`b`$, using the absolute constant in (21).

For two chosen endpoints $`N\lt N'`$ separated by $`s`$ original piece indices, $`N'-N\asymp sT/H`$ and $`R'-R=h(N'-N)/(R'+R)\gg sB`$. On the first event the second requires the fresh maximum after $`N`$ to reach at least $`R'-C_3B'-R-C_5(1+b)B`$ by the argument of (24). For $`s\ge C_6(1+b)`$ this is at least $`csB`$. Its smaller threshold $`csB`$ has squared ratio comparable to $`s`$ at horizon $`N'-N\gg T/H`$. Thus (21) bounds the conditional probability by $`Ce^{-c's}`$ with bounded gaps absorbed in the constant. For shorter gaps use one. The second moment of the number of endpoint successes is at most $`C_m(1+b)`$ times its mean. Cauchy–Schwarz gives union probability at least

```math
c_m\,\frac{Hf^3\sqrt h\,e^{-h/2}}{1+b}
\gg_m H^{3/2}e^{-H/2}\frac{e^{b/2}}{(1+b)^7}
\gg_m H^{3/2}e^{-H/2}.
```

The final factor has positive infimum. In this high case the event also requires a fresh maximum of at least $`c_0\sqrt{TH}`$ by the lower bound in (26).

**Direct proof at the endpoint.** For (25), if $`2\le r(n)\le D_*\sqrt n`$ infinitely often for some fixed $`D_*`$, Appendix A suffices. Otherwise all sufficiently late non-singleton ratios exceed any fixed bound. Starting from a large index choose successive endpoints $`n_j=\lceil n_{j-1}(\log j)^8\rceil`$. Then $`\log n_j\sim8j\log\log j`$ by summing logarithms and $`L=\log\log n_j\sim\log j`$. Use the fresh walk of length $`T=n_j-n_{j-1}`$ with $`r_t=r(n_{j-1}+t)`$ on its second half. For a large fixed $`C_0`$ take

```math
H=\lceil2L+5\log L+C_0\rceil.
```

The envelope gives $`r_t^2/t\le H`$, since its error changes the squared ratio by $`O(1)`$ and $`n_{j-1}/t=O((\log j)^{-8})`$. If there is a singleton time, choose one deterministically. Appendix B gives $`m`$ witnesses above $`\sqrt t`$ with probability $`\gg_m 1/\log n_j`$. Otherwise apply the block bound above. In either case we have an event on the fresh increments alone with probability at least a fixed multiple of

```math
H^{3/2} e^{-H/2}\asymp
\frac1{\log n_j\,\log\log n_j}\asymp
\frac1{j\log j\log\log j}.
```

The series diverges. The events are independent on disjoint increments. By reversing the old increments from the junction, the probability that the old path lies anywhere at distance at least $`c\sqrt{T/H}`$ from it is at most $`2\exp(-c'T/(Hn_{j-1}))`$. This is summable since the exponent in magnitude has order $`(\log j)^7`$. Take $`c`$ smaller than the displacement constant. Thus all sufficiently late successful blocks give genuine witnesses for the full walk. Apply both Borel–Cantelli lemmas and intersect over $`m`$ to obtain (25).

**A direct argument for the whole band.** Suppose now that $`g\asymp\log\log t`$ is eventually nondecreasing and $`r(n)=\sqrt{ng(n)}+O(\sqrt{n/g(n)})`$. Use the grid of §V. The integral on each forward interval is $`O(p_j)`$ by eventual decrease of $`v^{3/2}e^{-v/2}`$ and is comparable to $`p_j`$ when $`g`$ increases by at most 1 there. Intervals with increase greater than $`1/2`$ have summable $`p_j`$, since along those indices the starting heights increase by at least $`1/2`$. Thus the integral and the series still agree in convergence. On any forward interval the target is at least $`R-O(B)`$ by monotonicity, enough for the upper proof in §V.

In divergence keep only indices for which the total increase of $`g`$ over the preceding two intervals is at most 1. The discarded weights are summable, since at least one of those intervals has increase over $`1/2`$ and the weights eventually decrease. Each preceding interval has length at least $`(1-o(1))N_j/g(N_j)`$ by monotonicity and $`N_{j-2}/N_j\to1`$. Together they cover the backward window. Throughout that window $`|r(n)-R|=O(B)`$, so use (26) with full density and impose $`M_N\le R+C_*B`$ as in §IV. The threshold in (24) becomes $`R'-C_3B'-R-C_*B`$. Up to $`2N`$ we have $`B'=O(B)`$ and only a bounded number of additional gaps need the trivial bound. For $`2N\lt N'\le Nh^3`$ the threshold is still $`\gg R'`$. Beyond this range the squared ratio is still at least $`h'-O(1)`$. The second moment and permutation arguments of §V apply with $`B/2>N^{1/3}`$ eventually.

## XII. Selected intervals and the integral test

Use the notation $`I_j,F_j,H_j,w_j`$ from the statement. First suppose $`\sum_{j\in J}w_j\lt\infty`$. Divide each $`I_j`$ into $`\lceil H_j\rceil`$ nearly equal pieces. If a piece ending at $`N`$ contains an $`n`$ with both $`r(n)^2\ge nH_j`$ and $`f_{r(n)}(n)>0`$, monotonicity of the maximum implies $`M_N^2/N\ge H_j-O(1)`$. By (21) the union over pieces costs $`O(w_j)`$. Borel–Cantelli proves the upper assertion.

Now suppose the sum diverges and $`|F_j|\ge\delta 2^j`$. Fix $`m`$. If infinitely many favorable times $`n\in\bigcup_{j\in J} F_j`$ satisfy $`2\le r(n)\le D_*\sqrt n`$ for some fixed $`D_*`$, Appendix A applies along those times. Otherwise the non-singleton ratios tend uniformly to infinity over late favorable times wherever defined.

Set

```math
\ell_j=\lceil10\log_2(\log j)\rceil,\qquad
s_j=2^{j-\ell_j},\qquad T_j=2^{j+1}-s_j.
```

Use the fresh increments in $`(s_j,2^{j+1}]`$ translated to start at zero. By reversal, for any fixed $`a>0`$,

```math
P\!\left(\max_{0\le u\le s_j}|S_u-S_{s_j}|\ge a\sqrt{2^j/H_j}\right)
\le 2e^{-a^2 2^j/(2s_j H_j)}
\le 2e^{-c_a(\log j)^9}.
```

This is summable. Choose $`a`$ smaller than half the displacement constant in the fresh event. Then almost surely all sufficiently late fresh witnesses transfer to the original walk without earlier visits, and their absolute positions exceed $`n^{1/3}`$ since the old path includes 0. Overlap of the blocks does not affect this implication.

**Many singleton times.** If at least $`\delta 2^j/2`$ favorable times have target 1 in infinitely many selected intervals, use those intervals. At a fresh time $`t=n-s_j`$ of this kind require a strict record above $`\sqrt{T_j}`$ at $`u=t-m+1`$ followed by $`m-1`$ positive steps. This gives $`m`$ singletons at $`t`$. Since $`u\asymp T_j`$, reversal and strict ballot summed over accessible heights in $`(2\sqrt{T_j},3\sqrt{T_j}]`$ give probability $`\gg_m T_j^{-1/2}`$. The count $`Y`$ of successes has $`EY\gg_{m,\delta}\sqrt{T_j}`$ and $`EY^2=O(T_j)`$. Indeed every such $`t`$ is a strict record, and records at $`t\lt t'`$ require strict records on two disjoint increment segments, with product bound $`C/\sqrt{t(t'-t)}`$ by reflection. Summing the latter gives the stated second moment. Thus the probability of success is bounded below by a fixed positive constant. Since $`s_j\to\infty`$ we can thin to disjoint fresh blocks and use independence. No divergent weight is needed in this case.

**Remaining times.** Each sufficiently late selected interval now contains at least $`\delta 2^j/2`$ favorable non-singletons. In fresh coordinates these have $`t\ge T_j/3`$ and

```math
r(n)^2/t\le H_j+O(H_j s_j/2^j)=H_j+o(1).
```

Use §XI with $`H=\lceil H_j\rceil+2`$ on the interval $`[2^j-s_j,2^{j+1}-s_j)`$, selecting only those times. The resulting finite event $`E_j`$ uses just the fresh increments and provides witnesses at a favorable time beyond $`c\sqrt{2^j/H_j}`$ in the translated walk. Partition the indices according to the deterministic choice of a low or high group in §XI. At least one class carries divergent weight.

For a **low group** the probability is at least $`c_m H^{-6}e^{-H/4}\ge(\log j)^2 w_j`$ eventually. If this class carries divergent weight, group its indices by $`2^k\le j\lt 2^{k+1}`$ and keep a parity of $`k`$ with divergent weight. Within each retained group keep the residue class of $`j`$ modulo $`\lceil100\log_2(k+2)\rceil`$ maximizing the retained weight. The loss in each group is at most this modulus as a factor, absorbed by $`(\log j)^2`$. The spacing exceeds $`1+\ell_j`$ eventually within groups, and the parity choice separates different groups. We obtain a divergent sum of probabilities on disjoint fresh increments, proving infinitely many successes almost surely.

For a **high group** we have $`P(E_j)\gg_m w_j`$ and the event forces a fresh maximum at least $`c_0\sqrt{2^j H_j}`$. If this class carries divergent weight put

```math
D_j=E_j\cap\{M_{2^{j+1}}\le C_0\sqrt{2^j H_j}\}.
```

The cap is on the full path. For fixed large $`C_0`$ the loss by (21) is $`O(C_0\sqrt{H_j}e^{-C_0^2 H_j/4})=o(w_j)`$, so $`P(D_j)\ge P(E_j)/2`$ eventually. For $`i\lt j`$ with $`2^{i+1}\le s_j`$ use independence of $`D_i`$ and $`E_j`$ to get

```math
P(D_i\cap D_j)\le P(D_i)P(E_j)\le2P(D_i)P(D_j).
```

For an overlap, $`j-i\lt 1+\ell_j`$ and so $`j\le2i`$ eventually, with $`O(\log\log i)`$ possibilities per $`i`$. Except for a bounded number of gaps the older cap is at most half the later required maximum by geometric growth and $`H_j\asymp\log j`$. The full walk also has at least the required maximum on $`E_j`$. Thus on $`D_i`$ the independent increments after $`2^{i+1}`$ must supply a maximum of at least $`(c_0/2)\sqrt{2^j H_j}`$ for $`D_j`$ to occur. By (21) this costs $`O(e^{-cH_j})`$ conditionally. These bounds have bounded sum per $`i`$ including the bounded gaps charged at one.

The finite-tail second moment argument of §V now gives positive probability of infinitely many $`D_j`$. The almost sure transfer above and finite-permutation invariance of the event of $`m`$ distant witnesses infinitely often **on favorable times** give probability one. Intersecting over $`m`$ proves the selected-interval assertion.

**From sums to the integral.** The function $`v^{3/2}e^{-v/2}`$ decreases for $`v>3`$. On each dyadic interval the integral is between the two endpoint values of this function at $`g`$ times $`\log 2`$. The endpoint sums differ by an index shift and adding a fixed constant to $`g`$ changes the weights by bounded factors. Under the upper envelope in divergence, squaring gives $`r(n)^2/n\le g(n)+O(1)`$. Take all large $`j`$ with $`H_j=g(2^{j+1})+C'`$ so every time is favorable. Under the lower envelope in convergence take $`H_j=g(2^j)-C'`$ since $`r(n)^2/n\ge g(n)-O(1)`$. This proves both parts with no continuity hypothesis.

If visits start at time one, use the walk $`(S_{u+1}-S_1)_{u\ge0}`$ with horizon $`n-1`$ and target $`r(n)`$. For the integral test replace $`g(t)`$ by $`g(t+1)`$ to allow jumps. The unit change of horizon costs $`O(\sqrt{g(n)/n})`$ in the central curve, within the error band, and the integral has the same convergence by change of variables.

## Appendix A. Non-singletons on the diffusive scale

Here we supply the distant-site version of Theorem 3, (18), §§9–11 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-occupation-counts/PROOF.md>. For fixed $`D_*,m`$ and all large $`n`$, uniformly for $`2\le r\le D_*\sqrt n`$, with probability at least a positive constant there are $`m`$ sites above $`c\sqrt n`$ with exactly $`r`$ visits. All constants here may depend on $`D_*,m`$. We may increase $`D_*`$ to at least 1.

For the critical chain $`Q`$ of §III let $`I_r=[\lceil r/4\rceil,\lfloor3r/4\rfloor]\cap\mathbb Z`$, closed under $`i\mapsto r-i`$. We first justify a trial from any $`i\in I_r`$. Fix $`0\lt\eta\lt1`$ and put $`t=\max(1,\lfloor\eta r\rfloor)`$. With probability at least $`c_\eta>0`$ a transition with sum $`r`$ and both endpoints in $`I_r`$ occurs within $`t`$ steps before the population exceeds $`Mr`$, where $`M\ge60`$ is absolute.

For $`i\le K`$ and integer $`T\ge1`$ Doob's inequality with $`z=1+1/(2T)`$ yields

```math
P_i(\max_{s\le T} Z_s>MK)\le e^{-(M/3-1)K/T},
```

since $`E_i z^{Z_T}=(1+1/T)^i`$ by §II and $`\log z\ge1/(3T)`$. For large $`r`$ and $`t\ge4`$ a single surviving family in §III gives, for $`i,j\in I_r`$ and $`t/2\le s\lt t`$,

```math
Q^s(i,j)\ge i p_s^2(1-p_s)^{i+j-2}\ge \frac r{4t^2}e^{-8r/t}.
```

Here $`1/t\le p_s\le2/t\le1/2`$. Also $`\sum_{j\in I_r}Q(j,r-j)\ge1/4`$ for large $`r`$ by the binomial identity in §III. The expected number of desired transitions ignoring the cap is at least $`e^{-8r/t}/48`$. From any start this expectation is at most $`1+C\sum_{s=1}^t(sr)^{-1/2}=O(1)`$ by the overlap formula. Stopping at the first occurrence gives probability at least $`c e^{-8r/t}`$. Now choose $`M`$ large enough, independently of $`\eta`$, that the cap loss is at most half this bound for $`r/t\ge1`$. For fixed $`\eta`$ we have $`r/t\le2/\eta`$ when $`t\ge4`$. For the finitely many remaining $`r`$ take the immediate transition $`i\to r-i`$, including $`1\to1`$ for $`r=2`$. Stop a trial at its first success or failure. We will also use extinction by $`T=\lfloor\eta K\rfloor`$ from $`i\le K`$ without exceeding $`MK`$. Its probability is bounded below for large $`K`$ by subtracting the same cap loss from $`(T/(T+1))^i\ge e^{-K/T}`$.

Choose $`\delta>0`$ small and then $`0\lt\eta\lt10^{-4}`$ so that

```math
2M\big((m+3)\eta D_*^2+60\delta^2\big)\lt 1/2.
```

Use $`K=\max(r,\lfloor\delta\sqrt n\rfloor)`$ complete excursions at zero and $`T=\lfloor\eta K\rfloor`$. With probability bounded below both initial populations lie in $`[0.45K,0.55K]`$. Extinguish the left chain by $`T`$ with the cap. On the right keep the first $`T`$ steps in $`[0.4K,0.6K]`$ with probability at least half by the squared martingale inequality, since the failure bound is $`2iT/(0.05K)^2`$. This puts subsequent marked sites strictly beyond $`T`$.

If the current state is outside $`I_r`$ it exceeds $`b=\lfloor3r/4\rfloor`$ and $`K>r`$. Run to first entrance into $`[0,b]`$. For each $`i>b`$ the masses $`Q(i,j)`$ are nondecreasing through $`j=b`$ by the ratio $`(i+j)/(2(j+1))`$ for $`j\lt b`$. Hence the first entrance lands in $`I_r`$ with probability at least $`|I_r|/(b+1)\ge1/3`$ by summing over possible entrance times and previous states. Extinction is almost sure by the iterate in §II. Requiring entrance within $`60K`$ steps loses at most $`K/(60K+1)`$ by the survival bound, and the cap $`MK`$ loses at most $`1/M`$ by Doob. This extra stage occurs only for $`K=\lfloor\delta\sqrt n\rfloor`$.

Run $`m`$ successive trials on the right, restarting at the first success each time, then extinguish within another $`T`$ steps under the cap. Each trial costs at most $`T`$ spatial steps for large $`n`$. The joint probability is bounded below by strong Markov. The total walk time through the return is at most

```math
2MK\big((m+3)T+60K\mathbf1_{\{K>r\}}\big)\lt n/2.
```

After the return keep the walk strictly below $`T`$ for $`n`$ fresh steps. This has probability bounded below by reflection since $`T\gg\sqrt n`$. It preserves all $`m`$ exact counts through time $`n`$. On any given infinite subsequence satisfying the bounds on $`r`$, the event of infinitely many such successes has positive probability by taking tail unions. Use the distant-witness zero-one argument of §V and intersect over $`m`$. The lower cutoff 2 is essential to this construction.

## Appendix B. A prescribed time for singletons

For fixed $`m`$ and large $`N`$ we prove

```math
P(\#\{x>\sqrt N:L_N(x)=1\}\ge m)\gg_m1/\log N.
```

At $`u\in[N/4,N/2]`$ require a strict record above $`\sqrt N`$, then $`m-1`$ positive steps and strict survival above the last record after that through $`N`$. This gives $`m`$ distinct singletons. Reversing the first $`u`$ increments gives strict-record mass $`(x/u)P(S_u=x)`$ at height $`x>0`$ by ballot. Sum feasible heights in $`(\sqrt N,2\sqrt N]`$ for a lower bound $`c/\sqrt N`$. The subsequent factors are $`2^{-(m-1)}`$ and $`q^+_{N-u-m+1}`$ where $`q_v^+`$ is the strict positive survival probability for $`v`$ steps. Reflection gives $`q_v^+\asymp(v+1)^{-1/2}`$ including $`q_0^+=1`$. The number $`Y`$ of successful starts has $`EY\gg_m1`$.

Every successful start is a time when all earlier positions are strictly lower and all later positions strictly higher. Two such cuts at $`u,u+s`$ have joint probability $`q_u^+ b_s q_{N-u-s}^+`$ by independence, where $`b_s`$ is the probability that a fresh segment ends above 0 with its interior strictly between its endpoints. The convolution over $`u`$ is bounded uniformly by the survival estimate. Summing $`b_s`$ over $`1\le s\le N`$ costs at most $`\sum_{x=1}^N 1/(2x)`$ because for each positive endpoint $`x`$ the segment must hit $`x`$ for the first time before returning to 0. Including the bounded diagonal gives $`EY^2=O(\log N)`$. Cauchy–Schwarz proves the bound. This argument requires no uniform positive probability at a single prescribed time for $`r=1`$.
