# The Erdős–Révész upper bound for distinct favourite sites

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`S_0=0`$ and let the increments of $`S`$ be independent, each equal to $`1`$ or $`-1`$ with probability $`1/2`$. Write

```math
L_n(x)=\sum_{i=0}^n \mathbf 1_{\{S_i=x\}},\qquad
M_n=\max_{x\in\mathbb Z} L_n(x),\qquad
F_n=\{x\in\mathbb Z:L_n(x)=M_n\}.
```

We count each site the first time it belongs to $`F_n`$, even if it only ties for the maximum. Thus

```math
A(n)=\left|\bigcup_{i=0}^n F_i\right|,\qquad A(0)=1.
```

Since $`F_0=\{0\}\subset F_1`$, starting the union at time 1 gives the same count for $`n\ge1`$.

**Theorem 1.** An absolute constant $`C`$ satisfies

```math
\mathbb E A(n)\le C(1+\log(n+1))^3 \qquad(n\ge0).
```

For each $`\varepsilon>0`$, almost surely

```math
A(n)=O\!\left((\log n)^3(\log\log n)^{1+\varepsilon}\right).
```

In particular $`A(n)<(\log n)^4`$ for all sufficiently large $`n`$ almost surely. This proves the conjecture just before question 3 on p. 60 of P. Erdős and P. Révész, *Problems and Results on Random Walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>. The matching order bounds are proved separately in §§5–12 at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-favourite-sites/GROWTH.md>.

## Counting at returns to a site

Fix $`x`$. At visit number $`m+1`$ the walk has completed exactly $`m`$ excursions from $`x`$ since first hitting it. For $`H\le m<2H`$, a first-hit estimate will reduce the sum over all sites to an effective count of order $`H`$. At a single $`m`$ the probability that the excursions give no competitor more than $`m+1`$ visits is at most $`C/H`$. Summing that bound over every $`m`$ would lose a factor $`H`$.

Instead we test blocks of about $`H/(\log H)^2`$ consecutive values of $`m`$. For a block starting at $`m_0`$, the local times in the first $`m_0`$ excursions must satisfy a spatial upper bound that depends on the extra excursions in the block. We estimate its cost in §§1–2 and average that cost in §3. This gives the same $`C/H`$ bound for an entire block. Each doubling of the visit count thus contributes at most $`C(1+\log H)^2`$ sites in expectation.

All logarithms without subscripts are natural. Constants $`c,C>0`$ can change between inequalities. We work with sufficiently large integers $`H`$ and treat bounded visit counts in §4. Write $`v_+=\max(v,0)`$.

## 1. A branching process below a moving boundary

One particle has $`k`$ children with probability $`2^{-k-1}`$ for $`k=0,1,\ldots`$, independently for each particle. Denote this offspring variable by $`G`$ and the population at generation $`i`$ by $`Z_i`$. We write $`\mathbb P_z,\mathbb E_z`$ when $`Z_0=z`$. The process is a martingale, with one-step conditional variance $`2Z_i`$ given generation $`i`$. In particular $`\mathop{\mathrm{Var}}_z Z_i=2zi`$.

### A bound on individual probabilities

For any fixed $`\theta>0`$, integers $`s\ge\theta H`$, $`1\le l\le H`$ and any $`z\ge0`$,

```math
\mathbb P_z(Z_l=s)\le \frac{C_\theta}{\sqrt{Hl}}. \tag{1}
```

The $`l`$th iterate of the offspring generating function $`1/(2-u)`$ is

```math
f_l(u)=1-\frac{1-u}{1+l(1-u)}.
```

Thus a family started by one ancestor survives to generation $`l`$ with probability $`p=1/(l+1)`$. Its size given survival is geometric on the positive integers with parameter $`p`$. Given $`k\ge1`$ surviving families, their total has the law of the trial number of the $`k`$th success in independent Bernoulli trials. Its mass at $`s`$ is

```math
p\,\mathbb P\{\mathop{\mathrm{Bin}}(s-1,p)=k-1\}.
```

By Fourier inversion the largest atom of this binomial is at most $`C/\sqrt{(s-1)p(1-p)}`$. Indeed the modulus of its characteristic function for $`|t|\le\pi`$ is bounded by $`\exp(-c(s-1)p(1-p)t^2)`$. Multiplication by $`p`$ gives (1), uniformly in $`k`$. Zero surviving families cannot give $`s>0`$.

### Survival

For $`1\le N\le H`$ take real numbers $`H/2\le B_0\le\cdots\le B_N\le2H`$. Put

```math
D(B)=\sum_{r=1}^N\frac{B_r-B_{r-1}}{\sqrt{Hr}}.
```

We claim

```math
\mathbb P_z\{Z_r\le B_r\text{ for }1\le r\le N\}
\le \frac C{\sqrt N}
\left(1+\frac{(B_0-z)_+}{\sqrt H}\right)e^{C D(B)}. \tag{2}
```

Adding initial particles only increases the population under the coupling by families. If $`z>B_0`$ use $`\lfloor B_0\rfloor`$ as the initial population for an upper bound. Its deficit is less than one. We can therefore suppose $`z\le B_0`$. Let $`\tau`$ be the first crossing $`Z_r>B_r`$, $`1\le r\le N`$, with $`\tau=\infty`$ in the absence of a crossing. Write $`q_r=\mathbb P_z(\tau>r)`$, so $`q_0=1`$.

**Overshoot.** Given the past and a first crossing at the next step, the conditional mean overshoot is at most $`C\sqrt H`$. Indeed, for $`w\ge1`$ the one-step mass and its ratio at adjacent initial states are

```math
p_w(k)=\binom{w+k-1}{k}2^{-w-k},\qquad
\frac{p_{w+1}(k)}{p_w(k)}=\frac{w+k}{2w}.
```

After restricting to $`k>B_r`$ and renormalizing, the ratio remains increasing. Thus the conditional law given crossing increases stochastically with $`w`$ (the two normalized masses cross at most once). The previous population is at most $`B_r`$. Compare with $`w'=\lfloor B_r\rfloor+1`$ particles. Their total offspring is at least $`w'`$ with probability $`1/2`$, by symmetry of the race between $`w'`$ heads and $`w'`$ tails. Its mean is $`w'`$ and its variance $`2w'`$, so the conditional mean excess over $`B_r`$ is at most $`1+2\sqrt{2w'}`$. Population zero cannot cross.

**Mean deficit.** Stop the martingale at $`\tau\wedge n`$. Each boundary increment up to and including the stopping step is counted on $`\{\tau>r-1\}`$. The first-crossing events at different times are disjoint, so the preceding bound charges the overshoot only once. For $`1\le n\le N`$ we get

```math
\begin{aligned}
\mathbb E_z[(B_n-Z_n)\mathbf 1_{\{\tau>n\}}]
 &= B_0-z+\sum_{r=1}^n(B_r-B_{r-1})q_{r-1}
 \\ &\quad+\mathbb E_z[(Z_\tau-B_\tau)\mathbf 1_{\{\tau\le n\}}]
 \\ &\le B_0-z+C\sqrt H+\sum_{r=1}^n(B_r-B_{r-1})q_{r-1}.
\end{aligned} \tag{3}
```

**Near the boundary.** For survivors at distance at least $`\eta\sqrt{Hn}`$ below $`B_n`$, divide (3) by that distance. For the rest, condition on survival and the population at $`t=\lfloor n/2\rfloor`$, then drop all later constraints except the final interval. Its lower edge is at least $`H/4`$ for $`\eta\le1/4`$. By (1) the conditional chance of hitting it is at most $`C(\eta+1/\sqrt{Hn})`$. Fix $`\eta`$ small and then $`H`$ large to make this at most $`1/4`$. Thus

```math
q_n\le\frac C{\sqrt n}\left(1+\frac{B_0-z}{\sqrt H}
+\sum_{r=1}^n\frac{B_r-B_{r-1}}{\sqrt H}q_{r-1}\right)
+\frac{q_t}{4}.
```

Set $`K_n=\max_{0\le i\le n}\sqrt{i+1}\,q_i`$. Multiply by $`\sqrt{n+1}`$ and maximize up to $`n`$. The last term contributes at most $`\sqrt2 K_n/4`$ and can be absorbed on the left. With $`a_r=(B_r-B_{r-1})/\sqrt{Hr}`$ this gives

```math
K_n\le C(1+(B_0-z)/\sqrt H)+C\sum_{r=1}^n a_r K_{r-1}.
```

Iteration multiplies the first term by at most $`\prod_{r=1}^n(1+Ca_r)\le e^{C D(B)}`$, proving (2).

## 2. A boundary for sums of adjacent generations

The local time at a site will be the sum of two consecutive populations. Neither summand need be below half the ceiling. For $`1\le N\le H`$, take

```math
H/2\le b\le H,\qquad
0=g_0\le g_1\le\cdots\le g_N\le H/4,\qquad
\Lambda=\sum_{r=1}^N\frac{g_r-g_{r-1}}{\sqrt{Hr}}.
```

Then

```math
\mathbb P_z\{Z_{r-1}+Z_r\le2(b+g_r)\text{ for }1\le r\le N\}
\le \frac C{\sqrt N}\left(1+\frac{(b-z)_+}{\sqrt H}\right)e^{C\Lambda}. \tag{4}
```

Set $`B_j=b+g_j+\sqrt H\,j^{1/4}`$ for $`0\le j\le N`$. This is in $`[H/2,2H]`$ for large $`H`$ and $`D(B)\le\Lambda+C`$ since the extra terms are $`O(j^{-5/4})`$ for $`j\ge2`$. The paths below $`B_j`$ at all positive times are covered by (2).

Consider a path satisfying the adjacent constraints and let $`j\ge1`$ be its last violation of $`Z_j\le B_j`$. It must satisfy

```math
Z_{j-1}< b+g_j-\sqrt H\,j^{1/4},\qquad
Z_j-Z_{j-1}>2\sqrt H\,j^{1/4}.
```

For fixed $`j`$ this pair of conditions has probability at most $`e^{-c\sqrt j}`$. In fact $`Z_{j-1}\le2H`$ on the first condition and

```math
\mathbb E e^{t(G-1)}=\frac{e^{-t}}{2-e^t}\le e^{Ct^2}
\qquad(0\le t\le1/4).
```

Use exponential Markov with $`t`$ a small constant times $`j^{1/4}/\sqrt H`$. Summing the bound over $`j>N/2`$ costs $`O(N^{-1/2})`$.

For each deterministic $`j\le N/2`$, keep the two conditions and $`Z_j>B_j`$, and impose $`Z_{j+u}\le B_{j+u}`$ for the remaining steps. Given the history through $`j`$, enlarge the remaining boundary to

```math
B'_u=B_{\max(2j,j+u)}\qquad (0\le u\le N-j).
```

Flattening the first $`j`$ steps gives $`D(B')\le\sqrt2 D(B)`$, since a retained increment at $`r>2j`$ now has denominator $`\sqrt{H(r-j)}`$. Moreover

```math
\frac{(B'_0-Z_j)_+}{\sqrt H}
\le (2j)^{1/4}+\sqrt{2j}\,\Lambda,
```

using $`g_{2j}\le\sqrt{2jH}\,\Lambda`$. By (2) the remaining conditional probability is at most $`C N^{-1/2}(1+\sqrt j)e^{C\Lambda}`$. Multiply by $`e^{-c\sqrt j}`$ and sum. This proves (4) by a union bound, with no stopping argument at a last crossing.

## 3. Excursions and blocks of visit counts

Start a fresh walk at 0. Its excursions from 0 back to 0 are independent and finite almost surely by recurrence. Let $`U_s(y)`$ count visits to $`y\ne0`$ in its first $`s`$ complete excursions. We will prove

```math
\mathbb P\{\exists\,m\in[H,2H)\cap\mathbb Z:
          U_m(y)\le m+1\ \text{for all }y\ne0\}
 \le \frac{C(1+\log H)^2}{H}. \tag{5}
```

### The branching law

For the positive side let $`Z_j(s)`$ count upcrossings from $`j`$ to $`j+1`$ in the first $`s`$ excursions, $`j\ge0`$. Conditional on the signs of the excursions, $`Z_0(s)`$ is the number of positive signs and $`Z_j(s)`$ evolves in $`j`$ by the law in §1.

To see the joint construction for all $`s`$, give each excursion its own independent stacks of fair inward and outward choices, one stack at each positive distance from 0. After choosing its sign, use the next entry at each departure. An arrival from below at distance $`j+1`$ starts a run of outward choices ending with the next inward choice there. Every trip farther out returns almost surely. The run lengths before the inward choice are independent copies of $`G`$. Lower stacks determine how many runs to use. The two sides are independent given the signs. Counting arrivals from both neighbours gives

```math
U_s(j)=Z_{j-1}(s)+Z_j(s)\qquad(j\ge1). \tag{6}
```

Reflection gives the other side. For background on this discrete Ray–Knight representation see Ding and Shen, §§2.1–2.2, <https://arxiv.org/pdf/1612.01983#page=3>.

### Controlling all prefixes of the extra excursions

Take $`d=\lfloor H/(\log H)^2\rfloor`$ and partition the integers in $`[H,2H)`$ into consecutive blocks of length $`d`$, shortening the last as needed. Fix a block starting at $`m_0`$. Separate the first $`m_0`$ excursions from the next $`d`$, which we call the extra sample. Even for the short last block we can draw all $`d`$ extras for estimates.

Temporarily let $`Z_r(s)`$ refer to the first $`s`$ extra excursions on one chosen side. For $`R=1,2,4,\ldots`$ with $`R\le H`$, put

```math
W_R=\max_{0\le r\le 2R,\ 0\le s\le d}
     \frac{(s-2Z_r(s))_+}{\sqrt{dR}}.
```

We claim

```math
\mathbb P(W_R\ge u)\le 2e^{-cu^2}\qquad(u>0). \tag{7}
```

The contribution $`Y`$ of one excursion at generation $`r`$ is zero for the other sign and otherwise has the law of $`Z_r`$ from one ancestor. Thus $`\mathbb E(2Y)=1`$ and $`\mathbb E[(2Y)^2]=2+4r`$. By $`e^{-v}\le1-v+v^2/2`$ for $`v\ge0`$ and $`1+w\le e^w`$,

```math
\mathbb E e^{t(1-2Y)}\le e^{C(1+r)t^2}\qquad(t\ge0).
```

There are two different filtrations in (7).

* At $`r=2R`$ reveal the extra excursions one at a time, signs included. By independence and Jensen's inequality, $`\exp(t(s-2Z_{2R}(s)))`$ is a nonnegative submartingale in $`s`$. Doob's $`L^2`$ inequality and the last bound at $`2t`$ give an expected maximum through $`d`$ of at most $`2\exp(CdRt^2)`$.
* Now reveal all $`d`$ signs first and then successive generations for all excursions together. Each $`Z_r(s)`$ is a martingale in $`r`$. Hence $`\max_{s\le d}\exp(t(s-2Z_r(s)))`$ is a nonnegative submartingale in $`r`$. Its final expectation is bounded by the first calculation.

The maximal inequality in $`r`$ now gives $`2\exp(CdRt^2-tu\sqrt{dR})`$ as a probability bound. Optimize in $`t>0`$ to get (7).

### A random boundary of bounded cost

For each side use just the extra sample to define

```math
g_0=0,\qquad
g_j=\frac12\left(1+\min\left\{d,\sum_{\substack{R\le j\\R\ \mathrm{dyadic}}}
            \sqrt{dR}\,W_R\right\}\right)\qquad(1\le j\le H).
```

This is nondecreasing, with $`g_H\le(1+d)/2\le H/4`$ for large $`H`$. On the positive side,

```math
s-U_s^{\mathrm{extra}}(j)\le 2g_j-1
\qquad(0\le s\le d,\ 1\le j\le H).
```

Indeed the left side is at most $`d`$, and by (6) is the average of $`s-2Z_{j-1}(s)`$ and $`s-2Z_j(s)`$. Both are controlled by choosing $`R\le j<2R`$. The same argument applies on the negative side.

Each dyadic term first enters at $`j=R`$, so the cost in (4) satisfies

```math
\Lambda\le\frac1{2\sqrt H}+\frac12\sqrt{\frac dH}
           \sum_{R\le H,\ R\ \mathrm{dyadic}} W_R.
```

For every fixed $`K>0`$ we have $`\mathbb E e^{K\Lambda}\le C_K`$ uniformly in $`H`$. The number of terms times $`\sqrt{d/H}`$ is bounded. Apply Jensen's inequality to their average, then integrate the tail in (7). Cauchy–Schwarz gives the same conclusion for $`\Lambda^++\Lambda^-`$, the sum of the costs for both sides.

If any $`m=m_0+s`$ in this block works in (5), the first $`m_0`$ excursions necessarily satisfy

```math
U_{m_0}(\pm j)\le m_0+1+s-U_s^{\mathrm{extra}}(\pm j)
                 \le m_0+2g_j^\pm\qquad(1\le j\le H).
```

Condition on the entire extra sample and on the signs alone of the first $`m_0`$ excursions. The boundaries are fixed, while the two original populations evolve independently starting from $`z`$ and $`m_0-z`$, where $`z`$ counts the original positive signs. Apply (4) to both with $`b=m_0/2`$. The conditional probability is at most

```math
\frac C H\left(1+\frac{|z-b|}{\sqrt H}\right)^2
             e^{C(\Lambda^++\Lambda^-)}.
```

The binomial $`z`$ has variance $`m_0/4\le H/2`$ and is independent of the extra sample. Averaging gives $`C/H`$ per block. There are at most $`C(1+\log H)^2`$ blocks, proving (5).

Two variants will be useful. With tests only out to distances $`l,p`$ on the two sides, where $`1\le l,p\le H`$, (4) gives $`C/\sqrt{lp}`$ per block by the very same conditioning. For a single fixed $`m`$ one can dispense with the extras and use $`b=m/2`$, $`g_j=1/2`$ for $`j\ge1`$.

## 4. Counting sites

Let $`T_x`$ be the first hit of a fixed $`x`$ and set $`M_{-1}=0`$. If $`x`$ is ever a favourite at count $`m+1`$, it was a favourite at the instant of its $`(m+1)`$st visit. Going back that far leaves its own count unchanged and can only lower competing counts. For $`H\le m<2H`$ this implies both $`M_{T_x-1}\le2H`$ and the event in (5) for the walk restarted at $`x`$. These two necessary conditions are independent by the strong Markov property.

For $`x>0`$, split the journey into the $`\lfloor x/(4H)\rfloor`$ full passages from $`4Hi`$ to $`4H(i+1)`$, beginning with $`i=0`$. Within each passage the number of visits to its left endpoint, including the initial visit, is geometric on the positive integers with parameter $`1/(8H)`$. Success before a return requires a right step and then hitting $`4H`$ before 0 from 1 in translated coordinates. The latter probability is $`1/(4H)`$ by gambler's ruin. Thus the chance of more than $`2H`$ visits is $`(1-1/(8H))^{2H}`$, bounded away from zero. Successive passages are independent. Reflection and the trivial case $`x=0`$ give

```math
\mathbb P(M_{T_x-1}\le 2H)\le C e^{-c|x|/H}.
```

Let $`N_H`$ count distinct sites ever favourite with $`H\le m<2H`$, with no time cutoff. Multiplying by (5) and summing over $`x`$ gives $`\mathbb E N_H\le C(1+\log H)^2`$, since the exponential sum is $`O(H)`$. For bounded $`H`$ use the passage estimate alone. The same estimate with $`H=1`$ gives finite expectation for $`N_*`$, the number ever favourite on their first visit, since then $`M_{T_x-1}\le1`$. This includes the origin at time zero.

At time $`n`$ we have $`m\le n`$ for every visit so far. Hence

```math
A(n)\le N_*+\sum_{\substack{H\le n\\H\ \mathrm{dyadic}}} N_H.
```

Summing expectations proves the first assertion of Theorem 1. For $`n_k=\lfloor\exp(2^k)\rfloor`$, Markov's inequality gives

```math
\mathbb P\{A(n_k)>2^{3k}k^{1+\varepsilon}\}\le C k^{-1-\varepsilon}.
```

By Borel–Cantelli only finitely many of these events occur almost surely. For $`n_k\le n<n_{k+1}`$ use $`A(n)\le A(n_{k+1})`$, $`\log n\asymp 2^k`$ and $`\log\log n\asymp k`$. This proves the almost-sure bound.
