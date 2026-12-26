# Cubic logarithmic growth of the number of distinct favourite sites

OpenAI Codex and Cinna Davis · 26 December 2026

We continue §§1–4 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-favourite-sites/PROOF.md>. The walk $`S`$ starts at 0 on $`\mathbb Z`$ and takes independent fair unit steps. Its local times $`L_n(x)`$ include times 0 through $`n`$. Write $`M_n=\max_x L_n(x)`$, $`F_n=\{x:L_n(x)=M_n\}`$, and $`A(n)=|\bigcup_{i=0}^n F_i|`$. Thus $`A(0)=1`$ and ties count in full.

**Theorem 2.** There are deterministic constants $`0<c<C<\infty`$ such that almost surely, for all sufficiently large $`n`$,

```math
c(\log n)^3\le A(n)\le C(\log n)^3.
```

Also $`\mathbb E A(n)\asymp(\log n)^3`$ as $`n\to\infty`$. In particular $`\log A(n)/\log\log n\to3`$ almost surely. The bounds leave the convergence of $`A(n)/(\log n)^3`$ undecided.

Every lower bound below counts sites that were **unique** favourites when a visit level was reached for the first time. Every upper bound counts all ties. Consequently the almost-sure bounds hold on one event of probability one for the number of distinct values of *any* selection $`v_i\in F_i`$. The expectation bounds apply to every measurable selection.

There are two different questions about repetition. How often can the same site hold two records at different levels? Sections 5–8 bound that probability, giving the order in expectation and the almost-sure exponent. How likely are two different sites to be favourites in one short interval of levels? Sections 9–11 use this second estimate to give the constant-factor upper bound almost surely. Section 12 uses the first estimate again, this time in independent blocks of increments, to give the matching lower bound.

Throughout, $`c,C`$ may change between estimates. We use natural logarithms unless a base is specified. The population scale $`H`$ is a sufficiently large integer.

## 5. First record holders

For integers $`h\ge1`$ put

```math
t_h=\inf\{n:M_n=h+1\},\qquad X_h=S_{t_h}.
```

These times are finite almost surely by recurrence. Only one count changes in a step, so $`F_{t_h}=\{X_h\}`$. For $`H\le h<k<2H`$ and $`d=k-h`$ we prove

```math
\mathbb P(X_h=x)\le \frac C H e^{-c|x|/H}, \tag{8}
```

```math
\mathbb P(X_h=X_k)\le C\exp\!\left(-c\sqrt{d/H}\log H\right). \tag{9}
```

For (8), the part of the walk before first hitting $`x`$ costs at most $`C e^{-c|x|/H}`$ by §4. The $`h`$ excursions after the hit cost at most $`C/H`$ by the fixed-level estimate at the end of §3. The same proof gives (8) for every $`H\le h<2H`$ including the last level.

For (9) we can enlarge $`C`$ to cover $`d<H/(\log H)^2`$ trivially. For the rest of §§5–7 set

```math
\frac H{(\log H)^2}\le d\le H,\qquad
\alpha=\sqrt{d/H},\qquad b=(h+1)/2,\qquad b'=d/2.
```

After the first hit of a fixed $`x`$, split the next $`k`$ excursions from $`x`$ into samples of sizes $`h`$ and $`d`$. Conditional on their signs, let $`Z,W`$ be the independent branching populations on the positive side for the two samples, starting from $`z,w`$. If both records belong to $`x`$, (6) gives the necessary inequalities

```math
\begin{aligned}
Z_{i-1}+Z_i &\le 2b,
\\ (Z+W)_{i-1}+(Z+W)_i &\le 2(b+b')
\end{aligned}
\qquad(1\le i\le H). \tag{10}
```

We dropped competing visits before the first hit and allowed ties. On the negative side keep only the first inequality, for the chain started at $`h-z`$. Write $`u=|z-b|/\sqrt H`$ and $`v=|w-b'|/\sqrt d`$. The key estimate for the positive side is

```math
\mathbb P_{z,w}\{\text{(10) holds}\}
\le \frac{C(1+u+v)^3}{\sqrt H}\,e^{-c\alpha\log H}. \tag{11}
```

Indeed (4) gives at most $`C(1+u)/\sqrt H`$ for the negative side. The two sides are conditionally independent. The signs give independent binomials with parameters $`(h,1/2)`$ and $`(d,1/2)`$, so $`u,v`$ have bounded fourth moments uniformly. Multiply the averaged bound by the same pre-hit estimate as for (8) and sum over $`x`$, at cost $`O(H)`$. This proves (9) once we have (11).

## 6. A loss at each doubling

First consider boundaries for individual populations. Put $`B_i=b+\sqrt H\,i^{1/4}`$ and impose

```math
Z_i\le B_i,\qquad Z_i+W_i\le B_i+b'. \tag{12}
```

The ordinary survival cost of the first inequality alone is of order at most $`1/\sqrt H`$ for typical starts. We will obtain the extra factor in (11) by tracking how much deficit $`B_i-Z_i`$ is lost when the second inequality fails.

Take any power of two $`m`$ with $`H^{1/4}\le m\le H^{1/2}/2`$. Start at any state satisfying (12) at $`m`$. At each $`i\ge m`$ define

```math
x_i=\frac{B_i-Z_i}{\sqrt{Hi}},\qquad
y_i=\frac{W_i-b'}{\sqrt{di}},\qquad
U_i=1+x_i^2+y_i^2,\qquad V_i=x_i+\lambda\alpha U_i.
```

Here $`x_i,y_i`$ are coordinates of the populations, and $`U_i`$ is a weight, unrelated to the excursion counts $`U_s(j)`$ of §3. On surviving states $`x_i\ge\max(0,\alpha y_i)`$. Write $`a=x_m`$, $`y=y_m`$. Let $`S`$ in this section denote survival of (12) at **every integer step** from $`m+1`$ through $`2m`$. Expectations in this section are conditional on the starting state. We claim that some absolute $`\lambda,\kappa>0`$ give

```math
\sqrt2\,\mathbb E[V_{2m}\mathbf 1_S]\le(1-\kappa\alpha)V_m. \tag{13}
```

### Stopping the deficit

Stop at $`\sigma`$, the first failure after $`m`$, capped at $`2m`$. On failure, the negative part of $`B_\sigma-Z_\sigma`$ is nonzero only when $`Z`$ crosses its own boundary. At each step still at risk, the overshoot estimate of §1 bounds its conditional expected contribution by $`C\sqrt H`$ times the conditional probability of that crossing. Such crossings before or at the first failure are disjoint. Stopping $`Z`$ therefore gives

```math
\begin{aligned}
\sqrt2\,\mathbb E[x_{2m}\mathbf 1_S]
 &= a+\frac{\mathbb E[B_\sigma-B_m]}{\sqrt{Hm}}
    -\frac{\mathbb E[(B_\sigma-Z_\sigma)\mathbf 1_{S^c}]}{\sqrt{Hm}}
 \\ &\le a+Cm^{-1/4}.
\end{aligned} \tag{14}
```

For fixed $`0<\eta<1<M`$ we can improve this on $`\eta\le a\le M,\ |y|\le M`$ to

```math
\sqrt2\,\mathbb E[x_{2m}\mathbf 1_S]
\le a+Cm^{-1/4}-c(\eta,M)\alpha. \tag{15}
```

We need failure while the first population is still substantially below its own boundary. Run the two chains freely, including after any failure. Uniformly in this box there is a positive probability, bounded away from zero, of all three events

```math
\begin{aligned}
B_i-Z_i &\ge (\eta/2)\sqrt{Hm} &&(m\le i\le3m/2),
\\ W_i-b' &\ge 2\sqrt{dm} &&(3m/2\le i\le2m),
\\ Z_{2m} &>B_{2m}.
\end{aligned}
```

Here are details of the uniform assertion. For either chain $`P`$ let $`q=P_m`$. In the box, $`Z_m/H=b/H+O_M(\sqrt{m/H})`$ and $`W_m/d=1/2+O_M(\sqrt{m/d})`$. In particular $`m/q\to0`$ uniformly in both cases. Use a fresh independent row of offspring at each step. Replace the sum of $`G-1`$ over the current population by the sum over exactly $`q`$ entries of that same row. The cumulative difference is a martingale whose final second moment is

```math
2\sum_{l=0}^{m-1}\mathbb E|P_{m+l}-q|
\le C\sqrt q\,m^{3/2},
```

since $`\mathop{\mathrm{Var}}(P_{m+l})=2ql`$. By Doob's inequality its maximum in absolute value divided by $`\sqrt{qm}`$ tends to zero in probability.

With fixed row sizes Donsker's invariance principle applies to the $`qm`$ independent centered entries. Under division by $`\sqrt{qm}`$ it gives Brownian motion of variance rate 2 on $`[0,1]`$. Linear interpolation just at row endpoints has the same limit. Its difference from the fine interpolation is controlled by twice the modulus of continuity at mesh $`1/m`$, which tends to zero in probability by tightness.

Along any sequence of allowed parameters with $`H\to\infty`$, take a subsequence with $`Z_m/H`$ tending to a point of $`[1/2,1]`$. Then $`W_m/d\to1/2`$. The changes in the two chains over the next $`m`$ steps, divided by $`\sqrt{Hm}`$ and $`\sqrt{dm}`$ respectively, converge jointly to independent Brownian motions with positive variance rates. For the first change use the polygonal path that is zero until time $`1/2`$ and rises linearly to $`M+2`$ at time 1. For the second use a linear rise from 0 to $`M+3`$ by time $`1/2`$, then a constant path.

The open uniform tubes of radii $`\eta/4`$ and $`1/2`$ about these paths have positive joint Brownian probability. For instance, subdivide the linear pieces sufficiently finely, require the Gaussian grid values to be close to the target and the Brownian bridge fluctuations within each piece to stay below half the tolerance. The finite collection of bridge events has positive probability by scaling and independence. These tubes imply the three displayed events for large $`H`$ since $`(B_{2m}-B_m)/\sqrt{Hm}=O(m^{-1/4})`$. The open-set lower bound for weak convergence rules out any sequence on which the joint probability tends to zero.

We can further require that $`Z`$ make no upward jump larger than $`\sqrt{dm}`$ up to and including the first failure. Before each such step $`Z\le2H`$, so the exponential estimate in §2 with parameter a small multiple of $`\sqrt{dm}/H`$ gives total error at most $`m e^{-c\alpha^2m}=o(1)`$, uniformly. Failure occurs by $`2m`$. If $`\sigma\le3m/2`$ the deficit at failure is at least $`(\eta/2)\sqrt{Hm}`$. Otherwise the previous successful step has

```math
B_{\sigma-1}-Z_{\sigma-1}\ge W_{\sigma-1}-b'\ge2\sqrt{dm}.
```

The jump bound leaves at least $`\sqrt{dm}`$. Hence the positive failure deficit has expectation at least $`c(\eta,M)\sqrt{dm}`$. Keeping this term in (14) proves (15).

### The quadratic weight

We show that for suitable $`M,\eta`$ and some $`\rho<1`$, outside the box $`\eta\le a\le M,\ |y|\le M`$ in the surviving region,

```math
\sqrt2\,\mathbb E[U_{2m}\mathbf 1_S]\le\rho U_m. \tag{16}
```

First drop the survival condition. The means of the final coordinates are $`(a+O(m^{-1/4}))/\sqrt2`$ and $`y/\sqrt2`$. Their variances are $`Z_m/H\le2`$ and $`W_m/d=1/2+y\sqrt{m/d}\le1/2+|y|`$. It follows that

```math
\sqrt2\,\mathbb E U_{2m}\le (a^2+y^2)/\sqrt2+C(1+a+|y|).
```

Take $`\rho=0.9`$, then $`M`$ large. This proves (16) for $`a>M`$ or $`|y|>M`$ and gives a bound $`C_M`$ for the left side throughout the remaining box.

If $`0\le a<\eta`$ and $`|y|\le M`$, survival requires $`Z`$ to remain below the constant $`B_{2m}`$ for $`m`$ steps. By (2), $`\mathbb P(S)\le C(a+m^{-1/4})`$. Also $`\mathbb E U_{2m}^2\le C_M`$ there. Indeed one family at generation $`m`$ has fourth centered moment $`O(m^3)`$ by the zero-or-geometric law in §1. Independence and the variance formula give

```math
\mathbb E_q (Z_m-q)^4\le C(qm^3+q^2m^2).
```

Use this with $`q=O_M(H)`$ and $`q=O_M(d)`$, respectively, and $`m\le d\le H`$. Cauchy–Schwarz now gives (16) for $`\eta`$ sufficiently small and $`H`$ sufficiently large.

### Combining the two estimates

With $`M,\eta`$ fixed, choose $`0<\lambda\le1`$ with $`\lambda C_M<c(\eta,M)/4`$. Throughout the allowed scales $`m^{-1/4}=o(\alpha)`$. Inside the box, (15) and the bound $`C_M`$ give a loss from $`V_m`$ of at least $`c(\eta,M)\alpha/2`$, and $`V_m`$ is bounded there. Outside, (14) and (16) give a loss at least $`\lambda(1-\rho)\alpha U_m/2`$ because $`U_m\ge1`$. Since $`V_m\le(1+\lambda)U_m`$ this proves (13).

## 7. From adjacent sums to the two-record bound

Let $`m_0`$ be the smallest power of two at least $`H^{1/4}`$ and $`m_1`$ the largest at most $`H^{1/2}`$. On (10), any failure of (12) at $`m_0\le i\le H`$ forces an upward jump larger than $`2\sqrt H\,i^{1/4}`$ for $`Z`$ or $`Z+W`$, from a population at most $`2H`$. The latter process also obeys the branching law, by independence. As in §2 these failures cost at most $`2H e^{-c\sqrt{m_0}}`$ in total.

At $`m=m_0`$ let $`J`$ require the first inequality of (10) up to $`m`$ and both inequalities of (12) at $`m`$. The starting weight satisfies

```math
\mathbb E_{z,w}[V_m\mathbf 1_J]\le C(1+u+v)^3/\sqrt m. \tag{17}
```

Let $`\tau`$ be the first failure of the first inequality of (10). By (4) with horizon $`r`$ and $`g=0`$,

```math
\mathbb P_z(\tau>r)\le C(1+u)/\sqrt r\qquad(1\le r\le m).
```

The population just before any step up to and including $`\tau`$ is at most $`2H`$, since $`z\le h`$ and the surviving adjacent sums are at most $`2b`$. Orthogonality of martingale increments gives

```math
\mathbb E_z[(Z_{m\wedge\tau}-z)^2]
=\mathbb E_z\sum_{l=0}^{m-1}2Z_l\mathbf 1_{\{\tau>l\}}
\le CH(1+u)\sqrt m.
```

As $`(B_m-z)^2/(Hm)\le C(1+u^2)/\sqrt m`$, this proves $`\mathbb E[x_m^2\mathbf 1_J]\le C(1+u^2)/\sqrt m`$. For $`y_m^2`$ keep only $`\tau>m`$, independent of $`W`$, and use $`\mathbb E_w y_m^2\le2+v^2`$. These estimates, with $`|x_m|\le1+x_m^2`$, give (17).

Now iterate (13), keeping $`J`$ and requiring (12) through $`m_1`$. There are $`\log_2(m_1/m_0)\ge c\log H`$ doublings. The expectation of $`V_{m_1}`$ restricted to these paths is bounded by

```math
\frac{C(1+u+v)^3}{\sqrt{m_1}}e^{-c\alpha\log H}.
```

For the remaining generations through $`H`$ require only $`Z_i\le B_i`$. The shifted boundary has bounded cost in (2), since the increments of $`i^{1/4}`$ decrease. The remaining conditional probability is at most

```math
\frac C{\sqrt H}(1+\sqrt{m_1}\,x_{m_1})
\le C\sqrt{m_1/H}\ V_{m_1},
```

where $`m_1^{-1/2}\le\lambda\alpha`$ for large $`H`$. Multiply the last two bounds and add the negligible jump error. This proves (11) and hence (9).

## 8. Distinct holders across several scales

On a dyadic scale $`H`$ let

```math
Q_H=H^{-2}\sum_{H\le h,k<2H}\mathbf 1_{\{X_h=X_k\}}.
```

By (9), $`\mathbb E Q_H\le C/(\log H)^2`$. The diagonal contributes $`1/H`$, and by monotonicity the off-diagonal sum after normalization is bounded by $`C\int_0^1 e^{-c\sqrt{s}\log H}\,ds`$.

For a large integer $`L`$ consider the $`L`$ scales $`H=2^j`$ with $`L\le j<2L`$. Give each record weight $`1/H`$ within its scale. For $`2\le R\le2^L`$ keep only records with $`H/R\le|X_h|\le RH`$. By (8) the chance of discarding any given record is at most $`C(1/R+1/H+e^{-cR})\le C'/R`$. The expected discarded weight is at most $`CL/R`$, and $`\mathbb E\sum_H Q_H\le C/L`$. By Markov, except with probability $`C/R`$, the retained weight is at least $`L/2`$ and $`\sum_H Q_H\le R/L`$.

Write $`p_{H,x}`$ for the retained weight at $`x`$ from scale $`H`$. Then $`\sum_{H,x}p_{H,x}^2\le\sum_H Q_H`$. A retained site is nonzero and can occur only for $`|x|/R\le H\le R|x|`$, hence in at most $`1+2\log_2 R`$ scales. Applying Cauchy–Schwarz first over these scales at each site, then over sites, gives at least

```math
\frac{L^3}{4R(1+2\log_2 R)} \tag{18}
```

distinct retained sites.

All these records have been reached by $`n_L=2^{6L}`$ except with probability at most $`2^{-L}`$ for large $`L`$. Indeed the maximal inequality for $`S_t^2`$ bounds the probability of displacement exceeding $`2^{7L/2}`$ at any time through $`n_L`$ by $`2^{-L}`$. Otherwise $`n_L+1`$ visits to at most $`2\cdot2^{7L/2}+1`$ sites give $`M_{n_L}>2^{2L}`$.

Fix $`R`$ large enough to obtain (18) by time $`n_L`$ with probability at least $`1/2`$. Thus $`\mathbb E A(n_L)\ge c L^3`$, and consecutive integer values of $`L`$ give the lower bound for all large $`n`$ by monotonicity. Theorem 1 gives the upper bound in expectation.

For the almost-sure exponent take $`L=2^k`$, $`R=k^2`$. Both failure probabilities are summable in $`k`$. Hence eventually almost surely $`A(n_L)\ge cL^3/(k^2\log k)`$. Consecutive selected times have logarithms in ratio 2. Monotonicity and Theorem 1 now imply $`\log A(n)/\log\log n\to3`$ almost surely. To remove the remaining losses in the two directions we use different arguments.

## 9. Restricting the walk to intervals

For the almost-sure upper bound we need estimates at different spatial scales that we can add with a variance bound. Give each integer its own independent infinite stack of fair left and right instructions. Use the next unused instruction of the current site on each departure. This realizes simple random walk.

For an integer interval $`I`$ keep the successive visits to $`I`$, omitting all times outside it. The resulting path, called the trace, starts at the point of $`I`$ nearest 0. It is a reflected walk in which an outward instruction at an endpoint gives a one-step hold. Indeed a nearest-neighbour excursion outside must return to the same endpoint, and returns almost surely. Thus the trace is a function of the stacks in $`I`$ alone. Its local times at each retained instant agree exactly on $`I`$ with those of the original walk. The same construction works for subintervals and the identities hold simultaneously for the countably many intervals.

Set $`H=2^j`$ with $`j`$ large. We count positive sites that become favourites with $`H\le m<2H`$ completed excursions. The negative side follows by reflection. Fix a large constant $`K`$ and put

```math
a=\lfloor H/j^6\rfloor,\qquad b=\lceil KH\log j\rceil,\qquad
I=[a,b+H]\cap\mathbb Z.
```

By (5) and §4 the expected number of such sites outside $`[2a,b]`$ on the positive side is at most

```math
Cj^2\left(j^{-6}+e^{-cK\log j}\right).
```

Choose $`K`$ so that this is summable in $`j`$. Only finitely many discarded sites occur almost surely. For $`2a\le x\le b`$, go back to the visit at which $`x`$ attained its favourite count. Then it was also a favourite of the trace on $`I`$. Let $`N_j`$ count distinct such trace favourites in $`[2a,b]`$ with visit numbers from $`H+1`$ to $`2H`$. Use the entire infinite trace, so $`N_j`$ depends only on the stacks in $`I`$.

For one block of visit numbers, a site with at least $`l`$ and $`p`$ available neighbours in the two directions, $`1\le l,p\le H`$, has probability at most $`C/\sqrt{lp}`$ of being a trace favourite there. Indeed, after its first hit the local times on those sites at returns to the candidate have the same law as for the unrestricted walk, by taking the trace of a fresh walk. Drop all earlier visits and apply the shortened tests in §3. This bound works for any initial point of the reflected walk.

In $`I`$ we can take $`l=\ell_x=\min(H,\lfloor x/4\rfloor)`$ and $`p=H`$. Summation without the first-hit restriction costs at most $`C\log j`$ per block, since

```math
\sum_{x=2a}^b\frac1{\sqrt{H\ell_x}}\le C(1+b/H).
```

For the first moment keep the restriction. The trace starts at $`a`$ with $`x-a\ge x/2`$. On each full passage of length $`4H`$ toward $`x`$, the geometric parameter in §4 is unchanged. A left step at the starting level, including a hold at $`a`$, cannot succeed before a return. Thus we gain a factor $`Ce^{-cx/H}`$ independently of the post-hit test. The weighted sum is bounded by an absolute constant per block, using $`\sum_{x\le4H}x^{-1/2}=O(\sqrt H)`$ and the exponential tail beyond. There are $`O(j^2)`$ blocks, so

```math
\mathbb E N_j\le Cj^2.
```

## 10. Two sites in a block of visit numbers

In §§9–11 the block length bound is again $`d=\lfloor H/(\log H)^2\rfloor`$. Take a block starting at visit number $`h=m_0+1`$ of actual length $`d_0\le d`$, so $`h+d_0-1\le2H`$, including for the shortened final block. Write $`E_x`$ for the event that $`x\in[2a,b]`$ is a favourite in the trace on $`I`$ at some visit number in this block.

For $`x<y`$ let $`r=y-x`$. If $`r\ge4`$ set $`p=\min(H,\lfloor r/4\rfloor)`$. Keep just the tests of being a favourite in the same block in the respective subintervals

```math
[x-\ell_x,x+p],\qquad [y-p,y+H].
```

Call these events $`D_x,D_y`$. The intervals are disjoint and lie in $`I`$. Restricting a trace at a visit preserves the visit number and the favourite property there. Thus $`E_x\cap E_y\subset D_x\cap D_y`$. The latter tests are independent and §9 gives

```math
\mathbb P(E_x\cap E_y)\le\mathbb P(D_x)\mathbb P(D_y)
\le\frac C{p\sqrt{H\ell_x}}. \tag{19}
```

Summing $`1/p`$ over short distances would cost a full logarithm. For $`4\le r\le H/(\log H)^4`$ we will improve (19) to

```math
\mathbb P(E_x\cap E_y)
\le\frac C{r\sqrt{H\ell_x}\sqrt{\log H}}+CH^{-9}. \tag{20}
```

In this range $`p=\lfloor r/4\rfloor`$. The two sites need to have nearly equal visit counts when the first reaches $`h`$. The unused stacks between the two test intervals supply a bound on how likely that is.

### How close the counts must be

Fix an orientation $`(u,v)=(x,y)`$ or $`(y,x)`$ in advance. Let $`T_u,T_v`$ be the times of their $`h`$th visits in the trace, and let $`L`$ be the count of $`v`$ at $`T_u`$. On $`E_u\cap E_v`$ with $`T_u<T_v`$ we have $`L<h`$. Set

```math
G=\left\lceil C_0\left(\sqrt{dr\log H}+r\log H\right)\right\rceil
```

with $`C_0`$ sufficiently large. Uniformly in this range of $`r`$ we have $`G/\sqrt{Hr}\le C/\sqrt{\log H}`$ and $`G=o(H)`$. We show that $`L\ge h-G`$ is necessary except on an event of unconditional probability at most $`CH^{-11}`$.

When $`v`$ is a favourite at its $`k`$th visit in the block, let $`s`$ be the number of complete excursions from $`u`$ since $`T_u`$. Then $`h+s\le k`$ and $`s+1\le d_0`$. Count all visits to $`v`$ in these excursions and in the current excursion completed to its end, giving $`k-L\le U_{s+1}(v-u)`$ in the fresh walk from $`u`$. Hence

```math
h-L\le1+\max_{1\le t\le d+1}\left(U_t(v-u)-t\right).
```

Apply the strong Markov property at $`T_u`$ for the fixed $`u`$. A single excursion contributes zero unless it reaches $`v`$, with hitting probability $`1/(2r)`$. Given a hit, the number of visits at $`v`$ is geometric on the positive integers with parameter $`1/(2r)`$. Both assertions follow from gambler's ruin, and taking the trace leaves both counts unchanged. For this contribution $`Y`$ we have $`\mathbb E Y=1`$, $`\mathop{\mathrm{Var}}Y=4r-2`$, and $`\mathbb E[Y^2 e^{cY/r}]\le Cr`$ by the geometric series. Taylor's inequality gives $`\mathbb E e^{t(Y-1)}\le e^{Crt^2}`$ for $`0\le t\le c/r`$.

Since the counts are integers, $`L<h-G`$ requires the displayed maximum to be at least $`G`$. Exponential Markov and a union bound give an error at most

```math
(d+1)\exp\!\left[-c\min\left\{\frac{G^2}{(d+1)r},\frac G r\right\}\right]
\le CH^{-11}.
```

Indeed the minimum is at least $`\min(C_0^2/2,C_0)\log H`$ and $`d+1\le H`$. This bound uses no conditioning on the test outcomes or on the order of the hits.

### The unused stacks

Translate and, if necessary, reflect coordinates so that $`u`$ is at 0 and $`v`$ at $`r`$. The trace starts strictly to the left of 0 or strictly to the right of $`r`$. Let $`e=0`$ in the former case and $`e=1`$ in the latter. Run it through $`T_u`$, regardless of whether $`T_u<T_v`$. For $`1\le i\le r+1`$ let $`n_i`$ count crossings from $`i-1`$ to $`i`$. For $`1\le i\le r`$ the reverse count is $`n_i+e`$ by net displacement across that edge. The last departure from each visited $`i`$ in this range must be toward 0. Thus

```math
n_{i+1}=\sum_{s=1}^{n_i+e}G_{i,s}\qquad(1\le i\le r), \tag{21}
```

where $`G_{i,s}`$ counts outward instructions in the $`s`$th run ending in an inward instruction at $`i`$. Empty sums cover unvisited sites. These run lengths in the original independent stacks have the geometric offspring law of §1.

The first $`h-1`$ departures from $`u`$ determine $`n_1`$. Recursion through the stack at $`p`$ determines $`n_{p+1}`$ entirely in the test interval at $`u`$. Write $`q=n_{r-p}`$ and let $`\mathcal F`$ be generated by all stacks outside the sites

```math
p+1,\ldots,r-p-1.
```

Both tests and $`n_{p+1}`$ are $`\mathcal F`$-measurable. To reach $`q`$ the recursion takes $`t=r-2p-1\ge r/4`$ steps in fresh independent stacks. For every integer $`q_0\ge H/8`$,

```math
\mathbb P(q=q_0\mid\mathcal F)\le C/\sqrt{Hr}. \tag{22}
```

Indeed the conditional law is that of the ordinary population at generation $`t`$ from $`n_{p+1}`$ ancestors, plus an independent contribution from immigration. For $`e=0`$ this contribution vanishes. For $`e=1`$ there is one additional parent at each step. By §1 the generating function for its combined descendants is

```math
\prod_{i=1}^t f_i(s)
=\prod_{i=1}^t \frac{1+(i-1)(1-s)}{1+i(1-s)}
=\frac1{1+t(1-s)}.
```

This geometric variable on the nonnegative integers has mean $`t`$. Its chance of exceeding $`H/16`$ is at most $`C e^{-cH/r}`$, smaller than any fixed inverse power of $`H`$ in this range. Otherwise the ordinary population must supply at least $`H/16`$. Apply (1) with $`\theta=1/16`$ to prove (22).

### How many inputs at the other endpoint are possible?

For each input $`q_0`$ at index $`r-p`$, continue (21) through the stack at $`r`$, using the same endpoint stacks for every input. Denote the resulting value of $`n_r+n_{r+1}+e`$ by $`F(q_0)`$. This nondecreasing map is $`\mathcal F`$-measurable. For the actual input, $`F(q)=L`$ since every visit to $`v`$ by $`T_u`$ has ended in a departure. On $`E_u`$ we have $`q\le2H`$, since each crossing counted by $`q`$ gives a visit at one site by $`T_u`$, and $`u`$ is a favourite at or after $`T_u`$ with count at most $`h+d_0-1\le2H`$.

Except on an event of probability $`O(H^{-11})`$ over the endpoint stacks, the set

```math
\mathcal Q=\{q_0\in\mathbb Z:0\le q_0\le2H,\quad h-G\le F(q_0)\lt h\}
```

lies above $`H/8`$ and has at most $`4G+1`$ elements. We prove the two assertions separately.

**Small inputs.** Take $`m=\lceil H/8\rceil`$. The two populations in $`F(m)`$ occur after $`i=p,p+1`$ steps. For $`\lambda=c/r`$ with $`c`$ small and $`i\le r`$ the ordinary part has moment generating function

```math
\left(1+\frac{e^\lambda-1}{1-i(e^\lambda-1)}\right)^m
\le e^{3m\lambda/2}.
```

The immigration factor is at most 2 by the preceding geometric formula. Thus the chance that either population is at least $`H/5`$ is $`O(e^{-c'H/r})`$, since $`1/5>3/16`$. Off that event $`F(m)<H/2<h-G`$ for large $`H`$. Monotonicity excludes all smaller inputs.

**Separated inputs.** Compare $`q_0`$ and $`q_0+4G`$ using the same stacks. At each step the smaller population, including its extra parent if any, uses a common initial segment of the runs. The excess population uses the next runs of that fresh stack. Thus the difference has the ordinary branching law, with no immigration. In $`n_r`$ the difference is a sum of $`4G`$ independent generation-$`p`$ family sizes $`B`$, with $`\mathbb E B=1`$ and $`\mathbb E B^2=1+2p`$. For $`\lambda=c/r`$ small enough,

```math
\mathbb E e^{-\lambda B}
\le1-\lambda+(1+2p)\lambda^2/2\le e^{-3\lambda/4}.
```

The probability that this sum is at most $`G`$ is at most $`e^{-2\lambda G}`$. The difference in $`n_{r+1}`$ is nonnegative. Since $`G/r\ge C_0\log H`$, a union bound over $`0\le q_0\le2H`$ gives $`F(q_0+4G)-F(q_0)>G`$ simultaneously except at cost $`O(H^{-11})`$, by increasing $`C_0`$. Two inputs separated by $`4G`$ or more therefore cannot both lie in $`\mathcal Q`$.

### Combining the tests

Let $`B_*`$ denote the good event for the endpoint map. For this fixed orientation the preceding implications give

```math
\begin{aligned}
\mathbb P(E_u\cap E_v\cap\{T_u\lt T_v\})
&\le CH^{-11}
 +\mathbb E\!\left[\mathbf 1_{D_x\cap D_y\cap B_*}
     \sum_{q_0\in\mathcal Q}\mathbb P(q=q_0\mid\mathcal F)\right]
\\ &\le CH^{-11}+\frac{CG}{\sqrt{Hr}}\mathbb P(D_x)\mathbb P(D_y).
\end{aligned}
```

The order of the hits appears only on the left. Using it inside the conditioning in (22) could bias the middle stacks. Sum over the two orientations and use $`p\ge r/8`$, (19) and $`G/\sqrt{Hr}\le C/\sqrt{\log H}`$. This proves (20).

## 11. The almost-sure upper bound

For a block starting at $`h`$ let $`N_{j,h}=\sum_{x=2a}^b\mathbf 1_{E_x}`$. In its second moment, the diagonal and separations $`r<4`$ cost $`O(\log j)`$ by the one-site sum in §9. For larger separations sum first over $`y>x`$ with $`x`$ fixed.

* For $`H/(\log H)^4\le r\le4H`$, (19) gives a sum of $`1/p`$ bounded by $`C(1+\log\log H)`$ since $`p\ge r/8`$. For $`r>4H`$ we have $`p=H`$ and at most $`b`$ choices, costing $`O(\log j)`$.
* For $`4\le r<H/(\log H)^4`$, (20) gives a sum of $`1/(r\sqrt{\log H})`$ bounded by $`C\sqrt{\log H}`$.

Multiply by $`1/\sqrt{H\ell_x}`$ and sum over $`x`$, at cost $`O(\log j)`$. The additive errors total at most $`Cb^2 H^{-9}`$. Hence

```math
\mathbb E N_{j,h}^2\le C\sqrt j\log j,\qquad
\mathbb E N_j^2\le Cj^{9/2}\log j.
```

For the second inequality use $`N_j\le\sum_h N_{j,h}`$ over the at most $`Cj^2`$ block starts and Cauchy–Schwarz.

Start at a fixed large $`j_0`$. For $`j_0\le j\le J`$ the corresponding interval $`I`$ lies between $`2^j/(2j^6)`$ and $`C2^j\log j`$. Two such intervals are disjoint if their indices differ by more than $`C'\log J`$ for large enough $`C'`$. In this case the two counts are independent. For the remaining pairs use $`|\mathop{\mathrm{Cov}}(X,Y)|\le(\mathbb E X^2+\mathbb E Y^2)/2`$. We obtain

```math
\mathbb E\sum_{j=j_0}^J N_j\le CJ^3,\qquad
\mathop{\mathrm{Var}}\left(\sum_{j=j_0}^J N_j\right)
\le CJ^{11/2}(\log J)^2.
```

Chebyshev bounds the probability of exceeding the mean by $`J^3`$ by $`C J^{-1/2}(\log J)^2`$, summable along $`J=2^k`$. Borel–Cantelli and monotonicity therefore give an eventual $`CJ^3`$ bound with deterministic $`C`$ for every $`J`$. Add the reflected negative side, the origin, the almost surely finite discarded counts of §9 and the bounded visit scales of §4. Since $`m\le n`$ through time $`n`$, taking $`J=\lfloor\log_2 n\rfloor`$ proves the upper bound in Theorem 2.

## 12. The almost-sure lower bound

We will find many records in each of a positive fraction of disjoint time blocks. A record relative to the start of a block need not survive comparison with the earlier path. We require both that the holder lie outside the earlier range and that the local times near the block's starting point stay sufficiently far below the record at the relevant instant.

### Local times near the starting point

For a fresh walk write $`D_N=\max_{t\le N}|S_t|`$. For $`R\ge1`$, $`N\ge1`$, we use

```math
\begin{aligned}
\mathbb E\!\left[\left(\sup_{t\le N,\ |x|\le R}
         |L_t(x)-L_t(0)|\right)^4\right]&\le C(R^4+NR^2),
\\ \mathbb E M_N^2&\le CN.
\end{aligned} \tag{23}
```

With $`\mathop{\mathrm{sgn}}(0)=0`$, summing the one-step changes in absolute distance gives

```math
|S_t-z|-|z|=\sum_{i\lt t}\mathop{\mathrm{sgn}}(S_i-z)(S_{i+1}-S_i)
           +L_t(z)-\mathbf 1_{\{S_t=z\}}.
```

Subtract two such identities for $`x<y`$ at distance $`l=y-x`$. The terms outside the martingale in the expression for $`L_t(x)-L_t(y)`$ have absolute value at most $`2l+2`$. The martingale $`W_t`$ has increments $`a_i(S_{i+1}-S_i)`$ with predictable $`|a_i|\le2\mathbf 1_{\{x\le S_i\le y\}}`$. Let $`U`$ count the visits to $`[x,y]`$ through $`N`$. By the binomial bound $`\sup_z\mathbb P(S_i=z)\le C/\sqrt{i+1}`$ and the Markov property,

```math
\mathbb E U^2\le C(l+1)^2
\sum_{0\le i\le j\le N}\frac1{\sqrt{(i+1)(j-i+1)}}\le Cl^2 N.
```

For $`V=\sum_{i<N} a_i^2\le4U`$ and $`W^*=\max_{t\le N}|W_t|`$, expand the fourth power one step at a time. Conditional symmetry cancels the odd terms, giving

```math
\mathbb E W_N^4
=\sum_{i\lt N}\mathbb E[6W_i^2a_i^2+a_i^4]
\le 6(\mathbb E[(W^*)^4])^{1/2}(\mathbb E V^2)^{1/2}+\mathbb E V^2.
```

Doob's $`L^4`$ inequality now gives $`\mathbb E[(W^*)^4]\le C\mathbb E V^2`$. Thus the $`L^4`$ norm of the maximum local-time difference through $`N`$ is at most $`C(l+N^{1/4}\sqrt l)`$.

Round $`R`$ up to a power of two $`R'\le2R`$. At subdivision depth $`k`$ in $`[0,R']`$ the largest of the $`2^k`$ adjacent differences on that mesh, maximized also over time, has $`L^4`$ norm at most

```math
C2^{k/4}\left(R'/2^k+N^{1/4}\sqrt{R'/2^k}\right).
```

Every integer point can be reached from 0 using at most one such interval per depth. Sum the geometric bounds from depth zero to unit mesh, then use reflection. This proves the first part of (23).

The same sign identity at zero gives $`\mathbb E L_N(0)^4\le CN^2`$, using $`V\le N`$ for its martingale and $`\mathbb E S_N^4\le3N^2`$. The exponential maximal inequality and $`\cosh t\le e^{t^2/2}`$ give

```math
\mathbb P(D_N\ge r)\le 2e^{-r^2/(2N)}.
```

In particular $`\mathbb E D_N^2\le CN`$. For $`D_N\le\sqrt N`$, the fourth-moment bounds on the interval of radius $`\sqrt N`$ give a contribution at most $`CN`$ to $`\mathbb E M_N^2`$. On the shell $`2^{i-1}\sqrt N<D_N\le2^i\sqrt N`$, $`i\ge1`$, apply Cauchy–Schwarz using the local-time supremum on the larger radius and the shell probability. The contribution is at most $`CN(1+4^i)\exp(-4^{i-1}/4)`$. Summation gives the rest of (23).

### Records in a fresh block

There are fixed $`T,R_0,a_0,\delta,c_0>0`$ with $`\delta<a_0/2`$ such that the following event has probability at least $`3/4`$ for every sufficiently large $`H`$. In a fresh block of $`N=\lceil TH^2\rceil`$ increments there are at least $`c_0(\log H)^2`$ distinct holders of records $`h+1`$, $`H\le h<2H`$, with $`t_h\le N`$ and

```math
a_0H\le |X_h|\le R_0H,\qquad
\max_{|x|\le\delta H} L_{t_h}(x)\le h-\delta H. \tag{24}
```

All times, positions and counts here refer to the fresh block, including its initial visit. Call records meeting these requirements usable.

First make the chance of failure for each given $`h`$ at most $`1/50`$. Choose $`T`$ large. If $`M_N\le2H`$, then $`2D_N+1\ge(N+1)/(2H)`$, which has probability at most $`Ce^{-cT}`$ by the displacement bound. Next take $`a_0`$ small and $`R_0`$ large. By (8) the two spatial failures cost at most $`Ca_0+Ce^{-cR_0}+O(1/H)`$.

To control counts near the origin fix a small $`\rho>0`$. We claim

```math
\mathbb P\{L_{t_h}(0)\ge\lfloor h-\rho H\rfloor\}
\le C(\rho+H^{-1/2})^2.
```

On this event, at visit number $`\lfloor h-\rho H\rfloor`$ to 0 every count is at most $`h+1`$. At that visit $`s=\lfloor h-\rho H\rfloor-1`$ excursions have been completed. Test this necessary condition using (6) and (4) on both sides with horizon $`H`$, $`b=(h+1)/2`$ and $`g=0`$. Given the signs the initial populations are $`z,s-z`$. Both initial positive deficits from $`b`$ are at most $`|z-s/2|+\rho H/2+2`$. The product bound averaged over $`z\sim\mathop{\mathrm{Bin}}(s,1/2)`$ is at most

```math
\frac C H\mathbb E\left(1+\frac{|z-s/2|+\rho H/2+2}{\sqrt H}\right)^2
\le C'(\rho+H^{-1/2})^2.
```

Choose $`\rho`$ small. By (23) the chance that the local-time oscillation from 0 within radius $`\delta H`$ exceeds $`\rho H/2`$ at any time through $`N`$ is at most $`C(\delta^4+T\delta^2)/\rho^4`$ for large $`H`$. Choose $`0<\delta<\min(\rho/2,a_0/2)`$ small enough. Off these failures (24) holds, proving the stated per-record estimate.

The expected number of failures is at most $`H/50`$, so fewer than $`H/2`$ records are usable with probability at most $`1/25`$. By §8 we have $`Q_H\le C'/(\log H)^2`$ except with probability $`1/10`$, taking $`C'`$ large. When both bounds hold, Cauchy–Schwarz gives at least $`(H/2)^2/(H^2 Q_H)\ge(\log H)^2/(4C')`$ distinct usable holders. This proves the claimed probability. We estimated $`Q_H`$ on the infinite walk, but having this many usable holders by time $`N`$ is determined entirely by the block.

### Joining the blocks

Fix a large integer $`Q`$ and let $`H_j=Q^j`$. Use consecutive disjoint blocks of $`\lceil TH_j^2\rceil`$ increments. In the coordinates of block $`j`$ let $`D_j',M_j'`$ be its maximum absolute displacement and maximum local time. Put

```math
Y_j=\frac{2D_j'+M_j'}{H_j}.
```

The $`Y_j`$ are independent with uniformly bounded second moments by (23) and the displacement estimate. Their means are bounded by $`C_T`$ independent of $`Q`$. Call a block good when it supplies the asserted number of distinct usable holders. Its indicator also depends only on its own increments. The strong law for independent centered variables applies separately to both sequences, since the variances divided by $`j^2`$ are summable. Almost surely, eventually the average of the first $`J`$ variables $`Y_j`$ is at most $`C_T+1`$ and the fraction of good blocks at least $`2/3`$.

Put $`P_j=\sum_{i<j}H_iY_i`$. Before block $`j`$, each site has been visited at most $`P_j`$ times, and the entire old range, including 0, lies within distance $`P_j`$ of the new starting point. Indeed earlier path diameters are at most $`2D_i'`$, and summing visit counts can only overcount block junctions. Interchanging sums gives

```math
\sum_{j=1}^J\frac{P_j}{H_j}
\le\frac1{Q-1}\sum_{i=1}^J Y_i.
```

Choose $`Q`$ with $`(C_T+1)/(\delta(Q-1))<1/6`$ and $`Q(a_0-\delta)>R_0+\delta`$. Eventually at least half the first $`J`$ blocks are good and satisfy $`P_j\le\delta H_j`$.

In any such block a usable holder is outside the earlier range. At its record time each old site has count at most $`h-\delta H_j+\delta H_j=h`$ by (24), even after adding the earlier visits. All other sites except the holder have at most $`h`$ visits by definition of a fresh record. The holder has $`h+1`$ visits and is the unique global favourite. Its distance from 0 belongs to $`[(a_0-\delta)H_j,(R_0+\delta)H_j]`$, disjoint for different $`j`$ by the choice of $`Q`$.

These blocks contribute at least $`c_0(\log Q)^2\sum_{j=1}^{\lfloor J/2\rfloor}j^2\ge cJ^3`$ distinct favourites, even if the successful indices are the earliest possible ones. Total elapsed time through block $`J`$ is comparable to $`Q^{2J}`$. Between successive endpoints use monotonicity of $`A`$ and the fact that the logarithm of the later endpoint is $`O(J)`$. This proves the almost-sure lower bound and completes Theorem 2.
