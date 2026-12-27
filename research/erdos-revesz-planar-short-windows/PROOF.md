# New sites in short windows of a planar random walk

OpenAI Codex and Cinna Davis · 26 December 2026

## The count

Start $`S`$ at $`S_0=0`$ in $`\mathbb Z^2`$. Each step independently chooses one of the four nearest neighbours with probability $`1/4`$. Write $`S[i,j]=\{S_i,\ldots,S_j\}`$ for a set of sites. For deterministic integers $`n,m\ge2`$ put

```math
\begin{aligned}
H&=\log n,\qquad L=\log m,\qquad R=|S[n,n+m]|,
\\ F=F(n,m)&=|S[n+1,n+m]\setminus S[0,n]|,
\\ \ell_n&=\sum_{i=0}^n\mathbf 1_{\{S_i=S_n\}},\qquad E_n=\pi\ell_n/H .
\end{aligned}
```

Thus $`F`$ counts times $`n\lt j\le n+m`$ with $`S_j\notin S[0,j-1]`$. Each site in the difference contributes once. We use the window length $`m=t_n`$ in the prose of Erdős and Révész, Question 19(i), p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. With the same times, part (ii) gives $`R-1`$. We discuss the endpoints in the last section.

Take $`n,m\to\infty`$ with $`L=o(H)`$. All logarithms are natural. Write $`x_+=\max(x,0)`$, $`x\vee y=\max(x,y)`$ and $`\sim`$ for a ratio tending to one. Let $`E`$ be exponential of mean one and $`Z`$ an independent standard normal.

**Theorem 1 (size).** We have $`E_n\Rightarrow E`$ and

```math
\frac{\log(1+F)}{L}=\left(1-\frac{H E_n}{L^2}\right)_+ +o_{\mathbb P}(1).
\tag{1}
```

If $`L^2/H\to0`$, then $`\mathbb P(F=0)\to1`$. If $`L^2/H\to a\in(0,\infty)`$, the indicators of $`F=0`$ and $`E_n\gt a`$ agree with probability tending to one. If $`L^2/H\to\infty`$, then

```math
\mathbb P(F\gt0)\to1,\qquad
\frac{L}{H}\log\frac{R}{F\vee1}=E_n+o_{\mathbb P}(1).
\tag{2}
```

These comparisons hold jointly for any fixed finite list of such windows at the same $`n`$. For $`m_u=\lfloor\exp(u\sqrt H)\rfloor`$ and every compact interval $`I\subset(0,\infty)`$,

```math
\sup_{u\in I}\left|
\frac{\log(1+F(n,m_u))}{\sqrt H}-(u-E_n/u)_+
\right|\xrightarrow{\mathbb P}0 .
\tag{3}
```

The limit in distribution in the uniform metric is the curve $`u\mapsto(u-E/u)_+`$.

**Theorem 2 (tails and moments).** For each fixed $`t_0\gt0`$, uniformly over all real $`t\ge t_0`$,

```math
\mathbb P(F/R\ge e^{-t})\sim 1-\exp\left(-\frac{\min(t,L)L}{H}\right).
\tag{10}
```

In particular,

```math
\mathbb P(F\gt0)\sim 1-\exp(-L^2/H).
\tag{11}
```

When $`L^2/H\to0`$, the conditional law of $`\log F/L`$ given $`F\gt0`$ tends to the uniform law on $`[0,1]`$. For every fixed real $`p\gt0`$,

```math
\mathbb E[(F/R)^p]\sim\frac{L}{pH},\qquad
\mathbb E[F^p]\sim\left(\frac{\pi m}{L}\right)^p\frac{L}{pH}.
\tag{12}
```

**Theorem 3 (fluctuations).** If also $`H=o(L^2)`$, then

```math
\left(E_n,\sqrt{\frac LH}\left[\log\frac{R}{F\vee1}-\frac{\pi\ell_n}{L}\right]\right)
\ \Rightarrow\ \left(E,\sqrt{2E}\,Z\right).
\tag{18}
```

The second marginal has density $`e^{-|x|}/2`$. The two coordinates share the same $`E`$.

Kiwi S0194 already obtained the laws for fixed positive logarithmic exponents, the collapse on the mean scale at exponent zero, and the critical zero event with its endpoint local-time comparison. We include (11) to normalize the conditional count. It also follows by extending Kiwi's coverage argument. See the sources and comparison in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-revesz-planar-short-windows/REVIEW.md>.

Our first step from coverage to a count is to give the reversed path extra crossings. If too few sites remained, those crossings would cover them before the known threshold. For the finer estimates we also need the probability of missing two specified sites.

## Reversal and the range

Set $`X_i=S_{n-i}-S_n`$ for $`0\le i\le n`$ and $`Y_j=S_{n+j}-S_n`$ for $`j\ge0`$. The reversed, negated past increments and the future increments form independent blocks. Extend $`X`$ by independent steps. These are two independent simple walks from zero, with

```math
R=|Y[0,m]|,\quad F=|Y[0,m]\setminus X[0,n]|,\quad
\ell_n=\ell(n),\qquad \ell(t)=\sum_{i=0}^{t}\mathbf 1_{\{X_i=0\}} .
```

Rotating the coordinates to their sum and difference gives two independent one-dimensional simple walks. Hence the transition probabilities at time $`i`$ are at most $`C/(1+i)`$. The return probabilities $`u_i`$ vanish at odd times and $`u_{2j}=2^{-4j}\binom{2j}{j}^2\sim1/(\pi j)`$. Thus $`g_t=\sum_{i=0}^t u_i\sim(\log t)/\pi`$ and the walk is recurrent. For fixed integer $`k\ge1`$, ordering $`k`$ positive returns gives

```math
(g_{\lfloor t/k\rfloor}-1)^k
\le\mathbb E\binom{\ell(t)-1}{k}
=\sum_{\substack{i_1,\ldots,i_k\ge1\\ \sum i_j\le t}}\prod_{j=1}^k u_{i_j}
\le(g_t-1)^k.
```

Consequently the ordinary moments of $`\pi\ell(t)/\log t`$ tend to $`k!`$. These determine the exponential law, proving the asserted local-time limit.

We record the planar range estimate of Dvoretzky and Erdős, <https://digicoll.lib.berkeley.edu/record/112766/files/math_s2_article-25.pdf#page=5>, with the moment bounds we need. Write $`b_i`$ for the probability of no return in steps 1 through $`i`$. Decomposition at the last zero gives $`1=\sum_{j=0}^i u_j b_{i-j}\ge g_i b_i`$. Applied at $`N=\lfloor i\log i\rfloor`$ and split at $`N-i`$, it gives $`1\le g_N b_i+O(i/(N-i))`$. Thus $`b_i\sim\pi/\log i`$. Reversing each prefix shows that $`Y_i`$ is new with probability $`b_i`$, so $`\mathbb E R\sim\pi m/L`$ by summation.

If $`0\le i_1\lt\cdots\lt i_k\le m`$ are all discovery times, each endpoint must be new within its own segment from $`i_{j-1}`$ to $`i_j`$, with $`i_0=0`$. These segment events depend on disjoint increments, using $`b_0=1`$. Hence

```math
\mathbb E\binom Rk\le
\sum_{\substack{s_1\ge0,\ s_2,\ldots,s_k\ge1\\\sum s_j\le m}}
\prod_{j=1}^k b_{s_j}
\le(\mathbb E R)^k .
```

For $`k=2`$ the sum is at most $`(1+o(1))(\pi m/L)^2/2`$. Indeed, on both gaps at least $`\epsilon m`$ use $`b_s\sim\pi/L`$ uniformly and count at most $`(1+o(1))m^2/2`$ pairs. The other strips contribute at most $`2(\sum_{s\le\epsilon m}b_s)\mathbb E R`$. Let $`\epsilon\downarrow0`$ after $`m\to\infty`$. Jensen's inequality now gives $`R/(\pi m/L)\to1`$ in mean square. The higher bounds ensure uniform integrability of every fixed positive power.

## Crossings and local time

Let $`B_r=\{x\in\mathbb Z^2:|x|\le r\}`$ in Euclidean norm. We use the planar potential kernel $`a`$ with $`a(0)=0`$, $`(P-I)a=\mathbf 1_{\{0\}}`$ for the transition operator $`P`$, and

```math
a(x)=\kappa\log |x|+c_0+O(|x|^{-2}),\qquad \kappa=2/\pi .
```

See Lawler and Limic, Theorem 4.4.4 and Proposition 4.6.2(b), <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=88> and <https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=97>. For the first exit $`\tau_s`$ from $`B_s`$, stopping the potential at exit gives the expected number of visits to $`y`$ before exit from start $`x`$,

```math
G_s(x,y)=\mathbb E_x a(X_{\tau_s}-y)-a(x-y).
```

In particular the hit probability for $`y\in B_s`$ is $`G_s(x,y)/G_s(y,y)`$. The martingale $`|X_i|^2-i`$ stopped at $`\tau_s\wedge t`$ gives $`\mathbb E_x\tau_s\le(s+1)^2`$. From zero, the submartingale maximal inequality gives $`\mathbb P(\max_{i\le t}|X_i|\ge s)\le t/s^2`$.

Use $`r=\sqrt m\,e^b`$ with $`b\to\infty`$ and $`b=o(L)`$. We will choose $`b`$ separately in different estimates. Let $`T_0=\tau_{2r}`$. After $`T_{i-1}`$, let $`U_i`$ be the next entrance to $`B_r`$ and $`T_i`$ the following exit from $`B_{2r}`$. Recurrence makes all these times finite. Put

```math
N(t)=\max\{i\ge0:T_i\le t\},\quad \max\varnothing=-1,\quad
d=\kappa\log 2,\quad c=\pi d=2\log 2,\quad K=L^2/c .
```

For integer times with $`J_t=\log t`$ and $`L=o(J_t)`$,

```math
cN(t)/J_t=\pi\ell(t)/J_t+o_{\mathbb P}(1).
\tag{4}
```

Indeed the initial expected visits through $`T_0`$ are $`O(L)`$. Let $`W_i`$ count visits to zero from $`U_i`$ through $`T_i`$. Conditional on the history through $`U_i`$, the Green identity and the unit overshoots give mean $`d+O(1/r)`$. After a hit, the number of visits including that hit is geometric on the positive integers by renewal, with mean

```math
G_{2r}(0,0)=D+O(1/r),\qquad D=\kappa\log(2r)+c_0=L/\pi+O(1+b).
```

Thus the conditional second moment of $`W_i`$ is $`O(L)`$. Centering each term at its conditional mean at entrance gives martingale differences for the histories through successive exits. For fixed $`A\gt0`$, Doob's inequality bounds the expected squared maximum of their partial sums up to $`\lfloor A J_t\rfloor+2`$ by $`O_A(J_tL)`$. Replacing the means by $`d`$ costs $`O_A(J_t/r)`$. Both errors are $`o_{\mathbb P}(J_t)`$.

If $`N(t)\ge\lfloor AJ_t\rfloor`$, the local time is at least $`d\lfloor AJ_t\rfloor`$ up to this error. Tightness of $`\ell(t)/J_t`$ thus gives tightness of $`N(t)/J_t`$. Also $`\mathbb P(T_0\gt t)=O(r^2/t)=o(1)`$. Bracket $`\ell(t)`$ between the local times at exits $`N(t)`$ and $`N(t)+1`$. No visits occur on the return legs before entrance. Letting $`A`$ grow proves (4).

## Missing one or two sites

Let $`A\subset B_{r/2}`$ have $`j=1`$ or $`2`$ distinct sites. Define

```math
D_A=\begin{cases}D&j=1,\\2D-a(y-z)& A=\{y,z\},\ j=2,\end{cases}
\qquad f(x)=\sum_{y\in A}\big(a(x-y)-a(x)\big).
```

Uniformly, $`D_A\asymp L`$ since $`a(y-z)\le\kappa\log r+O(1)`$. The function $`f`$ is bounded by an absolute constant on $`|x|\ge r-1`$ by the kernel expansion. Start at an entrance $`r-1\lt |x|\le r`$. Write $`V`$ for the next exit position from $`B_{2r}`$ and $`W`$ for the next entrance position in $`B_r`$ after that exit. Bounded harmonicity outside $`B_r`$ and recurrence give $`\mathbb E_x f(W)=\mathbb E_x f(V)`$.

Let $`p`$ be the probability of hitting $`A`$ before exit. Summing Green functions and then decomposing at the first hit gives

```math
jd+\mathbb E_x f(W)-f(x)+O(1/r)
=\sum_{y\in A}G_{2r}(x,y)
=p\big(D_A+O(1)\big).
```

Indeed from any hit site each exit potential has expectation $`D+O(1)`$, and the initial potentials sum to zero or $`a(y-z)`$. Thus $`p=O(1/L)`$.

Let $`Qg(x)`$ be the expectation of $`g(W)`$ times the indicator of no hit before exit. The return leg cannot hit $`A`$. For $`h=1+f/D_A`$ on the entrance shell, discarding paths in the $`f`$ term costs $`O(p/L)`$, so

```math
Qh(x)=1-p+\mathbb E_x f(W)/D_A+O(L^{-2})
=(1-jd/D_A)h(x)+O(L^{-2}).
```

Since $`h=1+O(1/L)`$, bound $`Qh`$ on both sides by $`(1-jd/D_A\pm C/L^2)h`$. Positivity and iteration, followed by comparison of $`h`$ with 1, give the probability of missing $`A`$ for $`k`$ crossings,

```math
Q^k\mathbf 1(x)=\exp\left(-\frac{jd k}{D_A}
  +O\left(\frac1L+\frac{k}{L^2}\right)\right).
\tag{5}
```

This holds uniformly for all integers $`k\ge0`$ and all allowed sites. Conditional on the path through any $`T_i`$, the same bounds hold for the next $`k`$ crossings by conditioning on the next entrance. For absence from the start through $`T_k`$ multiply the bounds by the probability of missing $`A`$ through $`T_0`$. That factor vanishes if $`0\in A`$. We will also use (5) with $`r=3m`$, where the same proof gives $`D\asymp L`$.

## When the future range is covered

Write $`V_m=Y[0,m]\cap B_{r/2}`$. The event $`\mathcal G=\{V_m=Y[0,m]\}`$ has probability tending to one by the maximal inequality. Put $`C(t)=\{V_m\subset X[0,t]\}`$ and $`C_k=C(T_k)`$. For fixed $`s\gt0`$ and $`t=\lfloor e^{sL^2}\rfloor`$,

```math
\mathbb P(C(t))\longrightarrow e^{-1/s}.
\tag{6}
```

We give the comparison of Kiwi S0194, §§1–2 of <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-rayleigh-log-law.md#L22-L67>. Dembo, Peres, Rosen and Zeitouni, Theorem 1.4, <https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p02.pdf#page=4>, give the limiting probability $`e^{-4/v}`$ for covering a disk of radius $`w`$ about zero by log time $`v(\log w)^2`$, $`v\gt0`$. Thus a disk of radius $`a_1 m^\alpha`$ for fixed $`a_1,\alpha\gt0`$ has coverage probability tending to $`e^{-4\alpha^2/s}`$ at time $`t`$, by continuity.

The same holds for centers $`z=O(m^\alpha)`$. Containment in a larger centered disk gives the lower bound. For the upper bound, start a walk at $`z`$. It hits zero by $`\lfloor\sqrt t\rfloor`$ with probability $`1-o(1)`$. Indeed in $`B_{t^{1/8}}`$ the Green ratio at zero is $`1-O((1+L)/\log t)`$ and the mean exit time is $`O(t^{1/4})`$. After the hit allow another $`t`$ steps. By translation, the probability from $`z`$ of covering the disk about $`z`$ by $`t+\lfloor\sqrt t\rfloor`$ has the centered limit, giving the upper bound by the strong Markov property.

For $`\alpha\gt1/2`$, the disk $`B_{m^\alpha}`$ contains the future range with high probability. This gives a lower bound for (6). For $`0\lt\alpha\lt1/2`$ fix a positive integer $`M`$. Place $`M`$ disjoint disks inside $`B_{3m^\alpha}`$ with radii, pairwise separations and distances from zero comparable to $`m^\alpha`$, with constants depending on $`M`$. One can scale a fixed configuration and round centers. Since the probabilities of covering any one disk and the large disk have the same limit, except on an event of probability $`o(1)`$ either the large disk is covered or each small disk contains a missed site.

In the latter case choose one such site per disk using $`X`$ alone. Let $`A`$ be this set. Take $`0\lt\beta\lt1/2-\alpha`$ and $`w=m^{\alpha+\beta}`$. By stopping at the first hit of $`A`$, the chance that $`Y`$ hits it before exiting $`B_w`$ is at least

```math
\frac{\sum_{y\in A}G_w(0,y)}
     {\max_{z\in A}\sum_{y\in A}G_w(z,y)}
=\frac{\kappa M\beta L+O_M(1)}
       {\kappa(\alpha+M\beta)L+O_M(1)}.
```

Here the diagonal contributes $`\kappa(\alpha+\beta)L+O(1)`$ and every off-diagonal term contributes $`\kappa\beta L+O_M(1)`$. The mean exit time is $`o(m)`$ and all chosen sites lie in $`B_{r/2}`$. A hit by $`m`$ precludes $`C(t)`$. First send $`m`$ and then $`M`$ to infinity, giving the upper bound $`e^{-4\alpha^2/s}`$. Let $`\alpha`$ tend to $`1/2`$ from each side to get (6).

We claim that for every fixed $`0\le q\lt1`$,

```math
\mathbb P(C_{\lfloor qK\rfloor})\longrightarrow0.
\tag{7}
```

For fixed $`\eta\gt0`$ put $`k_+=\lceil(1+\eta)K\rceil`$. By (5), the expected number missed there is at most $`(m+1)e^{-(1+\eta)L+o(L)}=o(1)`$. Also $`\mathbb P(T_{k_+}\le t)\to e^{-(1+\eta)/s}`$ by (4) and the local-time limit. Therefore

```math
\limsup\mathbb P(C(t),T_{k_+}\gt t)\le e^{-1/s}-e^{-(1+\eta)/s}.
```

Put $`k=\lfloor qK\rfloor`$. Given $`Y`$ and $`X`$ through $`T_k`$, the conditional chance of $`T_{k_+}-T_k\gt t`$ is bounded below by $`\rho(s,q)\gt0`$ independent of $`\eta`$. In fact, on each return attempt, stopping $`a`$ at entrance to $`B_r`$ or exit from $`B_t`$ gives probability

```math
\frac{\kappa\log2+O(1/r)}{\kappa\log(t/r)+O(1/r)}
\ge c_s/L^2
```

of reaching the exterior first, with $`c_s\gt0`$. From there, a return within another $`t`$ steps requires displacement at least $`t-r`$ and has probability at most $`t/(t-r)^2=o(1)`$. Successive conditioning over at least $`(1-q)K`$ attempts proves the bound. Thus

```math
\rho(s,q)\mathbb P(C_k,T_k\le t)\le\mathbb P(C(t),T_{k_+}\gt t).
```

Let $`\eta\downarrow0`$ after taking the limit superior. By (4), $`\limsup\mathbb P(C_k)\le1-e^{-q/s}`$ (for $`k=0`$ use the mean exit time). Let $`s\to\infty`$ to prove (7).

## How many sites remain

Set $`Z_k=|V_m\setminus X[0,T_k]|`$. For fixed $`q\ge0`$ and $`k=\lfloor qK\rfloor`$,

```math
\frac{\log(1+Z_k)}{L}\xrightarrow{\mathbb P}(1-q)_+ .
\tag{8}
```

By (5), $`\mathbb E Z_k\le(m+1)e^{-qL+o(L)}`$, giving the upper bound and, for $`q\gt1`$, coverage with high probability. For $`q\lt1`$ fix $`0\lt\epsilon\lt1-q`$. If at most $`e^{(1-q-\epsilon)L}`$ sites remain, continue to $`k'=\lfloor(1-\epsilon/2)K\rfloor`$. Given $`Y`$ and the history through $`T_k`$, (5) and a union bound put the chance of any survivor at most

```math
e^{(1-q-\epsilon)L}\exp\big(-(1-\epsilon/2-q)L+o(L)\big)
=e^{-\epsilon L/2+o(L)}.
```

By (7), $`\mathbb P(Z_{k'}=0)\to0`$. Thus the probability of so few sites at $`k`$ tends to zero. This proves (8).

The left side of (8) decreases with $`q`$ and the limit is continuous, so comparison at adjacent points of a finite grid gives uniform convergence in probability on compact intervals. With probability tending to one, $`\mathcal G`$ holds and $`T_0\le n`$. Then $`Z_{N(n)+1}\le F\le Z_{N(n)}`$. When $`L^2/H\to a\in(0,\infty)`$, (4) gives $`N(n)/K=HE_n/L^2+o_{\mathbb P}(1)`$. Tightness and the uniform estimate prove (1) here. For the indicator, use (7) at $`1-\epsilon`$ and coverage at $`1+\epsilon`$. The remaining probability tends to zero as $`\epsilon\downarrow0`$ since $`E/a`$ has no atom at 1. When $`L^2/H\to0`$, both $`N(n)/K`$ and $`HE_n/L^2`$ tend to infinity in probability. Coverage at $`\lfloor2K\rfloor`$ gives the claim in this case.

## Concentration before the threshold

We prove a bound for deterministic crossing indices on a separate scale $`M\ge1`$. Suppose $`M=o(L^2)`$, $`bM/L^2\to0`$ and $`k=O(M)`$. Put $`p_k=\exp(-dk/D)`$. Then

```math
\frac{Z_k}{p_k R}\xrightarrow{\mathbb P}1 .
\tag{9}
```

The upper bound in (5) for each site is $`p_k(1+o(1))`$. For $`\sqrt m\,e^{-b}\le |y|\le r/2`$, the initial chance of a hit is $`O((1+b)/L)`$ by the Green ratio, so the matching lower bound holds there. For distinct $`y,z\in B_{r/2}`$ write $`w=z-y`$. The probability of missing both through $`T_k`$ is at most

```math
p_k^2\,e^{o(1)}\max(1,\sqrt m/|w|)^\lambda,\qquad
\lambda=C M/L^2\to0 .
```

Indeed, writing $`\log^+ x=\max(\log x,0)`$, the difference of leading exponents is

```math
2dk\left(\frac1D-\frac1{2D-a(w)}\right)
=\frac{2dk(D-a(w))}{D(2D-a(w))}
\le\frac{CM}{L^2}\left(1+b+\log^+\frac{\sqrt m}{|w|}\right).
```

The uniform error from (5) and the first two terms on the right are $`o(1)`$.

Write $`h_m(w)=\mathbb P(w\in Y[0,m])`$. Then $`\sum_w h_m(w)=\mathbb E R=O(m/L)`$. For $`1\le v\le\sqrt m`$,

```math
g_m\sum_{|w|\le v}h_m(w)
\le\sum_{i=0}^{2m}\mathbb P(Y_i\in B_v)
\le C v^2\big(1+\log(m/v^2)\big).
```

The first inequality counts expected visits after a hit by $`m`$. The second sums $`\min(1,Cv^2/(1+i))`$. In particular only $`o_{\mathbb P}(R)`$ sites lie within radius $`\sqrt m\,e^{-b}`$ by the range law. Define $`w_\lambda(x)=\max(1,\sqrt m/|x|)^\lambda-1`$ for $`x\ne0`$. For $`\lambda\le1/2`$ we have

```math
\sum_{x\ne0}h_m(x)w_\lambda(x)=O(\lambda m/L).
```

On the shell $`\sqrt m\,e^{-j-1}\lt |x|\le\sqrt m\,e^{-j}`$ with integer $`j\ge0`$, the sum is at most $`C(m/L)e^{-2j}(1+j)\lambda(j+1)e^{(j+1)/2}`$ by the disk bound. Shells with outer radius below 1 are empty.

Splitting according to the first site hit and using symmetry gives

```math
\mathbb P(y,z\in Y[0,m])\le(h_m(y)+h_m(z))h_m(z-y).
```

Thus the expected sum of $`w_\lambda(z-y)`$ over distinct ordered pairs in the range is $`O(\lambda(m/L)^2)`$. The sum is $`o_{\mathbb P}(R^2)`$. Given $`Y`$, the singleton bounds and $`\mathbb P(\mathcal G)\to1`$ now give $`\mathbb E[Z_k\mid Y]/(p_k R)\to1`$ in probability. The pair bound gives $`\mathbb E[Z_k^2\mid Y]/(p_k R)^2\le1+o_{\mathbb P}(1)`$, including the diagonal contribution $`O(1/(p_k R))=o_{\mathbb P}(1)`$ since $`-\log p_k=o(L)`$. The conditional mean squared error tends to zero in probability. Bound the conditional Chebyshev estimate by 1 and average to obtain (9).

For $`H=o(L^2)`$ take $`M=H`$ and $`b=L/\sqrt H`$. Then $`dk/D=ck/L+o(1)`$ for $`k=O(H)`$. At $`k=\lfloor qH/c\rfloor`$ for fixed $`q\ge0`$, (9) gives positivity with high probability and

```math
\frac LH\log\frac{R}{Z_k\vee1}\xrightarrow{\mathbb P}q .
```

A finite grid and monotonicity give uniform convergence on compact $`q`$ intervals, with positivity checked at the right end. Use (4) and the bracketing by consecutive exits as before to prove (2). Since $`\log R/L\to1`$ in probability and $`H/L=o(L)`$, this also gives (1). Every sequence has a subsequence along which $`L^2/H`$ converges in $`[0,\infty]`$, which completes the general proof of (1).

A union bound gives the finite-list comparisons. For (3), use (1) at a finite grid of $`u`$ and $`\log m_u/\sqrt H=u+o(1)`$ uniformly on $`I`$. The count increases with $`u`$ and $`(u-e/u)_+`$ is 2-Lipschitz in $`u\gt0`$ for every $`e\ge0`$, since on the positive part $`e/u^2\le1`$. Let the grid mesh decrease. Continuity of the curve in $`e`$ in the uniform norm gives the limit in distribution in the space of bounded functions on $`I`$. This allows step functions before passage to the limit.

## Exit from a larger disk

For Theorem 2 we first replace time $`n`$ on $`X`$ by $`\tau_G`$ with $`G=n^{h/2}`$ for fixed $`h\gt0`$. Denote the new count by $`F_G`$. Both the usual radius and $`r=3m`$ satisfy $`\log r=O(L)`$ and $`2r+1\lt G`$ eventually. From $`T_j`$ on the unrestricted walk, call exit from $`B_G`$ before the next entrance to $`B_r`$ a success. Write $`\mathcal F_j`$ for the information in $`Y`$ and $`X`$ through $`T_j`$ (all of $`Y`$ is included). The conditional probability $`\rho_j`$ of success is, by stopping the potential,

```math
\rho_j=\frac{\kappa\log 2+O(1/r)}{\kappa\log(G/r)+O(1/r)}
=(1+o(1))\rho_*,\qquad \rho_*=\frac{c}{hH}.
\tag{13}
```

The estimate is uniform in the exit point. Let $`J`$ be the first successful index, starting at 0. Since $`\{J\ge j\}\in\mathcal F_j`$, for any $`A_j\in\mathcal F_j`$,

```math
\mathbb P(J=j,A_j)=\mathbb E[\mathbf1_{\{J\ge j\}}\mathbf1_{A_j}\rho_j]
\le (1+o(1))\rho_*\,\mathbb P(A_j).
\tag{14}
```

This holds also conditionally on $`Y`$. On $`\mathcal G`$ we have $`F_G=Z_J`$ since no return to the inner disk occurs on the successful leg. Successive conditioning bounds $`\mathbb P(J\gt k)`$ between $`(1-(1\pm o(1))\rho_*)^{k+1}`$. Thus for arbitrary deterministic integers $`k\ge0`$,

```math
\mathbb P(J\le k)\sim 1-e^{-(k+1)\rho_*}.
\tag{15}
```

Indeed the complement is $`\exp(-(1+o(1))(k+1)\rho_*)`$, and concavity of $`1-e^{-x}`$ gives the relative estimate even when $`(k+1)\rho_*\to0`$.

First use $`r=3m`$ so that $`\mathcal G`$ always holds. From (5), $`\mathbb E[Z_j/R\mid Y]\le C_1e^{-c_1j/L}`$ for some $`c_1\gt0`$, absorbing $`O(j/L^2)`$ into the main rate. For $`t\ge0`$ use (14) and sum the conditional Markov bounds $`\min(1,C_1e^{t-c_1j/L})`$. The sum is $`O((1+t)L)`$ by splitting at a large constant times $`(1+t)L`$ and summing the geometric tail. Therefore for every future path,

```math
\mathbb P(F_G/R\ge e^{-t}\mid Y)\le C_h(1+t)L/H,\qquad
\mathbb P(F_G\gt0\mid Y)\le C_h L^2/H.
\tag{16}
```

For positivity use $`t=\log(m+1)`$ since $`R\le m+1`$. This estimate concerns $`F_G`$ itself, so it remains available when we change the auxiliary crossing radius.

## Locating a moving threshold

Prove (10) first for $`F_G`$ with $`hH`$ in place of $`H`$, on $`t_0\le t\le L`$. Take any such sequence. Along subsequences assume $`t/L\to\alpha\in[0,1]`$ and either $`t`$ tends to a finite positive limit or $`t\to\infty`$. Put

```math
B=tL/c,\qquad k_-=\lfloor(1-\delta)B\rfloor,\quad
k_+=\lceil(1+\delta)B\rceil,\qquad 0\lt\delta\lt1 .
```

Return to $`r=\sqrt m\,e^b`$. For this argument alone take $`b=\sqrt{L/t}`$ if $`\alpha=0`$ and $`b=\sqrt L`$ otherwise. In the first case the scale in (9) is $`M=tL`$, so $`bM/L^2=\sqrt{t/L}\to0`$. This choice is independent of the one for $`M=H`$.

Define $`A_j=\mathcal G\cap\{Z_j/R\ge e^{-t}\}`$ on the unrestricted paths. We claim

```math
\mathbb P(A_{k_-})\to1,\qquad
\sum_{j\ge k_+}\mathbb P(A_j)=o(B).
\tag{17}
```

For $`\alpha\gt0`$, (8) at the moving index $`k_-/K\to(1-\delta)\alpha`$ gives a positive count exponent $`1-(1-\delta)\alpha\gt1-\alpha`$. Since $`R\le m+1`$, this proves the first assertion. For $`\alpha=0`$, (9) gives

```math
Z_{k_\pm}/R=\exp\big(-(1\pm\delta)t+o_{\mathbb P}(1)\big)
```

on events of probability tending to one, because replacing $`dk_\pm/D`$ by $`(1\pm\delta)t`$ costs $`O((1+b)t/L+1/L)=o(1)`$. This proves the first assertion and $`\mathbb P(A_{k_+})\to0`$ in this case.

By (5) for singletons and Markov's inequality, $`\mathbb P(A_j)\le C\exp(t-(1-o(1))cj/L)`$ uniformly in $`j`$. When $`t\to\infty`$, summing from $`k_+`$ gives $`O(Le^{-\delta t/2})=o(B)`$. When $`t`$ tends to a finite positive number, monotonicity gives $`o(L)`$ for the sum up to any fixed $`AL`$ above $`k_+`$. The part beyond $`AL`$ is at most $`C'Le^{-cA/2}`$ by the same bound. Let $`A\to\infty`$. This proves (17). For the event of positivity use $`t=L`$ in the indices and replace $`A_j`$ by $`\mathcal G\cap\{Z_j\gt0\}`$. The first assertion still follows from (8). In the Markov bound only, use $`\log(m+1)=L+o(1)`$.

Let $`T`$ denote the event $`F_G/R\ge e^{-t}`$ or the positivity event with those modifications. Put $`x=B\rho_*=tL/(hH)`$. On $`\{J=j\}\cap A_j`$ the event $`T`$ holds. By (14) applied to $`A_j^c`$ at its own index, then monotonicity on the unrestricted paths,

```math
\mathbb P(J\le k_-,T^c)
\le(1+o(1))\rho_*\sum_{j=0}^{k_-}\mathbb P(A_j^c)
\le(1+o(1))\rho_*(k_-+1)\mathbb P(A_{k_-}^c)=o(x).
```

On $`\mathcal G`$ the event $`T`$ implies $`A_J`$. Hence

```math
\mathbb P(J\gt k_+,T)
\le (1+o(1))\rho_*\sum_{j\ge k_+}\mathbb P(A_j)
+\mathbb P(T,\mathcal G^c)=o(x).
```

The last term is $`o(x)`$ by (16), since $`\mathbb P(\mathcal G^c)=o(1)`$ and $`t\ge t_0`$. For bounded $`x`$, these errors are $`o(1-e^{-x})`$. Apply (15) at $`k_\pm`$ and send $`\delta\downarrow0`$ using concavity as before. If $`x\to\infty`$, simply intersect $`A_{k_-}`$ and $`\{J\le k_-\}`$, both of probability tending to one. These alternatives cover all sequences by further subselection. Thus $`\mathbb P(T)\sim1-e^{-x}`$. For $`t\ge L`$ squeeze between the tail at $`L`$ and positivity. The argument applies to every sequence of thresholds, proving uniformity.

## Deterministic time, conditioning and moments

For fixed $`0\lt\epsilon\lt1`$ the exits with $`h=1-\epsilon`$ and $`h=1+\epsilon`$ bracket $`n`$ except with probability $`O(n^{-\epsilon})=o(L/H)`$ by the mean exit time and maximal inequality. The bound also holds given $`Y`$. Since counts decrease with $`X`$ time, squeeze the probabilities between the exit estimates. For every $`z\gt0`$, $`(1-e^{-z/h})/(1-e^{-z})`$ lies between 1 and $`1/h`$ in either order. The smallest scale in (10) is of order $`L/H`$ for fixed $`t_0`$. Let $`\epsilon\downarrow0`$ to prove (10) and (11). The upper estimates (16) transfer to $`F`$ with an absolute constant using $`h=1/2`$.

For $`L^2/H\to0`$ and $`0\lt v\lt1`$, divide (10) at $`t=vL`$ by (11). The result is

```math
\mathbb P\left(\frac{\log(R/F)}L\le v\ \middle|\ F\gt0\right)\longrightarrow v .
```

By the positivity bound in (16) and (11), any event of $`Y`$ with probability $`o(1)`$ still has conditional probability $`o(1)`$. Thus $`\log R/L\to1`$ under this conditioning, proving the uniform law for $`\log F/L`$.

For $`U=F/R`$,

```math
\mathbb E[U^p]=\int_0^\infty p e^{-pt}\,\mathbb P(U\ge e^{-t})\,dt .
```

Multiplying the probability by $`H/L`$ gives pointwise limit $`t`$ for $`t\gt0`$ by (10) and upper bound $`C(1+t)`$ by (16). Dominated convergence gives limit $`1/p`$ for the scaled moment. The same integration conditionally gives $`\mathbb E[U^p\mid Y]\le C_pL/H`$. Write $`D_m=R/(\pi m/L)`$. The range bounds give $`\mathbb E|D_m^p-1|\to0`$, so

```math
\left|\mathbb E[(D_m^p-1)U^p]\right|
\le C_p(L/H)\mathbb E|D_m^p-1|=o(L/H).
```

This proves (12).

## Fluctuations and the local time at the endpoint

Assume $`H=o(L^2)`$, still with $`L=o(H)`$. Use $`b=L/\sqrt H`$ and $`G=\sqrt n`$, so $`\rho_*=c/H`$. With probability tending to one, $`F_G=F`$ and $`\ell(\tau_G)=\ell_n`$. Indeed the exits at radii $`G/H`$ and $`GH`$ bracket $`n`$ except with probability $`O(H^{-2})`$. From the first exit, stopping the potential on the annulus gives probability at most

```math
\frac{\kappa\log(H^2)+O(1/r)}{\kappa\log(GH/r)+O(1/r)}
=O(\log H/H)
```

of returning to $`B_r`$ before the second exit. On $`\mathcal G`$ without such a return, neither count changes between the exits.

By (15), $`cJ/H\Rightarrow E`$. We first show

```math
\log\frac{R}{F_G\vee1}=\frac{cJ}{L}+o_{\mathbb P}(1).
\tag{19}
```

For fixed $`A,\epsilon\gt0`$, (9) with $`M=H`$ gives

```math
\sup_{0\le j\le AH}
\mathbb P\left(\left|\frac{Z_j}{p_j R}-1\right|\gt\epsilon\right)\to0 .
```

Otherwise a deterministic sequence of offending indices would contradict (9). To use the random index, sum (14) over these individual exceptional events up to $`AH`$. The sum is $`o(1)`$ because $`H\rho_*=c`$. Let $`A`$ grow. Since $`F_G=Z_J`$ on $`\mathcal G`$ and $`dj/D=cj/L+o(1)`$ uniformly in that interval, we obtain (19).

Recall the visits $`W_i`$ during crossing $`i`$. Given the history through $`U_i`$, their mean is $`\mu_i=d+O(1/r)`$. The geometric law after a hit has mean $`D_0=D+O(1/r)`$, second moment $`D_0(2D_0-1)`$ and third moment $`O(D_0^3)`$. Multiply by the hit probability $`\mu_i/D_0`$ to get conditional second moment $`\mu_i(2D_0-1)`$ and third moment $`O(L^2)`$ for $`W_i`$. Write

```math
B_0=\frac{\pi}{\sqrt{HL}},\qquad V_k=B_0\sum_{i=1}^k(W_i-d).
```

Let $`\mathcal H_i`$ denote the history of the walk through $`U_i`$. For fixed real $`v`$, uniformly in the entrance,

```math
\mathbb E[\exp(iv B_0(W_i-d))\mid\mathcal H_i]
=1-v^2 c/H+o(1/H).
```

Indeed $`H B_0|\mu_i-d|=O(\sqrt{H/L}/r)=o(1)`$, the conditional second moment about $`d`$ is $`2dL/\pi+o(L)`$, and the Taylor remainder times $`H`$ is $`O(HB_0^3L^2)=O(\sqrt{L/H})=o(1)`$.

At $`U_i`$ one knows whether the attempt from $`T_{i-1}`$ failed. Multiply the conditional estimate by this failure indicator and condition again at $`T_{i-1}`$. By (13) the conditional expectation of the product of the indicator and the exponential is

```math
1-(1+v^2)c/H+o(1/H).
```

Thus $`a_k=\mathbb E[\mathbf1_{\{J\ge k\}}e^{iv V_k}]`$ satisfies $`a_0=1`$ and $`a_{k+1}=(1-(1+v^2)c/H)a_k+o(1/H)`$ uniformly, by the modulus bound one. Iterating for $`k\le AH`$ incurs $`o(1)`$ total error. Applying (13) once more at $`T_k`$ gives

```math
\mathbb E[\mathbf1_{\{J=k\}}e^{iv V_k}]
=\frac cH\left(1-(1+v^2)c/H\right)^k+o(1/H)
```

uniformly in this interval. Multiply by $`e^{iuck/H}`$ for real $`u`$, sum, and use (15) to discard the tail as $`A\to\infty`$. The limiting joint characteristic function of $`(cJ/H,V_J)`$ is

```math
\int_0^\infty e^{-(1+v^2-iu)x}\,dx
=\frac1{1+v^2-iu}.
```

This is the transform of $`(E,\sqrt{2E}\,Z)`$ by conditioning on $`E`$. The initial segment contributes $`O_{\mathbb P}(L)`$ visits and hence $`o_{\mathbb P}(1)`$ on scale $`B_0`$. There are no visits during the final escape. Transferring back to $`n`$ gives

```math
B_0\ell_n-\frac{cJ}{\sqrt{HL}}=V_J+o_{\mathbb P}(1),
\qquad E_n-\frac{cJ}{H}=o_{\mathbb P}(1),
```

the second identity by multiplying by $`\sqrt{L/H}`$. By (19) the second coordinate in (18) is $`-V_J+o_{\mathbb P}(1)`$. Conditional normal symmetry proves (18), and $`1/(1+v^2)`$ is the transform of the stated Laplace density.

## Endpoint conventions

For a window also counting time $`n`$, part (i) gives $`F+I_n`$ where $`I_n=\mathbf1_{\{S_n\notin S[0,n-1]\}}`$. Part (ii) then gives $`R`$. By reversal $`\mathbb P(I_n=1)=b_n\sim\pi/H=o(L/H)`$, so all probability comparisons above survive the change, even for the smallest tails in (10). For the conditional law this error is also negligible relative to (11). Since $`F+I_n\le R`$ and $`I_n`$ is independent of $`R`$, the moment changes in (12) are at most $`b_n`$ and $`b_n\mathbb E[R^p]`$, respectively, both negligible. If the right endpoint $`n+t_n`$ is excluded, use $`m=t_n-1`$ throughout.
