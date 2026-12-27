# A restriction on the exponents of univalent Taylor series

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the answer

Erdős, Herzog and Piranian constructed functions injective on the closed unit disk whose Taylor series converge uniformly but fail to converge absolutely on the unit circle. In their second example the gaps between consecutive exponents tend to infinity. On p. 75, immediately after (2), they ask whether their hypotheses force a restriction on the exponents stronger than divergence of the sum of their reciprocals. See *Schlicht Taylor series whose convergence on the unit circle is uniform but not absolute*, Pacific J. Math. **1** (1951), 75–82, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=2>.

**Yes.** The exponents must also meet a positive proportion of the dyadic intervals along arbitrarily long initial segments. The sum of the squared moduli of the derivative's Taylor coefficients can grow by at most a fixed factor on each occupied interval. It stays constant on each empty one.

Let $`f(z)=a_0+\sum_{n\ge1}a_nz^n`$ be holomorphic and one-to-one in the open unit disk $`\mathbb D`$. Let $`E`$ be any set of positive integers containing every positive degree with nonzero coefficient. Thus we may use the exponents as listed, even if some coefficients vanish. A constant term plays no role. Write

```math
B_j=(2^j,2^{j+1}]\cap\mathbb Z,\qquad
D(J)=\#\{0\le j\lt J:E\cap B_j\ne\varnothing\},\qquad
d_E=\limsup_{J\to\infty}\frac{D(J)}{J}.
```

Here $`j,J`$ are nonnegative integers and $`D(0)=0`$. For $`J\ge1`$ set

```math
S_J=\sum_{n\in E\cap B_{J-1}}\frac1n,\qquad
R_J=\max_{0\le i\le J}\big\{J-i-16\big(D(J)-D(i)\big)\big\}.
```

The choice $`i=J`$ gives $`R_J\ge0`$. For instance, if an occupied interval immediately follows $`g`$ empty ones, its endpoint index $`J`$ satisfies $`R_J\ge g-15`$.

**Theorem 1.** Put $`K_0=64828`$. If $`\sum_{n\ge1}|a_n|=\infty`$, then

```math
d_E\ \ge\ \frac{1}{\log_2 K_0}\ >\ \frac1{16}.
```

More generally, for $`s\ge0`$,

```math
2s+d_E\log_2 K_0\lt 1
\quad\Longrightarrow\quad
\sum_{n\ge1} n^s|a_n|\lt\infty .
```

If $`\sum_{n\ge1}|a_n|=\infty`$ and $`A=\sum_{n\ge1}n|a_n|^2\lt\infty`$, then also

```math
\sum_{J\ge1} 2^{-R_J} S_J=\infty .
```

This last restriction implies $`\sum_{n\in E}1/n=\infty`$ since all the weights are at most one.

To apply the theorem, uniform convergence on the circle makes the Taylor polynomials uniformly Cauchy on the closed disk by the maximum principle. In particular $`f`$ is bounded. Change of variables on concentric subdisks, followed by integration of the power series and passage to the limit, gives

```math
\pi A=\int_{\mathbb D}|f'(z)|^2\,dx\,dy
=\mathop{\mathrm{area}}(f(\mathbb D))\lt\infty .
```

Absolute convergence at any point of the circle is equivalent to $`\sum_{n\ge1}|a_n|\lt\infty`$. Thus the source hypotheses imply all the necessary conditions above. The original reciprocal condition also follows directly by applying Cauchy–Schwarz to $`\sqrt n\,|a_n|`$ and $`1/\sqrt n`$ on finite subsets of $`E`$.

**Strictness with growing gaps.** Put $`N_k=2^{k^2}`$ and take

```math
E=\{1\}\ \cup
\ \bigcup_{k\ge2}\{N_k+1+kt:t\in\mathbb Z_{\ge0},\ kt\lt N_k\}.
```

The block in $`B_{k^2}`$ contains $`\lceil N_k/k\rceil`$ terms at most $`2N_k`$, so its reciprocal sum is at least $`1/(2k)`$. The gaps are $`k`$ within blocks and at least $`N_{k+1}+1-2N_k`$ between blocks. Yet $`D(J)\le\sqrt J`$. Theorem 1 forces absolute convergence on this set for every univalent function, even after weighting by $`n^s`$ for any $`0\le s\lt1/2`$. This proves that adding the density bound to (2) gives a strictly stronger restriction.

This set actually occurs as the exact positive support of a radius-one series injective on the closed disk. Take

```math
F(z)=z+\sum_{n\in E,\ n>1}n^{-3}z^n .
```

The perturbation has derivative bounded by $`\sum_{n\ge2}n^{-2}\lt\sum_{n\ge2}1/(n(n-1))=1`$. Integration along segments and continuity give injectivity up to the boundary. The coefficients along $`E`$ give radius one by the root test. The series converges absolutely there, as required by the obstruction.

## 2. Growth of the derivative coefficients

Set $`b_m=(m+1)a_{m+1}`$ for $`m\ge0`$ and $`H(N)=\sum_{0\le m\lt N}|b_m|^2`$. We prove, for every integer $`N\ge1`$,

```math
H(2N)\le K_0 H(N).
```

Injectivity implies that $`f'`$ never vanishes. For fixed $`z\in\mathbb D`$ the univalent function

```math
w\longmapsto
\frac{f((z+w)/(1+\bar z w))-f(z)}{(1-|z|^2)f'(z)}
```

has linear coefficient one and quadratic coefficient $`(1-|z|^2)f''(z)/(2f'(z))-\bar z`$. Bieberbach's second-coefficient theorem bounds the latter in modulus by two. See D. Beliaev, *Conformal Maps and Geometry*, the proof and equality case of Theorem 3.2.3 and the derivation of Theorem 3.2.8, <https://people.maths.ox.ac.uk/belyaev/TCC/lecture_notes.pdf#page=38> and <https://people.maths.ox.ac.uk/belyaev/TCC/lecture_notes.pdf#page=40>. Hence

```math
(1-|z|^2)|f''(z)|\le(4+2|z|)|f'(z)|\le 6|f'(z)|.
```

Take $`a=\log 21`$ with the natural logarithm, $`r=e^{-a/N}`$ and $`p=9/a^2`$. On $`|z|=r`$ we have

```math
|zf''(z)|\le\frac{3}{\sinh(a/N)}|f'(z)|
\le \frac{3N}{a}|f'(z)|.
```

The coefficients of $`zf''`$ are $`m b_m`$. Parseval's identity on this interior circle gives

```math
\sum_{m\ge0}\big((m/N)^2-p\big)21^{-2m/N}|b_m|^2\le0 .
```

We have $`p\lt 99/100`$. Indeed $`e\lt2.72`$ by summing through degree five and bounding the remaining series by $`(1/720)/(1-1/7)`$. Thus $`e^{3.02}\le e^3(50/49)\lt21`$, so $`a>3.02`$.

For $`1\le x\le2`$ the logarithm of $`(x^2-p)21^{-2x}`$ is concave, being the sum of $`\log(x-\sqrt p)`$, $`\log(x+\sqrt p)`$ and a linear function. The minimum occurs at an endpoint. In units of $`21^{-4}`$ the endpoint values are $`441(1-p)>3`$ and $`4-p>3`$. In the Parseval sum the weights before $`N`$ are at least $`-1`$ and those from $`2N`$ onward are nonnegative. We conclude that

```math
3\cdot21^{-4}\big(H(2N)-H(N)\big)\le H(N),
\qquad 1+21^4/3=64828 .
```

Write $`H_J=H(2^J)=\sum_{1\le n\le2^J} n^2|a_n|^2`$. The increment $`H_{j+1}-H_j`$ uses exactly the degrees in $`B_j`$. It vanishes when $`E\cap B_j`$ is empty. Iteration gives

```math
H_J\le K_0^{D(J)-D(i)}H_i\qquad(0\le i\le J),
\qquad H_0=|a_1|^2 .
```

For $`0\le s\le1/2`$, Cauchy–Schwarz yields

```math
\sum_{n\in B_j}n^s|a_n|
\le H_{j+1}^{1/2}\left(\sum_{n\in B_j}n^{2s-2}\right)^{1/2}
\le |a_1|K_0^{D(j+1)/2}2^{j(s-1/2)} .
```

The upper limit of the $`j`$th roots of the last bound is $`2^{s-1/2}K_0^{d_E/2}`$. When this is less than one, summing over $`j`$ proves the weighted assertion. Its case $`s=0`$ gives the density bound without any assumption on boundary values.

## 3. The weighted reciprocal sum

Assume $`A\lt\infty`$. Put $`h_i=2^{-i}H_i`$ and $`M_J=\sum_{n\in B_{J-1}}|a_n|`$. Summing by degree gives

```math
\sum_{i\ge0}h_i
=\sum_{n\ge1} n^2|a_n|^2\sum_{i\ge0,\ 2^i\ge n}2^{-i}
\le 2A .
```

Also $`M_J^2\le2h_JS_J`$ by Cauchy–Schwarz, since $`n^{-2}\le2^{1-J}/n`$ on $`B_{J-1}`$.

For each $`J`$ with $`S_J>0`$, choose any maximizing $`i`$ in the definition of $`R_J`$. Put $`m=D(J)-D(i)`$ and $`q=K_0/2^{16}\lt1`$. The estimate from Section 2 gives

```math
2^{R_J}h_J=2^{-i-16m}H_J\le q^m h_i .
```

For fixed $`i`$ the assigned endpoints have distinct nonnegative values of $`m`$. Indeed if $`J_2>J_1`$, the interval $`B_{J_2-1}`$ is occupied and contributes to $`D(J_2)-D(J_1)`$. This explains both the restriction to occupied endpoints and the use of a factor strictly larger than $`K_0`$. Summing the geometric series and applying Cauchy–Schwarz once more gives

```math
\sum_{J:S_J>0}2^{R_J}h_J\le \frac{2A}{1-q},
\qquad
\left(\sum_{J=1}^T M_J\right)^2
\le \frac{4A}{1-q}\sum_{J=1}^T2^{-R_J}S_J .
```

Divergence of the absolute coefficient sum now proves the last part of Theorem 1. In particular, for every fixed $`u>1`$, the intervals with $`R_J\le u\log_2(J+1)`$ must carry divergent reciprocal sum. Those omitted contribute at most $`\sum_{J\ge1}(J+1)^{-u}`$ to the weighted sum, since $`S_J\le1`$.

**A separation at density one.** Start with exponent 1. For each integer $`k\ge4`$ put $`b_k=k^3`$ and $`g_k=\lceil\log_2 k\rceil`$. Leave the $`g_k`$ intervals immediately before $`B_{b_k}`$ empty. In $`B_{b_k}`$, with $`N=2^{b_k}`$, put

```math
N+1+tk,\qquad 0\le t\lt\lfloor N/k\rfloor,\quad t\in\mathbb Z .
```

Put the single degree $`2^j+1`$ in each remaining $`B_j`$. The specified windows are disjoint. Only $`O(J^{2/3})`$ of the first $`J`$ intervals are empty, since $`g_k\le k`$ and at most $`J^{1/3}+1`$ windows meet them. The last degree in each large block is at most $`2N+1-k`$, so gaps tend to infinity even across block boundaries. The singleton contributions are summable. The reciprocal mass of each large block is between $`1/(4k)`$ and $`1/k`$, hence their sum diverges.

Nevertheless $`R_{b_k+1}\ge g_k-15`$. The weighted contribution of each large block is at most $`2^{15}/k^2`$. Thus the local condition excludes this set despite density one and harmonic divergence. In fact it passes every logarithmic cutoff above. To see this, set $`R_0=0`$ and separate the option $`i=j+1`$ in the maximum to get

```math
R_{j+1}=\max\{0,R_j+1-16\,\mathbf1_{\{E\cap B_j\ne\varnothing\}}\}.
```

Each window starts at zero by induction, since at least $`k^2`$ singleton intervals intervene before the next window and each decreases a positive value by up to 15. Hence $`R_{b_k+1}=\max(0,g_k-15)`$, which is eventually below $`u\log_2(b_k+2)`$ for every $`u>1`$.

## 4. Sharpness for weighted absolute convergence

The question on p. 75 is settled by Sections 1 and 2. We now examine the loss in the exponent $`s`$ in the more general convergence estimate. Put

```math
c=\tfrac12\log_2(3/2),\qquad C=\tfrac12\log_2 K_0 .
```

**Theorem 2.** For each $`0\le d\lt1/(2C)`$ there is a holomorphic function in $`\mathbb D`$ extending continuously and injectively to the closed disk whose exact positive support $`E`$ satisfies

```math
\lim_{J\to\infty}\frac{D(J)}{J}=d,\qquad
\sum_{n\in E}\frac1n=\infty ,
\qquad
\sum_{n\ge1}|a_n|\lt\infty,\qquad
\sum_{n\ge1}n^{1/2-cd}|a_n|=\infty .
```

Consecutive gaps in $`E`$ tend to infinity. Thus at density zero Theorem 1 gives convergence up to the exact threshold $`1/2`$, with divergence possible at that endpoint. For positive $`d`$ in the stated range it guarantees convergence below $`1/2-Cd`$, and the examples give divergence at $`1/2-cd`$. These bounds determine the order of the loss as $`d\downarrow0`$. The optimal constant at positive density is undetermined here.

### A trigonometric polynomial

Use normalized measure $`dt/(2\pi)`$ on the circle and $`e_m(t)=e^{imt}`$. Write $`\widehat W(m)`$ for the coefficient of $`e_m`$. Suppose $`N\ge8`$ is a power of two and $`W`$ is a real, even, nonnegative trigonometric polynomial of mean one and degree at most $`N/8`$. We will produce a real, even, nonnegative polynomial $`P`$ of mean one with $`P-W`$ supported on $`N\le |m|\lt2N`$ and

```math
\sum_{N\le m\lt2N}|\widehat P(m)|
\ge c_0\|W\|_2\sqrt{N/\log N}
```

for an absolute constant $`c_0>0`$.

Take independent uniform signs $`\varepsilon_u`$ on $`I=[5N/4,7N/4)\cap\mathbb Z`$ and put $`R=\sum_{u\in I}\varepsilon_u e_u`$. Let $`G`$ be the event $`\|R\|_\infty\le B\sqrt{N\log N}`$, with $`B=8`$. At a fixed point let $`X`$ denote the real or imaginary part of $`R`$. In either case

```math
\mathbb E e^{\lambda X}\le e^{\lambda^2|I|/2},
\qquad
\mathbb P(|X|\ge v)\le 2e^{-v^2/(2|I|)}\quad(v>0)
```

by multiplying $`\cosh x\le e^{x^2/2}`$ and using exponential Markov bounds on both tails. Check both components at $`N^3`$ equidistant points with $`v=B\sqrt{N\log N}/(2\sqrt2)`$. The probability of any failure is at most $`4N^{3-B^2/8}\le1/12`$. The variation from a nearest grid point is at most $`2\pi/N`$ because $`\|R'\|_\infty\le2N^2`$. This is less than half the target bound, so $`\mathbb P(G^c)\le1/12`$.

For each integer $`11N/8\le v\lt13N/8`$ put $`Y_v=\widehat{WR}(v)`$. In

```math
Y_v=\sum_{u\in I}\varepsilon_u\widehat W(v-u)
```

the entire real coefficient vector of $`W`$ occurs, since $`[v-N/8,v+N/8]\cap\mathbb Z\subseteq I`$. With $`V=\|W\|_2`$, independence and Parseval give

```math
\mathbb E Y_v^2=V^2,\qquad
\mathbb E Y_v^4=3V^4-2\sum_m|\widehat W(m)|^4\le3V^4.
```

Hölder's inequality gives $`V^2\le(\mathbb E|Y_v|)^{2/3}(\mathbb E Y_v^4)^{1/3}`$, so $`\mathbb E|Y_v|\ge V/\sqrt3`$. Cauchy–Schwarz bounds the part of this expectation on $`G^c`$ by $`V/\sqrt{12}`$. Summing the remaining expectation over the $`N/4`$ choices of $`v`$ gives one choice of signs in $`G`$ for which $`\sum_v|Y_v|\ge NV/(8\sqrt3)`$.

For these signs take

```math
P=W\left(1+\frac{\mathop{\mathrm{Re}}R}{B\sqrt{N\log N}}\right).
```

The multiplier is even and nonnegative. The frequencies of $`WR`$ lie in $`[9N/8,15N/8)`$ and those of $`W\bar R`$ in its reflection. Both bands miss the old support. In the positive band the new coefficients are those of $`WR`$ divided by $`2B\sqrt{N\log N}`$. This proves the polynomial estimate, including preservation of the mean.

### Choice of scales

For $`\ell\ge1`$ take

```math
j_\ell=
\begin{cases}
(\ell+4)^2 & d=0,
\\ \lceil \ell/d-\sqrt\ell\rceil & d>0.
\end{cases}
```

These indices have natural density $`d`$ by taking the limit of $`\ell/j_\ell`$ and counting between successive indices. Consecutive differences are at least four, since for positive $`d`$ we have $`1/d>\log_2 K_0>15`$. Put $`T_0=0`$, $`T_r=2^{3^r}`$ for $`r\ge1`$, and group the indices by $`T_{r-1}\lt\ell\le T_r`$. In group $`r`$ let $`q_r=2^r`$ and $`N_\ell=2^{j_\ell-r}`$. These are dyadic integers with $`N_\ell\ge8`$ since $`r\le\ell`$, and consecutive scales within a group have ratio at least 16.

In each group form

```math
W_r(t)=\prod_{T_{r-1}\lt\ell\lt T_r}
\left(1+\cos\big((3N_\ell/2)t\big)\right).
```

Just before the factor at $`N_\ell`$ the degree is bounded by $`(3/2)N_\ell\sum_{h\ge1}16^{-h}=N_\ell/10`$. Multiplication adds two disjoint translates of the old coefficient vector, each multiplied by $`1/2`$, in $`N_\ell\le |m|\lt2N_\ell`$. They miss the old frequencies. The mean stays one, and the squared norm is multiplied by $`1+2(1/2)^2=3/2`$. In particular

```math
\deg W_r\le N_{T_r}/10,\qquad
\|W_r\|_2=2^{c(T_r-T_{r-1}-1)}.
```

Apply the polynomial estimate at the last scale $`N_{T_r}`$ to $`W_r`$, obtaining $`P_r`$.

### The derivative and its primitive

Set

```math
g_0(z)=1+\sum_{r\ge1}2^{-r-1}
\sum_{m>0}\widehat P_r(m)z^{q_rm}.
```

The positive frequencies lie in the disjoint sets whose union is

```math
S=\bigcup_{r\ge1}\ \bigcup_{T_{r-1}\lt\ell\le T_r}
\{h\in\mathbb Z:2^{j_\ell}\le h\lt2^{j_\ell+1},\ q_r\mid h\}.
```

As $`P_r`$ is nonnegative of mean one, $`|\widehat P_r(m)|\le1`$. Disjointness therefore gives absolute convergence locally uniformly in the disk. On the circle the inner polynomial has real part $`(P_r(q_rt)-1)/2\ge-1/2`$. The minimum principle and $`\sum_{r\ge1}2^{-r-1}=1/2`$ give $`\mathop{\mathrm{Re}}g_0\ge3/4`$ in the disk.

For every $`h\in S`$ with zero coefficient in $`g_0`$, add $`2^{-h-3}z^h`$. This changes its value by at most $`1/8`$ in modulus. The resulting $`g`$ satisfies $`\mathop{\mathrm{Re}}g\ge1/2`$. Take the primitive $`f`$ with $`f(0)=0`$. For distinct $`z,w\in\mathbb D`$,

```math
\mathop{\mathrm{Re}}\frac{f(z)-f(w)}{z-w}
=\int_0^1\mathop{\mathrm{Re}}g(w+t(z-w))\,dt\ge1/2 .
```

Thus $`f`$ is univalent, with $`|f(z)-f(w)|\ge|z-w|/2`$. Its exact positive support is $`E=\{1\}\cup\{h+1:h\in S\}`$. The occupied intervals are precisely $`B_{j_\ell}`$, giving density $`d`$. The case $`s=0`$ of Theorem 1 yields absolute convergence, so the distance bound extends by continuity to the closed disk.

Gaps inside each group are at least $`q_r`$, and the gaps between groups tend to infinity by the spacing of the $`j_\ell`$. Each occupied interval contains $`2^{j_\ell}/q_r`$ degrees, contributing at least $`1/(2q_r)`$ to the reciprocal sum. There are $`T_r-T_{r-1}`$ such intervals in group $`r`$, proving divergence.

Finally set $`s=1/2-cd`$, $`T=T_r`$, $`T'=T_{r-1}`$ and $`J=j_T`$. For $`n=h+1\in B_J`$, the coefficient $`na_n`$ is the coefficient of $`z^h`$ in $`g`$, and $`n^{s-1}\ge2^{J(s-1)}/2`$. No nonzero coefficient was altered when filling the support. Since $`N_T=2^{J-r}`$ and $`\log N_T\le J`$, the last interval in each group contributes at least

```math
\begin{aligned}
\sum_{n\in B_J}n^s|a_n|
&\ge c_1\,2^{-r}2^{J(s-1)}2^{c(T-T'-1)}
       \sqrt{2^{J-r}/J}
\\ &=c_1\,2^{c(T-T'-1-dJ)-3r/2}/\sqrt J
\end{aligned}
```

for an absolute $`c_1>0`$. For $`r\ge2`$ we have $`T'=T^{1/3}`$. If $`d=0`$ then $`J=(T+4)^2`$ and $`r+\log J=o(T)`$. If $`d>0`$ then $`T-dJ=d\sqrt T+O(1)`$ and $`T'+r+\log J=o(\sqrt T)`$. In both cases the lower bound tends to infinity. This proves Theorem 2.
