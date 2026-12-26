# Fixed points in short windows and the sharp Salem threshold

For an integral toral automorphism of dimension $`n`$ with no root-of-unity eigenvalues, a time with fixed-point count of logarithm within $`O(n(1+h))`$ of $`sh`$ occurs in every $`4n`$ consecutive positive times. Here $`s`$ is the time and $`h`$ is the logarithmic Mahler measure. For a fixed Salem automorphism of degree $`2d`$, exactly $`d`$ prescribed distinct offsets suffice for a positive lower bound on the largest normalized count over every translate. Every smaller menu of offsets admits arbitrarily late translates on which all normalized counts tend to zero.

## A degree-uniform short window

For every monic integral polynomial $`P`$ of degree $`n`$ without roots of unity and with $`h=\log M(P)>0`$, write $`R_s=|\mathrm{Res}(P,X^s-1)|`$. There is an absolute $`C`$ such that in **every** interval of $`W\ge4n`$ consecutive positive integers, at least $`W/2`$ of its times satisfy
```math
                 sh-Cn(1+h)\ \le\ \log R_s\ \le\ sh+n\log 2 .           \tag{7}
```
The bound is independent of the starting time. In particular, for all positive integers $`L`$ and the alternating exterior trace above,
```math
 \max_{1\le s\le L}\log R_s=Lh+O(n(1+h)),\qquad
 \log\Delta_s(L)=Lh+O(n(1+h)).                                        \tag{8}
```
Here $`A`$ can be the companion matrix of $`P`$, and $`\Delta_s(L)`$ is the minimum number of roots of unity, counted with multiplicity and in complete Galois orbits, whose power sums cancel $`\det(I-A^j)`$ at $`j=1,\ldots,L`$. [Integral construction and finite cost bound](the-degree-cost-of-cyclotomic-trace-cancellation.md#recovering-the-full-mahler-measure-through-exterior-powers).

All implied constants are absolute, including when the degree and the polynomial vary.

For each root write $`w_i=\alpha_i`$ when $`|\alpha_i|\le1`$ and $`w_i=1/\overline{\alpha_i}`$ otherwise. Put $`E_j=\sum_i\log^-|1-w_i^j|`$, with $`\log^-x=\max(0,-\log x)`$. Then $`\log R_j=jh+\sum_i\log|1-w_i^j|`$. Since $`R_j`$ is a nonzero integer and each positive logarithm in that sum is at most $`\log 2`$, for **every** $`j\ge1`$ we have
```math
                            E_j\le jh+n\log 2.
```
The proof of (7) needs this inequality only for $`j<8n`$.

Now fix any interval $`J`$ of $`W`$ times. For each $`i`$ choose $`t_i\in J`$ minimizing $`|1-w_i^{t_i}|`$. For $`s\in J`$ with $`s\ne t_i`$,
```math
 |1-w_i^{|s-t_i|}|\le |1-w_i^s|+|1-w_i^{t_i}|\le 2|1-w_i^s|.
```
The first inequality follows from $`1-w^{u-v}=(1-w^u)-w^{u-v}(1-w^v)`$ for $`u>v`$ and $`|w|\le1`$. Discard the at most $`n`$ chosen times. For each root each positive time difference occurs at most twice, so
```math
 \sum_{s\in J\setminus\{t_1,\ldots,t_n\}} E_s
       \le W n\log2+2\sum_{j=1}^{W-1} E_j
       \le W(3n\log2+Wh).
```
On a block of length $`4n\le W<8n`$, at most $`W/4`$ additional times have loss greater than $`4(3n\log2+8nh)`$. At least half the block therefore satisfies (7). Every interval of length $`W\ge4n`$ partitions into such blocks by taking blocks of length $`4n`$ and adding the remainder to the last. This proves (7) using only integrality at the short lags. In a reciprocal polynomial the reflected roots in inverse or conjugate pairs have identical losses, so one minimizing time suffices per pair. For comparison, the [dyadic mean estimate](degree-uniform-average-of-cyclic-resultants.md#explicit-loss-density-of-periods-and-an-unconditional-horizon) also counts exceptionally small resultants in its average.

Take $`W=4n`$ at the end of $`[1,L]`$ to obtain the first estimate in (8) for $`L\ge4n`$. For smaller $`L`$ its lower bound follows from $`R_j\ge1`$. For the second estimate, $`\Delta_s(L)\ge\max R_j`$ gives the lower bound. For the upper bound use $`|s_j|=R_j\le 2^n e^{jh}`$ in the Euler construction. Terms with $`j\le L/2`$ cost at most $`2^n O(L^3)e^{Lh/2}`$. Above $`L/2`$ the main terms cost at most $`2^n e^{Lh}/(1-e^{-h})`$; the proper-divisor terms again cost at most $`2^n O(L^3)e^{Lh/2}`$. Since $`L^3e^{-Lh/2}\le C h^{-3}`$, the total is at most $`C2^n(1+h^{-1})^3e^{Lh}`$. Dobrowolski's bound on one positive-measure factor gives $`\log^+(1/h)=O(n)`$ uniformly, finishing (8).

There is a primitive-orbit consequence for a toral automorphism. In every such interval consisting of times with $`sh\ge C_2 n(1+h)`$, at least half of the times have at least $`e^{sh-Cn(1+h)}/(2s)`$ distinct orbits of least period exactly $`s`$, for a sufficiently large absolute $`C_2`$. Indeed the union of points of proper divisor periods has size at most $`s2^n e^{sh/2}`$. Here $`\log s=\log(sh)+\log(1/h)\le sh/4+O(n)`$, so the proper-period bound is at most $`R_s/2`$ at every time selected in (7). Dividing the remaining count by $`s`$ proves the assertion. These uniform windows control the delay once the threshold $`sh\gg n(1+h)`$ is reached. Even when $`0<h\le1`$, the threshold still involves the unknown factor $`1/h`$.

## Twisted targets and arithmetic progressions

The estimate survives a twist of the target. Choose independently any complex $`u_i`$ of modulus one. In a window of $`W\ge4n`$ terms of any arithmetic progression of positive times with step $`b\ge1`$, at least half the times satisfy
```math
 \sum_i \log |1-u_i w_i^s|\ \ge\ - C n(1+bh).
 \tag{9}
```
Here a zero factor contributes minus infinity. In each block choose $`t_i`$ minimizing the **twisted** deficit. The identity becomes
```math
 1-w_i^{u-v}=(1-u_i w_i^u)-w_i^{u-v}(1-u_i w_i^v).
```
All lags are now positive multiples of $`b`$, whose **untwisted** losses satisfy $`E_{bj}\le bjh+n\log2`$. A twisted zero is necessarily removed, since two different zeros for any one root would give a root-of-unity eigenvalue. The same counting proof works, including the case where a single removed time serves several roots.

For any prescribed $`\xi`$ on the unit circle, take $`u_i=\bar\xi`$. This proves $`\log|\mathrm{Res}(P,X^s-\xi)|\ge sh-C n(1+bh)`$ on at least half the window, uniformly even for transcendental $`\xi`$. Independent phases likewise bound $`|\det(A^s-U)|`$ for a commuting unitary $`U`$, by simultaneous triangularization. Without commutation, even an integral orthogonal target can destroy this determinant for all times. For example let $`A=\left(\begin{smallmatrix}0&-1\\1&3\end{smallmatrix}\right)`$ and let $`U`$ interchange the two standard coordinate vectors. Then $`UAU=A^{-1}`$, and $`UA^s`$ is an involution of determinant minus one. It has eigenvalue one, hence $`\det(A^s-U)=0`$ for every $`s`$.

For a fixed automorphism the pointwise asymptotic as $`s\to\infty`$ is classical. Baker-type estimates also give pointwise polynomial losses with constants that depend on the eigenvalues. Here the lower bound holds with an absolute additive error on a positive proportion of every window, independently of its location. [Lind, §4](https://doi.org/10.1017/S0143385700009573). [Jaidee, Stevens and Ward, §2](https://arxiv.org/abs/0801.2082).

## Exactly how many offsets a Salem automorphism needs

Fix a Salem number $`\lambda`$ of degree $`n=2d`$, write $`h=\log\lambda`$, and take one conjugate $`\beta_i`$ from each of the $`d-1`$ nonreal reciprocal pairs on the unit circle. For $`s>0`$ the normalized count is
```math
 R_s e^{-sh}=(1-e^{-sh})^2\prod_{i=1}^{d-1}|1-\beta_i^s|^2.
 \tag{10}
```
For every set $`F`$ of $`d`$ distinct integer offsets,
```math
 \inf_{N:\,N+\min F\ge1}\ \max_{a\in F} R_{N+a}e^{-(N+a)h}>0.
 \tag{11}
```
For every nonempty set $`F`$ of at most $`d-1`$ distinct offsets, the infimum in (11) is zero and can be approached at arbitrarily large $`N`$.

Indeed, on the compact torus of possible coordinates $`z_i`$ consider the maximum over $`a\in F`$ of the product $`\prod_i|1-z_i\beta_i^a|^2`$. For each $`i`$ at most one offset can give a zero in that factor since $`\beta_i`$ is not a root of unity. With $`d`$ offsets there is always one product with no zero. The continuous maximum has a positive minimum on the torus; the remaining radial factor in (10) is at least $`(1-e^{-h})^2`$.

Conversely the $`\beta_i`$ are multiplicatively independent even modulo roots of unity. In a proposed relation send one chosen $`\beta_i`$ by a Galois automorphism to $`\lambda`$. Its inverse is the unique preimage partner of $`\lambda^{-1}`$, so every other chosen $`\beta_j`$ still has image of modulus one. Taking absolute values forces the exponent of $`\beta_i`$ to vanish. Apply this to every $`i`$. By Kronecker's theorem the points $`(\beta_i^N)_i`$ visit every neighborhood in the full torus for arbitrarily large positive $`N`$. Assign distinct coordinates to the at most $`d-1`$ offsets and let $`\beta_i^N`$ approach $`\beta_i^{-a}`$ on each assigned coordinate. At each chosen time one factor of (10) tends to zero and all other factors stay bounded. This proves sharpness for the actual untwisted counts.

For **consecutive** offsets the change in quantitative loss at this threshold is explicit. Given a block of length $`W`$ with $`d\le W\le 4n`$, discard one worst time for each compact pair, at most $`d-1`$ times. As in (7) the sum of the compact losses at the remaining times is at most $`W(3n\log2+Wh)`$, counting both conjugates in each pair and using the bound for all roots on the lags. Thus at some time the compact loss is at most this quantity divided by $`W-d+1`$. The two radial roots contribute at most $`2\log^-(1-e^{-h})=O(n(1+h))`$, even at the earliest time, by integrality at $`j=1`$. At the exact threshold $`W=d`$ the loss is $`O(n^2(1+h))`$. For every fixed $`\eta>0`$, when $`W\ge(1+\eta)d`$ a positive fraction depending only on $`\eta`$ has loss $`O_\eta(n(1+h))`$. For $`W>4n`$ the same conclusion follows from (7). The constants in (11) for arbitrary spacings can depend on the selected offsets. These bounds leave open a field-independent positive lower bound for $`h`$.

## The cost of capturing exponentially large normalized counts

Write $`k=d-1`$ for the number of compact pairs. Fix $`0<\gamma<\log 4`$. For this particular Salem polynomial let $`N_\lambda(\gamma)`$ be the smallest cardinality of a finite set of integer offsets $`F`$ for which
```math
       \liminf_{n_0\to\infty}\max_{a\in F}R_{n_0+a}e^{-(n_0+a)h}
                            \ \ge\ e^{\gamma k}.
```
Along **any** sequence of Salem polynomials with $`k\to\infty`$,
```math
 \frac{\log N_\lambda(\gamma)}{k}\longrightarrow
 I(\gamma)=\sup_{t\ge0}\left\{t\gamma-
      \log\frac{\Gamma(1+2t)}{\Gamma(1+t)^2}\right\}>0.                \tag{12}
```
The same $`I(\gamma)`$ describes the natural time density of events $`R_s e^{-sh}\ge e^{\gamma k}`$, whose logarithm divided by $`k`$ tends to $`-I(\gamma)`$. Offsets may be irregular and chosen with full knowledge of the particular polynomial. No upper bound on their magnitudes is used.

Put $`G(z)=\prod_{i=1}^k|1-z_i|^2`$ on the compact torus and $`B_\gamma=\{G\ge e^{\gamma k}\}`$. Its boundary has Haar measure zero since each fixed positive level has at most two solutions in the first coordinate when the others are fixed. The rotation by $`\beta=(\beta_i)_i`$ is equidistributed, and the radial factor of (10) tends to one. Thus the natural density in question is precisely $`p_k(\gamma)=\mathop{\mathrm{Haar}}(B_\gamma)`$. For any finite $`F`$ the liminf in its definition is exactly $`\min_z\max_{a\in F}G(z\beta^a)`$, by continuity and density of every tail of the orbit. It follows that $`|F|p_k(\gamma)\ge1`$.

Under Haar measure the logarithm of $`G`$ is a sum of $`k`$ independent copies of $`X=\log|1-e^{i\theta}|^2`$ with $`\theta`$ uniform. Its mean is zero by the integral of $`\log|1-e^{i\theta}|`$. By the beta integral and the duplication formula its moment generating function is $`m(t)=\Gamma(1+2t)/\Gamma(1+t)^2`$ for $`t>-1/2`$. The log of this function is strictly convex with derivative ranging from zero to $`\log4`$ for positive $`t`$, by nonconstancy and the upper endpoint of the support. Exponential Markov gives the upper probability bound with rate (12). For the reverse bound, tilt the one-coordinate distribution by $`e^{tX}/m(t)`$ so its mean is $`\gamma+\varepsilon<\log4`$. By the law of large numbers its product measure puts probability tending to one on means in $`[\gamma,\gamma+2\varepsilon]`$. Undoing the tilt there, then letting $`\varepsilon\downarrow0`$, gives $`\log p_k(\gamma)=-kI(\gamma)+o(k)`$ and also continuity of $`I`$ on this interval.

In fact the density satisfies $`p_k(\gamma)\asymp_\gamma k^{-1/2}e^{-kI(\gamma)}`$. Tilt at the unique $`t>0`$ for which $`(\log m)'(t)=\gamma`$. Under this law the variance is positive and the absolute third moment finite. For $`Y=\sum X_i-k\gamma`$, the Berry–Esseen inequality gives probability $`O_\gamma(k^{-1/2})`$ to each unit interval. For a sufficiently long fixed interval $`[0,C_\gamma]`$ it gives probability $`\gg_\gamma k^{-1/2}`$, since the central Gaussian interval exceeds the two distribution-function errors. Undoing the tilt multiplies probabilities on $`Y\ge0`$ by $`e^{-kI(\gamma)}e^{-tY}`$. Sum over successive unit intervals for the upper bound, and retain the indicated central interval for the lower bound. [Berry's normal approximation theorem](https://doi.org/10.1090/S0002-9947-1941-0003498-3).

For the covering upper bound center each angle at $`\pi`$. The logarithmic target becomes the convex body
```math
 K=\left\{x\in(-\pi,\pi)^k:\ \sum_i\log(4\cos^2(x_i/2))\ge k\gamma\right\}.
```
Indeed the summands are strictly concave. The body is compact in the open cube, centrally symmetric, and contains $`[-a_\gamma,a_\gamma]^k`$ with $`a_\gamma=2\arccos(e^{\gamma/2}/2)>0`$. For $`k\ge2`$, $`(1-1/k)K`$ has Haar measure at least $`p_k(\gamma)/4`$. Take a torus grid of mesh $`a_\gamma/(4k)`$ in each angle. Its logarithmic cardinality is $`O_\gamma(k\log(2k))`$. The probability a point remains uncovered after $`m`$ independent uniform translates of the shrunken body is at most $`(1-p_k(\gamma)/4)^m`$. The union bound therefore supplies translates covering the grid with $`m=O_\gamma(k\log(2k)/p_k(\gamma))`$. Approximate each translating phase, including the shift of origin by $`\pi`$, by a distinct positive integer iterate of the dense rotation. The grid error and the orbit approximation error can together be taken smaller than $`a_\gamma/k`$ in each angle. Their sum belongs to $`K/k`$, and $`(1-1/k)K+K/k=K`$. Thus the actual iterates cover the whole torus at the original threshold, with
```math
 p_k(\gamma)^{-1}\ \le\ N_\lambda(\gamma)
       \ \le\ C_\gamma k\log(2k)\,p_k(\gamma)^{-1}.
```
Increasing the constant covers $`k=1`$ as well, by compactness and the nonempty interior of the target. This proves (12) with constants independent of the polynomial.

There are direct finite-dimensional controls on the size of the effect. For target $`2^k`$, Markov at $`t=1/2`$ gives $`|F|\ge(\pi/(2\sqrt2))^k`$. In the other direction, for any $`\varepsilon>0`$ there is one stride $`b`$ for which the $`2^k`$ offsets $`0,b,\ldots,(2^k-1)b`$ attain at least $`(1-\varepsilon)2^k`$ uniformly in the limiting compact phases. Let $`\zeta`$ be primitive of order $`2^k`$ and approximate $`\beta_i^b`$ simultaneously by $`\zeta^{2^{i-1}}`$. For this ideal grid, expansion of $`\prod_i(1-z_i Z^{2^{i-1}})`$ gives one unit-modulus coefficient at each exponent $`0,\ldots,2^k-1`$. Discrete Parseval gives average squared modulus exactly $`2^k`$, uniformly in $`z`$. Compactness and continuity absorb the approximation. Likewise $`d=k+1`$ offsets at a suitably chosen stride already guarantee compact maximum at least $`2-\varepsilon`$: approximate all $`\beta_i^b`$ by the same primitive $`d`$th root. The constant and leading coefficients of $`\prod_i(1-z_i Z)`$ both have absolute value one, so its grid average squared modulus is at least two.

The offsets can also be bounded in magnitude at the cost of a much longer interval. Fix an integer $`v\ge1`$ and put $`B_v=\binom{2v}{v}`$. In every block of
```math
 L\ \ge\ 4(4^v/B_v)^k(1+\lambda^v)^{(2v+1)^d-1}
```
consecutive times, some compact product is at least $`(B_v^k/2)^{1/v}`$, uniformly over the starting phases. Indeed $`G^v`$ is a trigonometric polynomial with constant coefficient $`B_v^k`$ and sum of absolute coefficients $`4^{vk}`$. Each nonconstant Fourier mode on the orbit has frequency $`\omega=\prod_i\beta_i^{u_i}`$ with $`|u_i|\le v`$. It differs from one by multiplicative independence. Galois acts by signed permutations of the $`d`$ reciprocal pairs, so the orbit of this product has at most $`(2v+1)^d`$ elements. Each conjugate has magnitude at most $`\lambda^v`$ since only one pair is off the unit circle. The algebraic unit $`\omega`$ has $`|1-\omega|\ge(1+\lambda^v)^{1-(2v+1)^d}`$ by its nonzero algebraic norm. The average of its powers over the block is at most $`2/(L|1-\omega|)`$ in absolute value. Summing all nonconstant modes gives an error at most $`B_v^k/2`$, as claimed. Because $`B_v^{1/v}\to4`$, a fixed $`v`$ works for any chosen $`\gamma<\log4`$ and sufficiently large $`k`$. This explicit upper horizon is doubly exponential in degree at bounded $`\lambda`$. At least exponentially many times are needed for any interval that must work at all translates, by (12).

Consequently exponential mass is present along each Salem rotation, and every subexponential set of offsets misses an exponential normalized target on some arbitrarily late translates as the dimension increases. This is a statement about translating the time window on the torus. The bounds leave open how early a large **unnormalized** count must occur from the arithmetically specified starting time zero, and do not evaluate periods averaged over a geometric genus.
