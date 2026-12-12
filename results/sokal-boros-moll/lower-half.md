# Positivity below the midpoint for Boros–Moll determinants

**Partial theorem, 12 December 2026.** For each fixed $`\epsilon\gt0`$, all sufficiently large $N$ have the following property. For every pair of strictly increasing lists $I,J$ of $m$ nonnegative integers of total sum $N$,

```math
 [y^k]D(1+y)\gt0
 \quad\text{for }0\le k\le(1/2-\epsilon)N,
 \qquad D(x)=\det[B_{i+j}(x)]_{i\in I,j\in J}.
```

The normalization is [Sokal's P1.6](README.md#full-target-and-sources). Combining this with the [upper-half theorem](upper-half.md) gives strict positivity outside any fixed relative neighborhood of the midpoint. Equivalently, along any sequence of nonpositive coefficients with degrees tending to infinity we would have $`k/N\to1/2`$. This leaves the transition and the possibility of finite exceptions open.

We use the [three weighted Vandermonde lemmas](weighted-comparison.md). The first two allow a shorter estimate than arclength for a complex integration path with a bend. The third controls the curvature when an interior singularity of the moment density moves. The individual terms in the integral can have different phase slopes, so we shift their coefficient contours separately.

## Normalized moments and a real comparison

Put $`B=4x`$ and $`C=16/(4-x)`$. As in [the transform calculation](upper-half.md#the-alternants-and-the-moment-paths), the moments $`B_n(x)`$ are those of the jump of

```math
 S_x(z)=\frac1{z\sqrt{1-B/z}\sqrt{1-2/x+(2/x)\sqrt{1-B/z}}}
```

along a cut joining $0,B,C$, with both roots normalized at infinity. Let $`P=\Delta^2 s_\lambda s_\mu=\sum_b c_b P_b`$ be the product of the two alternants from $I,J$, where $\Delta$ is the Vandermonde, the two $s$ factors are Schur polynomials, $`c_b\ge0`$ and $`P_b(u)=\Delta(u)^2\prod_i u_i^{b_i}`$. All the $P_b$ have degree $N$. Denote their maxima on the real unit cube by $M_b$.

For $`x=1+r`$, $`0\lt r\lt1`$, set

```math
 d=(1-r)/2,\qquad p=B/C=1-d^2,\qquad q=d^2.
```

The cut is the interval $[0,C]$. In the variable $`u=z/C`$ its probability density is

```math
 w_r(u)=
 \begin{cases}
 \displaystyle\frac{\sqrt{1-d}}{\pi\sqrt{2p}\sqrt{u(1-u)}
               \sqrt{d+\sqrt{p(1-u)/u}}}, &0\lt u\lt p,\\[6pt]
 \displaystyle\frac{\sqrt{1-d}\sqrt{d+\sqrt{1-p/u}}}
              {\pi\sqrt p\sqrt{(u-p)(1-u)}}, &p\lt u\lt1 .
 \end{cases}
 \tag{1}
```

Indeed, above $p$ the inner root is $`a=\sqrt{1-p/u}`$ and $`d^2-a^2=p(1-u)/u`$. Below $p$ the inner root has values $`\pm i b`$ with $`b=\sqrt{p/u-1}`$. Use $`d^2+b^2=p(1-u)/u`$ when taking the real part of $`(-d+i b)^{-1/2}`$. These give (1) from the boundary values. In particular $w_r$ is bounded below by a positive constant uniformly for $r$ in any compact subinterval of $(0,1)$.

Expansion of the determinants gives

```math
 D(1+r)=\frac{C^N}{m!}\sum_b c_b\int P_b(u)\prod_i w_r(u_i)\,du_i.
 \tag{2}
```

On such compact subintervals we have the uniform comparison

```math
 M_b e^{-O(m\log(N+2))}
 \le \int P_b\prod_i w_r(u_i)\,du_i \le M_b .
 \tag{3}
```

For the lower bound, in each variable use that a nonnegative polynomial of degree at most $N$ has supremum at most $`(N+1)^2`$ times its uniform average on the interval. This follows by expansion in Legendre polynomials. Since $`m(m-1)\le N`$, this cost is $`e^{o(N)}`$.

## The part of the coefficient circle away from zero angle

Write $`y=r e^{i\theta}`$ and now let $`x=1+y`$, so $B,C$ vary with $\theta$. For $r$ in a compact subinterval of $(0,1)$ and fixed $`\eta\gt0`$ we show that

```math
 \frac{|D(1+y)|}{D(1+r)}\le e^{-c_\eta N}
 \qquad(\eta\le|\theta|\le\pi)
 \tag{4}
```

for all sufficiently large $N$, with $`c_\eta\gt0`$.

Take as unit the member $U$ of $`\{B,C\}`$ of greater modulus, breaking ties arbitrarily, and write $w$ for the other divided by $U$. Use the tree from [Lemma 2](weighted-comparison.md#a-path-through-a-prescribed-complex-point) scaled by $U$. On its complement in the sphere the roots in $S_x$ are analytic, since the complement is simply connected and the possible finite branch points are on the tree. The jumps on its arcs give the moments by deformation of a circle about infinity. The variation of this complex measure is bounded uniformly. Indeed the three points are separated by positive constants, by $`B-C=-4(x-2)^2/(4-x)`$ and the restrictions on $r$. The [bound (4) on the transform](upper-half.md#the-alternants-and-the-moment-paths) gives at worst inverse square root singularities at these points. Each of the two coordinates of the added arc before rotation is monotone, as seen from the hyperbolic sine and cosine parametrization in Lemma 2. Thus the length inside any disk of radius $s$ is $O(s)$, uniformly. This also justifies dropping small circles about vertices of the tree. At a collinear configuration one uses the single interval.

By Lemma 2, homogeneity and expansion as in (2),

```math
 |D(1+y)|\le
 \frac{e^{o(N)}}{m!}\left(\frac{|B|+|C|+|B-C|}{2}\right)^N
 \sum_b c_b M_b .
 \tag{5}
```

The uniformity also holds when approaching the real interval in the normalized picture. In the proof of Lemma 2 the exterior preimages then approach the unit circle, the added arcs shrink and the limiting set is the interval. Equivalently, apply that proof along any convergent subsequence of the parameters.

To compare the length parameter of (5) with $`16/(3-r)`$, write $`v=|1-y|^2`$, $`X=|1+y|`$, $`Y=|3-y|`$. After division by four, the parameter is

```math
 \frac12\left(X+\frac{4+v}{Y}\right),\qquad
 X^2=2+2r^2-v,\qquad Y^2=6-2r^2+3v.
```

It is strictly decreasing in $v$. Twice its derivative is $`-1/(2X)+1/Y-3(4+v)/(2Y^3)`$, strictly negative because $`Y\ge X`$ and $`Y^2\lt3(4+v)`$. At zero angle the original parameter equals $`16/(3-r)`$. Compactness and (3) now give (4).

## The integral near the positive point

For $`0\lt k/N\lt1/2`$ choose $r$ by

```math
 \frac{k}{N}=\frac r{3-r}.
 \tag{6}
```

By the [earlier lower-layer theorem](lower-layers.md) we need only consider $`1/10000\le k/N\le1/2-\epsilon`$. Hence $r$ is in a compact subinterval of $(0,1)$. In this section $p,q$ always refer to the real base point $r$. Write $`C(y)=16/(3-y)`$ and $`p(y)=1-(1-y)^2/4`$.

On the real cube use the probability on $(b,u)$ proportional to $`c_b P_b(u)\prod_i w_r(u_i)\,du_i`$. For complex $s$ near zero set

```math
 y=r e^s,\qquad
 T_s(u)=u+(p(y)-p) f_p(u),
 \qquad f_p(u)=
 \begin{cases}
 u/p & (u\le p),
 \\ (1-u)/q & (u\ge p).
 \end{cases}
```

For real $s$ this linearly transports each subinterval onto the corresponding subinterval with break at $`p(y)`$. Define $`W_s(u)=w_y(T_s(u))T_s'(u)/w_r(u)`$ using the two branches of (1), where the prime on $T_s$ denotes the derivative in $u$. Then

```math
 e^{-ks}\frac{D(1+r e^s)}{D(1+r)}=\mathbb E e^{F(s)},
 \qquad
 F(s)= -ks+N\log\frac{C(y)}{C(r)}
        +\log\frac{P_b(T_s(u))}{P_b(u)}+\sum_i\log W_s(u_i).
 \tag{7}
```

Here $F$ depends on $(b,u)$ and all logarithms start at zero. The expression holds almost surely, with distinct coordinates in the open subintervals.

We spell out the uniform analyticity used in (7). On the first subinterval $`T_s(u)=u p(y)/p`$ and on the second $`1-T_s(u)=(1-u)(1-p(y))/q`$. In (1) the powers of the distances to the endpoints of each subinterval thus cancel in the ratio. On the first one, factor $`u^{-1/4}`$ out of the density before taking the ratio. On the second one $`\sqrt{1-p(y)/T_s(u)}`$ is $`\sqrt{u-p}`$ times an analytic nonvanishing factor. All remaining expressions extend continuously to the two closed subintervals separately and are positive at the real base point. Compactness gives a common complex neighborhood where $`\log W_s`$ is analytic and uniformly bounded. The polynomial ratio is a product of $N$ factors of the form $`1+(p(y)-p)d_f(u_i,u_j)`$ or $`1+(p(y)-p) f_p(u_i)/u_i`$, where $`d_f`$ is the divided difference of $f_p$. The multipliers of $`p(y)-p`$ are uniformly bounded. Thus $F$ is analytic and $`O(N)`$ on a fixed disk, with the same bound for its first three derivatives on a smaller disk. The real-variable identity extends there by analyticity.

### Curvature of the individual terms

For any sequence of configurations with $`P_b(u)\ge M_b e^{-o(N)}`$, [Lemma 3](weighted-comparison.md#a-bound-for-a-moving-interior-point) gives

```math
 F'(0)=o(N),\qquad
 \frac{F''(0)}N\ge
 \frac{3r}{(3-r)^2}
 -\left(1-\frac4{\pi^2}\right)\frac{4r^2}{(1+r)(3-r)}
 -o(1).
 \tag{8}
```

Indeed the linear terms from $C$ and $k$ cancel by (6). The derivative of $`p(r e^s)`$ at zero is $`r(1-r)/2`$. The second derivative of the log polynomial ratio is the second derivative of the break times $`S_f`$ minus the square of the first derivative times $`Q_f`$, in the notation of that lemma. The weight terms cost $O(m)$ and $`pq=(1+r)(3-r)(1-r)^2/16`$. This proves (8).

The main lower bound in (8) is strictly positive. The ratio of its first term to $`4r^2/((1+r)(3-r))`$ is $`3(1+r)/(4r(3-r))\ge3/4`$ for $`0\lt r\le1`$, and $`1-4/\pi^2\lt3/4`$.

### Moving the individual contours

We give the details because a bound $`F'(0)=o(N)`$ alone need not make the phase negligible on the scale $`N^{-1/2}`$.

There are constants $`a,c,\gamma\gt0`$ such that for all sufficiently large $N$, on the good configurations $`P_b(u)\ge M_b e^{-\gamma N}`$, we have $`F''(t)\ge cN`$ on the real interval $`[-2a,2a]`$ and $`|F'(0)|\le caN/2`$. To choose them, take $c$ smaller than half the uniform positive bound in (8), then choose $a$ small using the uniform third-derivative estimate. The estimates at zero hold for some fixed small $\gamma$ by contradiction, since failure for arbitrarily small $\gamma$ and arbitrarily large $N$ would contradict (8) along a sequence. There is a real $`s_*\in[-a,a]`$ with $`F'(s_*)=0`$. On the intervening real segment $`F(t)\le F(0)=0`$. On sequences of near maximizers as in (8), $`s_*=o(1)`$ and $`F(s_*)=-o(N)`$.

Choose a fixed $`\eta\gt0`$ small enough for the analytic estimates and the following bounds. For $`|t|\le a`$, $`|\theta|\le\eta`$ on good configurations,

```math
 \Re F(t+i\theta)\le F(t)-cN\theta^2/4
```

by Taylor's theorem. For every configuration, $`\Re F(i\theta)\le C_1N\theta^2`$ since $`F'(0)`$ is real. Require also $`C_1\eta^2\lt\gamma/2`$. By (3) the probability of the bad configurations is at most $`e^{-\gamma N+o(N)}`$, so their contribution to the integral over this arc is exponentially small.

For each good configuration integrate $`e^{F(s)}ds/i`$ from $`-i\eta`$ to $`i\eta`$. Move the vertical segment to real part $`s_*`$, adding horizontal end segments. The latter cost $`O(e^{-cN\eta^2/4})`$. The integral on the new vertical segment is

```math
 e^{F(s_*)}\sqrt{\frac{2\pi}{F''(s_*)}}\,(1+o(1))
```

uniformly. This follows by scaling the imaginary part by $`\sqrt{F''(s_*)}`$, using the uniform third-derivative bound on bounded scaled intervals and the Gaussian bound for their complements. The integral is real by conjugation. Thus the vertical contribution is positive for all good configurations for large $N$. Its average is at least $`e^{-o(N)}`$ because the event $`P_b(u)\ge M_b e^{-N^{3/4}}`$ has probability tending to one by (3), and (8) holds uniformly on that event.

Finally integrate (7) on the imaginary segment and use (4) on the rest of the coefficient circle. The exponentially small errors cannot cancel the positive contribution. By Cauchy's formula $`r^k [y^k]D(1+y)/D(1+r)\gt0`$. This proves the theorem.
