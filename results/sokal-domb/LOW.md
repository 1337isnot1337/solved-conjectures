# The low coefficients of arbitrary Domb minors

**Theorem.** For either sequence of [Sokal's problems P1.4 and P1.5](BULK.md#theorem), consider arbitrary minors of total degree $`N\to\infty`$. Along every sequence with $`k/N\to0`$, the coefficient of $y^k$ in the shifted minor is eventually strictly positive.

This includes fixed $k$ and unbounded sublinear $k$. Together with the [interior theorem](BULK.md), it leaves only $`k/N\to1`$ as a possible limiting ratio for nonpositive coefficients of little Domb. For Domb this combination alone leaves the ratios $1/2$ and 1. The [middle proof](MIDDLE.md) also rules out $1/2$. Finite exceptions remain possible.

We use the notation of [the determinant integral](BULK.md#the-integral) and [the density estimates](DENSITY.md). All constants below may depend on fixed exponents in exponential moment estimates, but are uniform over the minors and all powers in their Schur expansions.

## Concentration near the moving critical values

Set $`M=\sqrt N`$, so $`m\le2M`$ for large $N$. Take $`r\to0`$ with $`M^2r`$ bounded below by a positive constant. For any exponent list $\nu$ in the Schur expansion, use probability on the real cube proportional to

```math
 \prod_{i\lt j}(u_j-u_i)^2 \prod_i u_i^{\nu_i} w_r(u_i)\,du_i .
```

Put $`h_0=Kr`$, with $K$ fixed as in the density estimates, and define

```math
 Y=\sum_i\min(1,h_0/d(u_i)),\qquad
 S=\sum_{\sqrt{u_i}\le h_0}\nu_i
 \quad\text{for Domb},\qquad S=0\quad\text{for little Domb}.
```

Here $`d(u)=|u-p|`$ with $p=1/9$ for little Domb and $`d(u)=\min(|u-p|,\sqrt u)`$ with $p=1/4$ for Domb. Our main estimate for every fixed $B\gt0$ is

```math
 \log\mathbb E\exp\{B(Y+Y^2+S)\}=o(M^2 r). \tag{1}
```

### Conditional polynomial estimates

Given all other coordinates, the density of $u_i$ is $`q_i(t)w_r(t)`$ where $q_i$ is a positive multiple of

```math
 t^{\nu_i}\prod_{j\ne i}(t-u_j)^2,\qquad \int_0^1 q_i w_r=1 .
```

There are constants $C,c\gt0$ such that for small fixed $`h_*`$, centers $`|x-p|\le2h_*`$ and $`0\lt h\le 2h_*`$,

```math
 \max_{|z-x|\le h} |q_i(z)|\le CM e^{CMh},\qquad
 \max_{|z|\le h^2}|q_i(z)|\le CM^2 e^{CMh}. \tag{2}
```

To prove this first take $`\nu_i\le C_*M`$ with $`C_*`$ a sufficiently large constant. The degree is $O(M)$ and the integral on $[0,3/4]$ is bounded by the real density lower bound. The real supremum on this interval is $O(M^2)$ by Legendre expansion, since the Legendre polynomial of degree $j$ on $[-1,1]$ has supremum one and squared integral $2/(2j+1)$. On a fixed interior interval about $p$ the supremum is $O(M)$. Indeed substitute $`t=3(1+\cos\theta)/8`$ and multiply by $`\sin^2\theta`$. The resulting nonnegative trigonometric polynomial has each Fourier coefficient bounded by its mean, which is bounded by a constant times the original integral. Away from the endpoints divide out the sine factor.

A polynomial of degree $D$ bounded by $H$ on an interval has modulus at most $`H|v|^D`$ at a point mapped to $`(v+v^{-1})/2`$ by the affine normalization of the interval to $[-1,1]$, with $`|v|\ge1`$. Apply the maximum principle after dividing by $v^D$ in the exterior disk. In the first disk of (2), using a slightly larger fixed interior real interval, $`\log|v|=O(h)`$. At the endpoint in the second disk the explicit square-root inverse gives the same bound. This proves (2) for this range.

For larger $\nu_i$, use $`q_i(t)=t^{\nu_i} Q(t)`$ on $[1/2,3/4]$. The integral of the nonnegative $Q$ there is $`O(2^{\nu_i})`$, its degree is at most $4M$, and the same argument gives $`|Q|\le C M^2 2^{\nu_i}e^{CM}`$ in the two disks. Take $`h_*`$ so small that throughout those disks $`|z|\le1/3`$. Then for sufficiently large $`C_*`$ we even have $`|q_i|\le e^{-c\nu_i}`$. We also retain the sharper estimate

```math
 |q_i(z)|\le CM^2 e^{CM}(2|z|)^{\nu_i}\qquad (\nu_i\gt C_* M). \tag{3}
```

### Counting nearby coordinates

Let $n(h)$ count the coordinates with $`d(u_i)\le h`$. For every fixed $L\gt0$ and $`0\lt h\le h_*`$ there is $C_L$ such that

```math
 \Pr(n(h)\ge l)\le e^{-L l^2}\quad
 \text{if }l\ge C_L(Mh+\log M). \tag{4}
```

Work first with one interval $`|t-p|\le h`$ or $`0\le t\le h^2`$. If $j\ge1$ specified other points are in it, $q_i$ has $2j$ zeros there with multiplicity. For $`h\le c_0 j/M`$, divide out these factors and use (2) and the maximum principle on the concentric disk of radius $`2c_0 j/M`$ or $`(2c_0 j/M)^2`$, respectively. Choose $c_0$ small enough for all $`j\le2M`$. In the interval this gives

```math
 q_i\le CM^2(CMh/j)^{2j}. \tag{5}
```

In fact the ratio of each linear factor to its lower bound on the outer circle is at most $`C Mh/j`$ or $`C(Mh/j)^2`$, and the exponential in (2) costs only $e^{O(j)}$. For $`h\gt c_0 j/M`$ the same estimate follows by enlarging $C$ since (2) on the real intervals gives $O(M^2)$.

For $l$ specified labels, condition off one at a time while the remaining specified labels are in the interval. Each step gives (5) times the mass of the interval, or the real supremum bound times that mass for $j=0$. This uses the full conditional law each time, bounding a joint event by a constant times the event on the remaining labels. Union over the choices of labels. If $W$ is the $w_r$ mass of the interval, the bound is

```math
 (CM^3 W)^l (CMh/l)^{l(l-1)}. \tag{6}
```

Indeed $`\sum_{j=1}^{l-1} j\log(l/j)=O(l^2)`$ is absorbed in the constant for $l\ge2$. With $W\le1$ this proves (4), considering the two intervals separately with at least half the labels when needed. For the interior interval alone the factor $`M^3`$ in (6) improves to $M^2$ by the first estimate in (2).

### Exponential moments

Use dyadic radii $`h_j=2^j h_0`$ up to the first $`h_J\ge1`$. There are $O(\log M)$ of them. For any prescribed $L$, by (4) and the trivial bound $`n(h)\le 2M`$ for large radii, there is a nonnegative random variable $Z$ such that

```math
 n(h_j)\le C_L(Mh_j+\log M)+Z,\qquad
 \Pr(Z>t)\le e^{-Lt^2}\quad(t\ge0)
```

for all sufficiently large $M$. Take the maximum of the positive excesses and use (4) with a larger exponent, absorbing the union by the squared logarithmic margin. Since $`Y\le 2\sum_{j=0}^J2^{-j}n(h_j)`$, we obtain

```math
 Y\le C'_L(Mr\log(e/r)+\log M)+4Z .
```

If $`M^2r\ge\log^3 M`$, the square of the deterministic part is $`o(M^2 r)`$ since $`r\log^2(e/r)\to0`$. This proves (1) for $Y+Y^2$ in this range, by taking $L$ large relative to $B$.

For smaller $M^2r$ let $`h'=M^{-9/5}`$. The part of the dyadic sum with $`h_j\gt h'`$ is bounded by
$`O_L(Mr\log(e/r)+(h_0/h')(\log M+Z))`$.
Its exponential moments of the linear and quadratic terms tend to one. The remaining contribution is at most $`4 n(h')`$. We show

```math
 \mathbb E\exp(B n(h')^2)\to1 \quad\text{for every fixed }B. \tag{7}
```

In the interval at zero use $`W=O((h')^2\log M)`$. In (6) both $`M^3 W`$ and $Mh'$ tend to zero as negative powers up to logarithms, so the sum of the bounds times $`e^{Bl^2}`$ for $l\ge1$ tends to zero. In the interior interval $`W=O(h'\log M)`$ and (6) with $M^2$ gives the same conclusion for $l\ge2$. Indeed the exponent of $M$ is at most $`l/5-4l(l-1)/5`$ before logarithms and constants.

To handle a single point in the interior, (2) on disks of radius $1/M$ gives $`|q_i'|\le CM^2`$ by Cauchy's estimate. Put $`H=M^{-3/2}`$. For $`|t-p|\le h'`$, average over $`|v-p|\le H`$ and use the lower bound on $w_r$. Then

```math
 q_i(t)\le \frac C H\int_{|v-p|\le H}q_i(v) w_r(v)\,dv+CM^2 H .
```

Take expectations and sum over all labels. The first sum of integrals is at most $`\mathbb E n(H)=O(\log M)`$ by (4), giving an upper bound $`O(M^{3/2}\log M)`$ for the summed densities relative to $w_r$. Multiplying by $W$ gives $o(1)$. This finishes (7), combining the two intervals by Cauchy–Schwarz. Using the same inequality on the two parts of the dyadic sum proves (1) for $Y+Y^2$ in the smaller range.

### Powers at zero

For $S$ we give the details only needed in the Domb case. At $t\le h_0^2$, when $`1\le\nu_i\le C_*M`$, (2) and the zero of order at least $\nu_i$ at the origin give

```math
 q_i(t)\le CM^2 (CMh_0/\nu_i)^{2\nu_i}. \tag{8}
```

Use the circle of radius $`(c_1\nu_i/M)^2`$ for small fixed $c_1$ and divide out the zero, or use the trivial real bound if $`Mh_0\ge c_1\nu_i`$. Larger powers satisfy (3). Let $P_i$ bound the probability of $`u_i\le h_0^2`$ conditional on all other coordinates, by multiplying the corresponding density bound by $`O(h_0^2\log(e/h_0))`$.

When $`M^2r\ge\log^3 M`$, choose $`T=C_B(Mh_0+\log M)`$ with $C_B$ sufficiently large. For $`\nu_i\gt T`$, (8) or (3) gives $`e^{B\nu_i}P_i\le M^{-3}`$ for all sufficiently large $M$. Iterated conditioning, or expansion of the product and the same joint-event bound as before, gives

```math
 \mathbb E\exp\left(B\sum_{\nu_i>T}\nu_i\mathbf{1}_{\sqrt{u_i}\le h_0}\right)
 \le\prod_{\nu_i>T}(1+e^{B\nu_i}P_i)=1+o(1).
```

The remaining sum is bounded by $TY$, and $`T^2=o(M^2r)`$, so use $`2TY\le T^2+Y^2`$. In the smaller range $`Mh_0=O(M^{-1}\log^3 M)`$, and (8) and (3) give $`\sum_{\nu_i\ge1} e^{B\nu_i}P_i=o(1)`$ directly, since even $`M^3 h_0^2\log(e/h_0)=o(1)`$. Thus the product estimate works for all the positive powers. Combining the bounds by Cauchy–Schwarz with larger fixed exponents finishes (1).

## The coefficient integral

The constant coefficient is positive by the support of the walk at equal weights. For $k\ge1$ choose $r$ as in the [interior argument](BULK.md#a-transport-of-small-energy), so

```math
 k=N r C'(r)/C(r),\qquad r\asymp k/N\to0.
```

Use the probability on $(\nu,u)$ in (1) of that proof. This is a mixture of the probabilities just considered, so (1) here holds for the mixture. Write $`a_i=\min(1,Kr/d(u_i))`$. From [the density transport](DENSITY.md) and the two alternants,

```math
 e^{-kz}\frac{A(r e^z)}{A(r)}
 =e^{G(z)}\mathbb E R(z),\qquad
 G(z)=N\log\frac{C(r e^z)}{C(r)}-kz,
```

```math
 R(z)=\prod_i W_z(u_i)
 \prod_i\left(\frac{T_z(u_i)}{u_i}\right)^{\nu_i}
 \prod_{i\lt j}\left(\frac{T_z(u_i)-T_z(u_j)}{u_i-u_j}\right)^2. \tag{9}
```

Uniformly on the fixed neighborhood of the integration segment, each weight differs from one by $O(a_i)$. Each pair ratio differs from one by $`O(a_i a_j)`$. Indeed at least one point must be in the moving region, hence has $a_i=1$ after relabeling. For $`d(u_j)\le2Kr`$ use the bounded derivative. Otherwise the displacement near $p$ divided by the distance is $`O(r/|u_j-p|)`$, and for displacement near zero it is $`O(r^2/u_j)`$. These imply the bound.

The power factors near zero have total absolute exponent $S$ and bounded base ratios. Near $p$ their base ratios differ from one by $O(r)$. To account for large exponents **also at this interior point**, write

```math
 U=r\sum_{|u_i-p|\le Kr}\nu_i .
```

Then $`\log\mathbb E e^{B U}=o(M^2 r)`$ for every fixed $B$. For $`\nu_i\le C_*M`$ this follows from $`U\le C_* Mr Y`$ for their contribution, (1), and $`(Mr)^2=o(M^2r)`$. For larger exponents use the uniform bound $`q_i\le e^{-c\nu_i}`$ near $p$ from (3) and the same product estimate as for $S$, since $`Br\lt c/2`$ eventually.

Thus for $`E=Y+Y^2+S+U`$ and a fixed constant $C_2$,

```math
 |R(z)-1|\le \exp(C_2 E)-1,\qquad
 \log\mathbb E e^{B E}=o(k)\quad(B\gt0). \tag{10}
```

The first estimate expands the product of all the individual factors as one plus errors, using multiplicity for powers. On a smaller fixed disk about zero the individual factors are uniformly close to one by Cauchy's estimates. There $`\log R(z)`$ with branch from zero and its first three derivatives on a still smaller disk are bounded by $`C_3 E`$. These logs are real for real small $z$.

If $k$ stays bounded, pass to a constant subsequence. Then $`G(z)\to k(e^z-1-z)`$ uniformly on the segment. By (10) the expectation tends to one uniformly. Hence

```math
 \frac{r^k[y^k]A(y)}{A(r)} \longrightarrow e^{-k}\frac{k^k}{k!}\gt0
```

by integrating the limiting exponential over $`z=i\theta`$, $`-\pi\le\theta\le\pi`$.

If $`k\to\infty`$, the same Taylor expansion gives $`G(z)=k(e^z-1-z)+O(kr)`$ with three derivatives. Also $G'(0)=0$ exactly. For each fixed small $`\eta\gt0`$ the integral outside $`|\theta|\le\eta`$ is exponentially small in $k$ by (10), since $`\cos\theta-1`$ is strictly negative there. Inside, use $`F=G+\log R`$. For a sufficiently small fixed $a\gt0$ within the log disk, then sufficiently small $\gamma\gt0$, each configuration with $`E\le\gamma k`$ satisfies

```math
 F''(t)\ge k/2\quad(|t|\le2a),\qquad |F'(0)|\le ak/4,
 \qquad |F'''(z)|=O(k)
```

on the appropriate real interval and complex disk. The complementary configurations have exponentially small averaged contribution even in absolute value by (10), using $`B\gt C_2+1`$ and $`\Re G(i\theta)\le O(kr)`$.

Now apply [the individual contour argument](BULK.md#extracting-the-coefficient) with $k$ in place of $N$ and $\eta$ sufficiently small. In detail, the unique stationary point $`t_*\in[-a,a]`$ of each good term satisfies $`|t_*|\le 2 C_3 E/k`$. On the real segment joining it to zero $F$ is nonpositive. The horizontal connectors to the displaced vertical segment cost exponentially little since $`\Re F(t+i\theta)\le F(t)-k\theta^2/8`$ for $`|t|\le a,|\theta|\le\eta`$. The shifted integral is real and uniformly asymptotic to $`e^{F(t_*)}\sqrt{2\pi/F''(t_*)}`$ by Taylor expansion, scaling by $`\sqrt{F''(t_*)}`$ and Gaussian domination. By (10), $`E/k\to0`$ in probability, so on a set of probability tending to one $`t_*=o(1)`$ and $`F(t_*)=-o(k)`$. The positive average is therefore at least $`e^{-o(k)}`$. This proves strict positivity for unbounded sublinear indices as well.

The two cases rule out every sequence of nonpositive low coefficients. This proof uses no finite search. Its dependencies and verification status are those of the [interior theorem](BULK.md#dependencies-and-scope).
