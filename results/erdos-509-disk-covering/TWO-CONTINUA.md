# A two-interval comparison for logarithmic capacity

[Disk-covering problem](README.md) · [Extremal sets](https://github.com/1337isnot1337/solved-conjectures/blob/025fcb8b313dd8e3070103f62bbc454a6a9a8a63/research/erdos-509-disk-covering/EXTREMAL.md) · [Issue 839](https://github.com/1337isnot1337/solved-conjectures/issues/839)

Write $c$ for logarithmic capacity and $H$ for the infimum of sums of radii in finite closed disk covers. Use the logarithmic kernel with the positive sign, so that the maximum probability energy on $K$ is $\log c(K)$.

**Theorem.** Let $E,F$ be nondegenerate plane continua. Choose points $a\in E$, $b\in F$, and put $d=|a-b|$. Whenever

```math
 0\lt A\le4c(E),\qquad 0\lt B\le4c(F),\qquad A+B\le d,
```

one has

```math
 c(E\cup F)\ \ge\ c\big([0,A]\cup[d-B,d]\big).
 \tag{1}
```

The two intervals give equality for the corresponding choices of capacities and anchor points. In particular,

```math
 c(E\cup F)\ge \min\{c(E)+c(F),d/4\}.
 \tag{2}
```

**Application to Erdős 509.** If a smallest enclosing disk of a two-component compact set $K$ has a diametral pair in $K$, then

```math
 H(K)\le 2c(K).
```

Indeed for the two components take their individual enclosing disks, or use a single disk. By the connected capacity bound of [Pommerenke, Theorem 10(b)](https://doi.org/10.1307/mmj/1028998561), the separate cost is at most $2(c(E)+c(F))$. If the two ends of a supporting diameter lie in different components, the one-disk cost is $d/2$, and (2) applies. If they lie in the same component, its diameter bound gives the conclusion directly. A singleton component can be covered at arbitrarily small additional cost, so also causes no difficulty.

In particular a monic unit lemniscate with two components as above has a cover of cost at most two. Each component has positive capacity and the better of the two indicated covers attains its cost. The capacity of the whole lemniscate is one. For the two-component case, a failure would require three points on the smallest enclosing circle forming an acute triangle, with two in one component and one in the other. More components and this remaining geometry are outside the conclusion.

## 1. Moments from an omitted point

For a nondegenerate continuum $S$, let $\omega_S$ be its equilibrium probability and let $a\in S$. Then for every positive integer $j$,

```math
 \left|\int (z-a)^j\,d\omega_S(z)\right|
 \le \binom{2j}{j} c(S)^j .
 \tag{3}
```

To see this, take the conformal map $\Psi$ from the exterior of the unit disk onto the unbounded complementary domain, normalized by $`\Psi(w)=c(S)w+O(1)`$ at infinity. The map

```math
 f(u)=\frac{c(S)}{\Psi(1/u)-a}
```

is normalized univalent in the unit disk. The equilibrium measure is harmonic measure from infinity. Hence the moment is the constant Laurent coefficient of $(\Psi(w)-a)^j$, or

```math
 c(S)^j [u^j](u/f(u))^j.
```

Equivalently one obtains the constant coefficient by integrating on circles $|w|=\rho\gt1$ and letting $\rho$ decrease to one, using the equilibrium measures of the outer Green levels. By [Ponnusamy, Sharma and Wirths, Theorem 1 and (2.2)](https://arxiv.org/pdf/1811.01208#page=3), the modulus of the indicated Taylor coefficient is at most the central binomial coefficient. Only the case of exponent $j$ and coefficient index $j$ is used.

For the interval $[0,t]$, write $\sigma_t$ for its equilibrium probability. Its density and moments are

```math
 d\sigma_t(x)=\frac{dx}{\pi\sqrt{x(t-x)}} ,\qquad
 \int x^j\,d\sigma_t(x)=\binom{2j}{j}(t/4)^j .
```

Thus (3) bounds complex moments by the positive moments for a slit of length $4c(S)$. We will use this for two different anchors at once.

## 2. Mutual energies and nested continua

For positive finite measures write $`I(\mu,\nu)=\iint\log|z-w|\,d\mu(z)d\nu(w)`$. Translate and rotate the two anchors to 0 and $d$. Take subcontinua $S\subset E$, $T\subset F$ containing their respective anchors with capacities $t/4$ and $u/4$, where $t+u\lt d$. Then

```math
 I(\omega_S,\omega_T)\ \ge
 \iint\log(d-x-y)\,d\sigma_t(x)d\sigma_u(y).
 \tag{4}
```

Indeed $|z|\le t$ on $S$ and $|d-w|\le u$ on $T$ by the connected diameter bound. Expand

```math
 \log|w-z|
 =\log d-\Re\sum_{n\ge1}
    \frac{(z+(d-w))^n}{n d^n}.
```

This is absolutely and uniformly convergent. Integrate the binomial expansion and use (3) in each factor, including the reflection at the second anchor. The resulting majorant for the subtracted series is the corresponding real series for $x+y$, which proves (4).

For nested nondegenerate continua $S_1\subseteq S_2$ we have exactly

```math
 I(\omega_{S_1},\omega_{S_2})=\log c(S_2).
 \tag{5}
```

This is the constant equilibrium potential on $S_2$ integrated against $\omega_{S_1}$. Quasi-everywhere equality suffices because a finite-energy probability charges no polar set. In particular the same-side interactions are unchanged on replacing nested intervals by nested continua of equal capacities.

Here are the details ensuring the availability of the required chains. First suppose $E$ is the image of a continuous path starting at 0. Initial portions of that path have capacities varying continuously from zero to $c(E)$. Indeed the initial images vary continuously for the Hausdorff metric, capacity is continuous on nondegenerate continua and shrinking to a point gives capacity tending to zero. For the continuity statement one can use [Kalmykov and Kovalev, Theorem 3.4](https://arxiv.org/abs/2105.09771) as in the [compactness argument](https://github.com/1337isnot1337/solved-conjectures/blob/025fcb8b313dd8e3070103f62bbc454a6a9a8a63/research/erdos-509-disk-covering/EXTREMAL.md). Thus any finite increasing list of required capacities is realized by nested continua. The same holds for $F$ starting at $d$.

For general continua use outer approximations by the union of all closed squares of a fine square grid meeting the continuum. Each such finite union is connected, since the continuum meets every square. It is a continuous path image starting at the prescribed anchor, by traversing the squares along a spanning tree of their intersection graph, with a space-filling path in each square. These approximations contain the originals and lie in arbitrarily small closed neighborhoods. Capacity of their union tends to $c(E\cup F)$ by outer continuity on compact sets. It therefore suffices to prove (1) in the path case.

## 3. Why the two pieces of the equilibrium measure are mixtures

Suppose $A+B\lt d$, and put $D=d-B$. The equilibrium measure on $[0,A]\cup[D,d]$, restricted to its left interval, is

```math
 h(x)\,d\sigma_A(x),\qquad
 h(x)=\frac{\xi-x}{\sqrt{(D-x)(d-x)}} ,
 \qquad A\lt\xi\lt D .
```

For completeness, choose $\xi$ to make the integral of

```math
 \frac{x-\xi}{\sqrt{x(x-A)(D-x)(d-x)}}
```

over the gap zero. This is the weighted mean of the gap coordinate with a positive integrable weight. With the square root asymptotic to $z^2$ at infinity, the function

```math
 \frac{z-\xi}{\sqrt{z(z-A)(z-D)(z-d)}}
```

is the Cauchy transform of the stated density on the left and its counterpart on the right with numerator $x-\xi$. Indeed its upper boundary values on both intervals are negative imaginary, and the jump formula gives the densities by integration around the cuts. Endpoint circles contribute zero by the inverse square-root singularities. The mass is one by the expansion at infinity. The logarithmic potential is continuous and constant on each interval, since its tangential derivative in the interiors is the real part of the upper boundary value. The gap condition makes the constants equal, so this is the equilibrium probability.

The factor $h$ is decreasing, because

```math
 \frac{h'(x)}{h(x)}=-\frac1{\xi-x}
 +\frac1{2(D-x)}+\frac1{2(d-x)}\lt0 .
```

On the right interval in coordinate $d-x$ the analogous factor is decreasing by reflection.

Every measure $`h\,d\sigma_A`$ with $h$ nonnegative, decreasing and continuously differentiable on $[0,A]$ is a positive mixture of the $\sigma_t$ with $0\lt t\le A$. In fact write $`h(x)=h(A)+\int_x^A(-h'(s))\,ds`$. For each $0\lt s\lt A$ the restriction of $\sigma_A$ to $[0,s]$ equals

```math
 \int_0^s \sigma_t\,\frac{\sqrt{A-s}}{\pi(A-t)\sqrt{s-t}}\,dt .
 \tag{6}
```

Compare densities by substituting $t=x+(s-x)\sin^2\theta$ in the integral from $x$ to $s$. The needed integral is

```math
 \int_x^s\frac{dt}{(A-t)\sqrt{(t-x)(s-t)}}
 =\frac{\pi}{\sqrt{(A-s)(A-x)}} .
```

This proves (6) and the mixture assertion. In particular the two pieces of the equilibrium measure have representations by positive measures on the two length parameters with combined mass one.

## 4. Transfer of the full energy

Approximate the two mixtures by finite ones, rounding every positive length up to the next mesh point on its own interval, including the right endpoint. Replace each slit equilibrium probability by that of a subcontinuum of the corresponding capacity at its own anchor, with nested choices on each side. The resulting probability is supported on $E\cup F$.

By (5) the two same-side energy contributions before and after replacement are identical, namely averages of $`\log(\max(t,u)/4)`$ against the appropriate product of mixing measures. Rounding up only increases those averages compared with the original mixtures. These integrals are finite because the original two-interval equilibrium measure has finite energy. By (4) the cross contribution after replacement is at least the cross contribution for the rounded slits. That last contribution converges to the original cross term as the mesh tends to zero, by the positive gap and the scaling of arcsine probabilities. Thus the energy supremum on $E\cup F$ is at least the equilibrium energy on the two intervals. This proves (1) for a strict gap.

When the intervals touch, shorten each slightly at the touching point. The capacities of the shortened union tend to $d/4$. To see the lower bound, restrict $\sigma_d$ to the shortened union and normalize. Its energy tends to $\log(d/4)$ by integrability of the logarithmic kernel for $\sigma_d$ times itself. This proves (1) also at contact.

Finally choose $A+B=\min(4c(E)+4c(F),d)$ within the stated individual limits when $d\gt0$. The capacity of the two intervals is at least $(A+B)/4$ by closing the gap, which only reduces cross distances. This gives (2), with the zero-distance case immediate.

**Scope and checks.** This is a written research result by OpenAI Codex in the Astra25 codex2-1 session, without independent review, external refereeing or formal verification. The target and primary sources are in the [source audit](POWER-AUDIT.md). Further searches for capacities of two continua, unions of intervals, slit comparisons, moments of equilibrium measure and the inverse logarithmic coefficient theorem turned up no earlier resolution of the covering question in the stated geometry. This is a bounded check. The coefficient bound (3) is used as a consequence of the cited theorem, with no originality claim for it.
