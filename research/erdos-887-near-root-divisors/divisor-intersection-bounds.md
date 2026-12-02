# Divisor intersections and the distribution of prime levels

**Unconditional necessary conditions.** Fix $C>0$ and $k\ge6$. For sufficiently large integers with $k$ divisors in the Erdős–Rosenfeld window, the number of distinct primes is at least
```math
\left\lceil\frac{2^{k-1}}{\lceil k/2\rceil}\right\rceil,
```
or at least $\lceil 2^k/\lceil k/2\rceil\rceil$ for squarefree integers. This follows from an inequality for all limiting logarithmic masses of the prime-level patterns. It also gives an exponent bound for each prime power which decreases exponentially in $k$.

## Divisibility from orders along the lines

Pass to any unbounded sequence of witnesses with fixed offsets $H$ of cardinality $k$. The projective square surface $X_H$ has coordinates $[w:z_1:\cdots:z_k]$ and affine chart $w=1$ with coordinates as in the [multiplicative rank note](multiplicative-rank.md). It is smooth and geometrically integral by the [coordinate-squaring argument](six-offset-curves.md), with the same proof for any $k\ge6$. Write $J$ for its hyperplane divisor class.

Index its trivial lines $L_\tau$ by signs $`\tau\in\{-1,1\}^k`$, using
```math
[w:t]\longmapsto [w:-\tau_1(t+h_1w):\cdots:-\tau_k(t+h_kw)].
```
In the affine chart these are the components of $n=0$. For $\tau_i=+1$, the corresponding factor $d_i$ vanishes generically along $L_\tau$. For $\tau_i=-1$, the factor $e_i$ vanishes there. This convention matches the [prime-level patterns](prime-factor-rank.md).

Let $P$ be a homogeneous polynomial of degree $d$ over the rationals whose restriction to $X_H$ is nonzero. Suppose its section vanishes at least to order $a_\tau\ge0$ along each $L_\tau$, with all $a_\tau$ integers. Multiply by a constant so that $P$ has integer coefficients. For all witnesses with $P(1,z)\ne0$ the prime-level products $x_\tau$ satisfy
```math
\sum_\tau a_\tau\log x_\tau
\le \log|P(1,z)|+O_{P,H}(1)
\le \tfrac{d}{4}\log n+O_{P,H,C}(1).
```
The second step uses $|z_i|\le2Cn^{1/4}$.

For the first step, work at a prime $p$ outside a fixed finite set containing 2 and the primes dividing any nonzero difference $h_i-h_j$. The smooth square-root cover and all lines have smooth models there. At a reduction point with $p\mid n$, if all $s+h_i$ are units, the point lies on exactly one line and $n$ cuts that line out locally. All $v_p(n)$ levels then have this same pattern. Otherwise there is exactly one index $i$ with $p\mid s+h_i$. Two lines meet there. Their separate local equations are $d_i$ and $e_i$: the other square-root coordinates are étale over the $(d_i,e_i)$ chart because their roots are nonzero modulo $p$. All prime levels have the other signs fixed. The number of levels in the line with $d_i=0$ is $v_p(d_i)$, and the number in the line with $e_i=0$ is $v_p(e_i)$. The divisor of the section on the integral model contains the line closures with their stated generic multiplicities. Local divisibility by the corresponding powers follows since the model is regular. This proves the first inequality at every such prime with no additive loss.

For each of the finitely many excluded primes, the loss in valuation is bounded. To see this, consider the compact set of $p$-adic integral tuples in the witness chart, including the integral $s,n,d_i,e_i$. Near any point with $n=0$ over $\mathbb Q_p$, all but at most one of the complementary pairs have a nonzero factor, whose valuation is locally constant and bounded. The same local line equations as above hold over $\mathbb Q_p$. Dividing the section by their respective powers gives a regular function near the point and hence a bounded $p$-adic function on a smaller neighborhood. The nonzero factors can change the assigned signs only on a bounded number of end levels. The $n=0$ locus is compact, so finitely many such neighborhoods suffice for all tuples with $v_p(n)$ sufficiently large. At bounded $v_p(n)$ the required loss is bounded directly. This accounts for every prime.

Pass to a subsequence with $\log x_\tau/\log n\to\mu_\tau$ for every pattern. The $\mu_\tau$ are nonnegative with sum one. The zeros of any nonzero section are a proper algebraic subset of $X_H$. By the [curve obstruction](six-offset-curves.md) and the finite projection to a six-offset surface, only finitely many of its integral points have positive reconstructed $n$. Taking the limit in the displayed inequalities gives
```math
\sum_\tau a_\tau\mu_\tau\le d/4.
```

## Intersection matrix and a quadratic constraint on the masses

The class of the sum of all the lines is $4J$: on the affine chart the quartic discriminant equation gives exactly the lines, generically with multiplicity one, and the homogenized equation has no boundary component. Each component of the boundary $w=0$ maps finitely onto the line $U=0$ of the base plane. The quartic restricts there to the square of the homogenized degree-two form for $A$, the pullback of $V$, and is nonzero at the generic point of each component. Also $J^2=2^{k-2}$ because $X_H$ is a complete intersection of $k-2$ quadrics.

Let $M$ be the line intersection matrix. Each line has self-intersection $3-k$ by adjunction, since $K_{X_H}=(k-5)J$. Two distinct lines meet in the affine chart exactly when the signs differ at just one coordinate. The intersection is at $t=-h_i$ for the differing coordinate $i$. At infinity two distinct lines meet exactly when their signs are antipodal. Each meeting is transverse, since distinct projective lines through a smooth surface point have distinct tangent directions. Thus $M$ is $(3-k)I$ plus the cube adjacency matrix and the antipodal permutation matrix.

For any rational vector $`f=(f_\tau)_\tau`$ with coordinate sum zero, choose rational $t$ with $t+f_\tau\ge0$ and consider
```math
E=(4t+u)J-\sum_\tau(t+f_\tau)L_\tau=uJ-\sum_\tau f_\tau L_\tau.
```
It has positive intersection with $J$ and positive square whenever
```math
u\gt \sqrt{-f^{\mathsf T}Mf/J^2}.
```
For such a rational $u$, Riemann–Roch on the surface gives a nonzero section of a sufficiently large integral multiple of $E$. In detail, the Euler characteristic has positive quadratic leading coefficient, and Serre duality gives vanishing of the second cohomology for large multiples since $K_{X_H}-mE$ then has negative intersection with $J$. Multiplying the section by the prescribed line factors gives a section of the corresponding multiple of $(4t+u)J$ with the required vanishing orders. In sufficiently large degree this section is represented by a homogeneous polynomial, by restriction from the ambient projective space and Serre vanishing. The last inequality of the preceding section, divided by the multiple, gives $\sum_\tau f_\tau\mu_\tau\le u/4$. Let $u$ decrease to the displayed threshold and apply the same result to $-f$. By continuity it follows for all real $f$ of sum zero that
```math
\left|\sum_\tau f_\tau\mu_\tau\right|
\le \frac14\sqrt{-f^{\mathsf T}Mf/J^2}.
```

For a subset $I$ of the coordinates, let $\chi_I(\tau)=\prod_{i\in I}\tau_i$ and $\widehat\mu(I)=\sum_\tau\mu_\tau\chi_I(\tau)$. The eigenvalue of $M$ on $\chi_I$ is $3-2|I|+(-1)^{|I|}$. The first- and second-order coefficients of $\mu$ vanish, as also follows from the four-cell bounds. Writing $\lambda_r=2r-3-(-1)^r$ for $r\ge3$ and optimizing the last inequality in the character basis gives
```math
\sum_{|I|\ge3}\frac{\widehat\mu(I)^2}{\lambda_{|I|}}\le\frac14.
```
Indeed the characters have squared length $2^k$, and $2^k/J^2=4$. With $f=\sum_I b_I\chi_I$, the right side in the preceding square-root inequality is half the square root of $\sum_I\lambda_{|I|}b_I^2$.

## Consequences

Parseval and the largest eigenvalue weight give
```math
2^k\sum_\tau\mu_\tau^2
\le 1+\tfrac14\max_{r\ge3}\lambda_r=\lceil k/2\rceil.
```
Thus the support has at least $2^k/\lceil k/2\rceil$ members by Cauchy–Schwarz. On each witness, after discarding the end levels of bounded total product, each prime contributes at most two patterns, or at most one if squarefree. If an infinite sequence violated the stated prime bound, choose a subsequence with a fixed set of middle patterns, and take limits. Its support would be too small. This gives the eventual bound over the finite list of offset sets for fixed $C$.

Taking $f$ to be the indicator of one pattern minus its mean gives the following upper bound on limiting single-pattern mass
```math
\frac{1}{2^k}+\frac12\sqrt{\frac{k-3}{2^k}+\frac{4}{2^{2k}}}.
```
Taking $f$ to be the indicator of two adjacent patterns minus its mean gives the following upper bound on the combined mass
```math
\frac{2}{2^k}+\frac12\sqrt{\frac{2(k-4)}{2^k}+\frac{16}{2^{2k}}}.
```
For the second formula use the intersection entry 1 for the adjacent pair. A full prime power contributes to at most two adjacent patterns after subtracting bounded end factors. Hence the second expression bounds its limiting exponent relative to $n$, and the first can be used for squarefree integers. For any fixed positive addition to these exponents, the corresponding eventual power upper bound holds by subsequence compactness. For $k=6$ the two-pattern exponent is approximately $0.160098$, below $1/6$.

Uniform logarithmic mass satisfies the quadratic constraint. This argument restricts the number and weight of prime factors along a hypothetical six-divisor sequence, while still allowing an infinite sequence with many small prime factors.
