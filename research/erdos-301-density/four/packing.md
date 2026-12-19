# Packing for every graph with at least four pair marks

[Statement and consequences](README.md) · [Removal for at most three](removal.md) · [Projection estimate](moments.md) · [Checks](check_four.py)

**Theorem.** Let $G$ be any graph on four labeled positions with at least four edges. For every fixed $Y\ge1$, there are $(1-o(1))N/4$ pairwise disjoint relations

```math
 \frac1{n_0}=\frac1{n_1}+\frac1{n_2}+\frac1{n_3},
 \qquad n_i\in[1,N]\ \text{distinct}.
 \tag{1}
```

Every split comes from a prime above $Y$, and the pair graph is exactly $G$. In fact all four possible three-position marks occur as well. The threshold for $N$ may depend on $Y$.

We prove a stronger sampling assertion. The starting point is the [six-pair construction](../ordinary/proof.md#3-constructing-the-identities) and the [extension to general coefficients](../transfer/sampling.md). Here the absent edges matter. We distribute some primes on three or four positions to obtain enough different factorizations of a typical integer. A separate argument will be needed at the degree-three vertex of a triangle with a pendant edge.

## 1. Sampling assertion

Let $c_i$ be four nonzero integers, $b_i$ four positive reals with $`\sum c_i/b_i=0`$. At each prime suppose at least two coefficients are units, with an even number at 2. Take $P>10$ above all prime factors of the coefficients. Fix a small $`\eta>0`$. There are distributions on four distinct positive integers $M_i$ with

```math
 \sum_i c_i/M_i=0,\qquad
 \left|\frac{M_i b_0}{M_0 b_i}-1\right|\le\eta
 \tag{2}
```

indexed by sufficiently large integers $H$. All prime factors lie in $`(P,Z_H]`$ with $Z_H$ finite. The pair graph of the $M_i$ is exactly $G$, each edge is witnessed by a prime above $2^{3H/5}$ and each three-position mark occurs.

Let $\nu$ be the product law of prime valuations with $`\nu(v_p=j)=(1-1/p)p^{-j}`$. For **each position separately**, take the valuations of $M_i$ on $`(P,Z_H]`$ and use independent $\nu$ coordinates elsewhere. The resulting measures have bounded $L^2(\nu)$ densities uniformly in $H$. Their integrals against every fixed bounded measurable function converge to its integral under $\nu$ conditioned on $v_p\le1$ at all $p>P$. Constants may depend on the fixed data including $P$.

### From sampling to disjoint relations

The [matching argument](matching.md) below only requires that for each pair of positions there be a prime above $2^{3H/5}$ dividing exactly one member of the pair. We ensure this by requiring such a witness on each of the four three-position marks. The near-perfect matching uses finite mixtures of samples and a random rounding argument, allowing $P>Y$ without any uniformity in $P$ in the sampling assertion.

## 2. Assigning primes to marks

Let $\mathcal M$ consist of the edges, all four triples and the whole set. Write $\bar i$ for the triple omitting $i$. Choose positive rational weights $r_M$ with

```math
 \sum_{M\ni i}r_M=1,\qquad
 \beta=\sum_M r_M-1,\qquad
 \beta+\sum_M r_M\log(1/r_M)>3.10.
 \tag{3}
```

Here and below logarithms without a subscript are natural. The following choices use exact terminating decimals.

* If there is a four-cycle, give its edges $0.26$, the triples $0.14$, and the whole set $0.06$. For each extra edge $ij$ give it $0.01$, add $0.01$ to each of $r_{\bar i},r_{\bar j}$ and subtract $0.02$ from the whole-set weight.
* Otherwise the graph is a triangle with a pendant edge. Label the triangle $0,1,2$ and the extra edge $03$, independently of the order of the coefficients. Give $01,02,12,03$ the respective weights $0.14,0.14,0.22,0.26$. Give $\bar0,\bar1,\bar2,\bar3$ the respective weights $0.34,0.16,0.16,0.06$, and the whole set $0.08$.

The inequalities are checked [by rational bounds](check_four.py). Put $T=2^H$. For each prime $P\lt p\le T$ independently, assign it to a single $M$ with probability $r_M/(p+1)$ for each $M$, or to no mark with the remaining probability. Put

```math
 x_M=\prod_{p\ \text{assigned to }M} p,\qquad W=\prod_M x_M,\qquad
 U_i=\prod_{M\not\ni i} x_M .
 \tag{4}
```

For a fixed position $i$ the assignments on marks containing it give a product $W/U_i$ with the reference law on this prime range conditioned on squarefreeness.

Multiply the original probability by the following factors and normalize.

1. For every mark require a prime above $T^{3/5}$ and multiply by $`w(\log x_M/\log T)`$, where $`w(t)=\max(0,1-10|t-7/10|)`$. In particular such a prime is unique.
2. Require $`\sum_M \omega(x_M)\log(1/r_M)\ge(3.05-\beta)\log H`$, with $\omega$ counting distinct prime divisors.
3. Only for the triangle with the pendant edge, impose the two prefix conditions below.

### The prefix conditions

For a prime with $0\in M$ write

```math
 \delta(M)=\mathbf1_{1\notin M}-\mathbf1_{2\notin M}.
```

Conditional on $0\in M$, its probabilities $s_{-1},s_0,s_1$ for these three values are $0.30,0.40,0.30$. Their entropy $`-\sum s_i\log s_i`$ exceeds $1.08$. Fix $h=1.07$ so, in particular, $h>1+r_{12}^2$. For each integer $`1\le j\le\lfloor\log_2 H\rfloor`$ require

```math
 \sum_{\substack{p>2^{H/2^j}\\ p\ \text{assigned to }M\ni0}}
    \log(1/s_{\delta(M)}) \ge h j\log 2-C_0 ,
 \tag{5}
```

for a sufficiently large constant $C_0$ independent of $H$. The purpose is to ensure that two independent labelings of those primes are unlikely to agree on the $\delta$ values throughout a long range.

On the same prefixes also require

```math
 \sum_{\substack{p>2^{H/2^j}\\ p\ \text{assigned to }M\ni0}}
     \log(s_{\delta(M)}/r_M)
 + \sum_{\substack{p>2^{H/2^j}\\p\mid x_{12}}}\log(1/r_{12})
 \ge h j\log 2-C_0 .
 \tag{5a}
```

The mean coefficient here is
$\sum_{M\ni0}r_M\log(s_{\delta(M)}/r_M)+r_{12}\log(1/r_{12})>1.10$.
This tracks the extra cost of agreeing on the entire label when the $\delta$ values already agree, together with retaining primes on edge $12$.

### Normalization and fixed primes

The normalizing expectation stays bounded below. For the first condition prescribe a different prime in $`(T^{0.68},T^{0.70}]`$ on each mark, and no other assignments above $T^\xi$ for small fixed $\xi$. Summing over the choices has probability bounded below by Mertens' prime sum and independence. Below $T^\xi$ the expected total logarithm assigned is $O(\xi\log T)$, so we can also require this total to be below $0.01\log T$ with positive conditional probability. All weights $w$ are then bounded below. The second condition fails with probability $o(1)$ by (3), since the sum has mean $`(\sum_M r_M\log(1/r_M))\log H+O_P(1)`$ and variance $O(\log H)$.

For either (5) or (5a) let $S_j$ be the sum on its left, with nonnegative summand $a_M$ at each assigned prime (zero for ignored labels). For small fixed $\theta>0$ the independence and $1-x\le e^{-x}$ give

```math
 \mathbb E e^{-\theta S_j}
 \le \exp\left(-\left(\sum_M r_M(1-e^{-\theta a_M})\right)(j\log2+O_P(1))\right).
```

The positive bracket multiplying $j\log 2$ exceeds $h\theta$ for small enough $\theta$ by its derivative at zero. Hence the failure probability for $j$ is $`O_P(\exp(-c j-\theta C_0))`$ for some $c>0$. Choose $C_0$ so that the sum costs less than half the lower bound for the first factors.

The joint law on any fixed finite set of prime labels converges to the original one. Changing them affects the Lipschitz factors by $O(1/H)$, the large-prime tests are unaffected, and the second condition fails with probability tending to zero. In (5) and (5a) the probability of any failure above a fixed index $J$ is $O_P(e^{-cJ})$. The tests through $J$ ignore the fixed primes for large $H$. First let $H$ increase and then $J$ increase. These arguments remain valid conditional on any fixed assignment of positive probability, since its unconditioned probability is fixed.

## 3. Making the equation exact

Take $K$ uniformly integral from $RH$ to $(R+1)H$ with sufficiently large fixed integer $R$, and set $Q=2^K$. Choose a uniform solution in positive integers $m_i$ to

```math
 \sum_i c_i U_i m_i=0,\qquad U_i m_i/Q\in I_i ,
 \tag{6}
```

where the $m_i$ have no prime divisor at most $T$ and are pairwise coprime. Take the $I_i$ to be small disjoint positive intervals near $1/b_i$ with an interior point of the hyperplane $`\sum_i c_i z_i=0`$ in their product, and small enough to give (2). Such a perturbation is possible since the hyperplane is not contained in a diagonal $z_i=z_j$. Put

```math
 M_i=(W/U_i)\prod_{j\ne i}m_j,\qquad Z_H=T^{R+2}.
 \tag{7}
```

Multiplying $1/M_i$ by $`W\prod_j m_j`$ gives $U_i m_i$, proving (2) and distinctness. A prime of $m_i$ gives only a triple mark, even when repeated, by coprimality. All smaller prime assignments are exact, proving the graph claim.

### Solution counts

Designate any position as root, now called $0$, and write $E=U_0$, $D=W/E$. Let $V(a,K)$ be the triples $m=(m_1,m_2,m_3)$ extending to (6) with the required restrictions, given assignment $a$. The root variable is determined. With $`F_C(n)=\prod_{p\mid n}(1+C/p)`$ for $n\ne0$ and a suitably large constant $C$, the bounds are

```math
 |V(a,K)|\gg\frac{Q^3}{H^4\prod_i U_i},\qquad
 \sum_{m\in V(a,K)}\frac1{m_1m_2m_3}\ll\frac{F_C(DE)}{E H^4}.
 \tag{8}
```

First ignore pairwise coprimality. Use the [elementary box sieve](../ordinary/second-moment.md#1-elementary-sieving) in the three free variables, using a smaller box that forces the root interval for the lower bound. The side lengths are comparable to $Q/U_j$. The fixed number of marks and $x_M\le T^{4/5}$ give $U_i\le T^{10}$, so the same proof allows any required fixed power saving in the error by increasing $R$. Indeed the periods for integrality and the square lifts are bounded by fixed powers of $T$, and the truncated products in that sieve are also bounded by fixed powers of $T$ independent of $R$.

* Up to $P$ there is a fixed positive local density. Scaling by the units $U_i$ does not change solubility. The unit coefficients modulo an odd prime allow cancellation in pairs or a triple using $1,1,-2$ after absorbing the coefficients, and at 2 use the parity hypothesis. Lift using a unit coefficient, prescribing enough free residues for the root to be integral and a unit.
* At a prime of $E$ the congruence for integrality has density $1/p$ and involves exactly the free positions of its mark, two or three. On this hyperplane the probability that all free coordinates are units is $1-O(1/p)$, and a lift supplies a unit quotient with probability $1-1/p$. At a prime of $D$ the root is integral and its linear form has at least one unit coefficient. These exceptional unit probabilities are bounded below by $1-4/p$ by the union bound.
* At the other primes above $P$ the four excluded hyperplanes are distinct and have union of density $4/p+O(1/p^2)$.

Mertens' prime sum now gives the bounds in (8), since the exceptional factors can only increase the upper bound by $F_C(DE)$ and decrease the lower bound by a constant factor.

For coprimality take any two coordinates, solving for one of the other two. At $T\lt p\le T^{20}$ the condition that the two coordinates be divisible by $p$ costs $p^{-2}$ independently of integrality, by the Chinese remainder theorem. Drop all unit conditions in this estimate. Counting complete boxes with the added period $p$ gives total error negligible compared with (8) by increasing $R$, even after summing the $T^{20}$ possible primes. The main loss relative to the lower bound is $O(H^4/T)$. Above $T^{20}$ simply drop integrality as well. Each of the two ranges of positive integers contains $O(Q/(U_j p))$ multiples, including when it contains none. The loss relative to the lower bound is $`O(H^4 T^{10}\sum_{p>T^{20}}p^{-2})=o(1)`$. This proves (8).

## 4. Reducing to a second moment

Write $\rho(D)$ for the original law of the primes on the root and $\pi_D(a)$ for the conditional probabilities of the labels **before weighting**. At each prime of $D$ the label $M\ni0$ has conditional probability $r_M$. At other primes a label $M\not\ni0$ has conditional probability $r_M/p$ and the probability of no label is $1-\beta/p$. In particular

```math
 \pi_D(a)=\frac1E\prod_M r_M^{\omega(x_M)}
  \prod_{\substack{P\lt p\le T\\p\nmid DE}}(1-\beta/p).
 \tag{9}
```

The sampled probability at $(D,m)$ divided by $`\rho(D)/(m_1m_2m_3)`$ is at most a constant times

```math
 J(D,m)=H^3\sum_a \pi_D(a) E\sum_K\mathbf1_{m\in V(a,K)}
 \tag{10}
```

where only assignments passing the support conditions are used. Indeed the tilt is bounded, the probability of $K$ is $O(1/H)$, and (8) applies with $`m_1m_2m_3\asymp Q^3/(U_1U_2U_3)`$. We show in the [projection estimate](moments.md) that

```math
 \sum_D \rho(D)\sum_m \frac{J(D,m)^2}{m_1m_2m_3}\ll1 .
 \tag{11}
```

To see why this suffices, the reference masses $`\rho(D)/(m_1m_2m_3)`$ on triples in the support project by $`M_0=Dm_1m_2m_3`$ to at most a constant times $\nu$ on the prime range. On $`(P,T]`$ the conditioning on squarefreeness has bounded cost. On $`(T,Z_H]`$ a given product $s$ has mass $`s^{-1}\prod_{T\lt p\le Z_H}(1-1/p)\gg_R 1/s`$ and only boundedly many ordered factorizations, as every prime factor exceeds $T$ and $s\le Z_H^3$. Apply Cauchy–Schwarz on each preimage for the claimed $L^2$ bound. The convergence on fixed labels from Section 2 and independent coordinates outside the prime range give the asserted finite-dimensional limits. Approximate any bounded measurable function in $L^2(\nu)$ by cylinder functions and use the uniform norm bound. This completes the sampling assertion subject to (11).
