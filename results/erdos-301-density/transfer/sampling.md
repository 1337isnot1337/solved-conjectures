# Sampling one reciprocal equation in any number of positions

[Application to the density problem](transfer.md) · [Scope and checks](README.md)

We use the pair factors and the elementary sieve from the [four-position construction](../ordinary/proof.md). Here the number of positions, the relative sizes and the coefficients may all be prescribed. The projection estimate needs a different argument when only some coefficient ratios agree. Those coincidences can occur from five positions on.

## 1. Sampling lemma

Let $k\ge3$. Take nonzero integers $c_0,\ldots,c_k$ of collective gcd one and positive real numbers $b_i$ such that

```math
 \sum_{i=0}^k c_i/b_i=0.
 \tag{1}
```

Assume that at every prime at least two $c_i$ are units, with an even number of units at 2. Fix $P$ above $2k+4$ and all prime factors of the coefficients. Let $\nu$ give independent prime valuations with law $`\nu(v_p=j)=(1-1/p)p^{-j}`$. Write $\nu_P$ for this law conditioned on $v_p\le1$ for all $p>P$.

For arbitrarily small fixed $\eta>0$ there are distributions on distinct integers $M_0,\ldots,M_k$ such that

```math
 \sum_i c_i/M_i=0,\qquad
 \left|\frac{M_i b_0}{M_0 b_i}-1\right|\le\eta.
 \tag{2}
```

All their prime factors lie in $`(P,Z_H]`$, with $Z_H$ finite and $H$ tending to infinity. For each position separately, retain the valuations of $M_i$ in this prime range and use independent $\nu$ coordinates elsewhere. Then the integrals of **every fixed bounded measurable function** against this law converge to its integral against $\nu_P$.

The conclusion on functions follows from convergence on finite sets of coordinates and a uniform bound on the $L^2(\nu)$ norms of the densities. Indeed cylinder functions are dense, Cauchy–Schwarz bounds the error uniformly, and $\nu_P$ has bounded density. Constants in the proof may depend on all fixed data, including $\eta$ and $P$.

## 2. Pair factors

Put $`T=2^H`$. Independently at each prime $`P\lt p\le T`$ assign the prime to each specified unordered pair of positions with probability $1/(k(p+1))$, with the remaining probability assigned to no pair. Write $x_{ij}=x_{ji}$ for the product assigned to a pair. Put

```math
 W=\prod_{i\lt j}x_{ij},\qquad
 U_i=W\Big/\prod_{j\ne i}x_{ij}.
```

Multiply the probability by the following factors and renormalize.

* For each pair require a prime above $`T^{3/5}`$ and multiply by $`w(\log x_{ij}/\log T)`$, where $`w(t)=\max(0,1-10|t-7/10|)`$.
* Require $`\omega(W)\ge\gamma\log H`$, with $\omega$ counting distinct prime divisors. Choose
  $`(k+1)/(2\log k)\lt\gamma\lt(k+1)/2`$, possible because $\log k>1$.

The normalization is bounded away from zero for large $H$. The count has mean $`((k+1)/2)\log H+O(1)`$ and variance $O(\log H)$. To satisfy the other factors with positive probability, prescribe for each pair a different prime in $`(T^{0.68},T^{0.70}]`$ and no other assignments above $T^\xi$, summing over those choices. For small fixed $\xi>0$ this has probability bounded below by Mertens' prime sum and independence. The expected sum of logarithms assigned below $T^\xi$ is $`O_k(\xi\log T)`$, so we can also require this sum to be below $0.01\log T$. Each pair now has weight bounded below. A fixed finite set of prime labels keeps its original limiting law. Indeed deleting it affects the Lipschitz weights by $O(1/H)$, cannot affect the large-prime tests for large $H$, and the count cutoff fails with probability $o(1)$ even conditional on those labels.

Take $K$ uniformly integral between $RH$ and $(R+1)H$, with $R$ a sufficiently large fixed integer. Put $`Q=2^K`$. Choose uniformly a solution in positive $T$-rough integers $m_i$ to

```math
 \sum_i c_i U_i m_i=0,\qquad U_i m_i/Q\in I_i .
 \tag{3}
```

Here $T$-rough means having no prime divisor at most $T$. Choose disjoint fixed small positive intervals $I_i$ near $1/b_i$. Their product contains a relatively open piece of the hyperplane $`\sum c_i z_i=0`$. Indeed this hyperplane is not contained in any equality $z_i=z_j$, so the center in (1) can be perturbed on it. Take the intervals small enough for (2). Then

```math
 M_i=\frac{W}{U_i}\prod_{j\ne i}m_j
```

satisfy (2), are distinct, and use only primes at most $`Z_H=T^{R+2}`$ for large $H$. A pair prime divides exactly the two indicated denominators. At each prime of the pair range the probability of being in any specified position before reweighting is $1/(p+1)$. This gives the required convergence on finite sets of coordinates.

## 3. Counting and projection

Fix any position as root and temporarily label it 0, relabeling coefficients and intervals too. For $1\le j\le k$ and pairs $e$ among these $k$ positions put

```math
 D_j=x_{0j},\quad D=\prod_j D_j,\qquad
 E_e=x_e,\quad E=\prod_e E_e,\qquad B_j=\prod_{e\ni j} E_e .
```

Thus $U_0=E$, $`U_j=D r_j`$ with $`r_j=E/(D_j B_j)`$, and $`M_0=D\prod_{j=1}^k m_j`$. Write $a$ for the full assignment and $V(a,K)$ for the tuples $`m=(m_1,\ldots,m_k)`$ extending to (3).

We need the estimates

```math
 |V(a,K)|\gg \frac{Q^k}{H^{k+1}\prod_{i=0}^k U_i},
 \qquad
 \sum_{m\in V(a,K)}\frac1{\prod_{j=1}^k m_j}
 \ll\frac{F_C(DE)}{E H^{k+1}},\qquad
 F_C(n)=\prod_{p\mid n}(1+C/p)\quad(n\ne0).
 \tag{4}
```

Here and below $C$ in $F_C$ is a sufficiently large constant that can increase. To see (4), work in a product box of side lengths comparable to $Q/U_j$ in the free variables. For a lower bound take a box forcing the root interval as well, possible by the interior condition in (3). For an upper bound use the whole free box. Impose integrality and the unit tests for the root quotient
$`-\sum_{j=1}^k c_j U_j m_j/(c_0 E)`$ and impose the free unit tests.

* Up to $P$ the local density is bounded below uniformly. The nonzero coefficients modulo $p$ admit unit inputs with zero sum. For odd $p$ use opposite pairs and, if needed, $1,1,-2$, dividing by the unit coefficients. For 2 use the parity assumption. A unit coefficient permits lifting the relation to any required power of $p$. In particular one can prescribe free unit classes modulo $`p^{1+v_p(c_0)}`$ giving an integral unit quotient. These finitely many tests have bounded period.
* At $p>P$ dividing $E_e$ integrality is a binomial congruence on the endpoints of $e$ of density $1/p$. Conditional on it the free variables are units with probability $`(1-1/p)^{k-1}`$, and the unit condition on the quotient costs a further factor $1-1/p$ by lifting. At $p\mid D$ the quotient modulo $p$ is a unit multiple of one free variable, so just the $k$ free unit tests are needed.
* At other $`P\lt p\le T`$ there are $k+1$ distinct hyperplanes to avoid, giving $`1-(k+1)/p+O_k(1/p^2)`$ for the passing probability.

These products give (4) by Mertens' theorem and the [elementary box sieve](../ordinary/second-moment.md#1-elementary-sieving). For clarity, its argument works in fixed dimension $k$ here and for two equations below. Impose integrality first, with total period at most $`T^{O_k(1)}`$ times a fixed constant. Group the remaining local failures at primes above $P$ in blocks $`(T^{2^{-j-1}},T^{2^{-j}}]`$. Their conditional probabilities in each block sum to $O_k(1)$ and the block passing product is bounded below. Truncate inclusion-exclusion at $2(B+j)$ and one less. The expected difference in the independent residue model is at most $`C_k^{2(B+j)}/(2(B+j))!`$. The product of upper polynomials bounds above. Subtracting the sum of each difference times the other upper polynomials bounds below by telescoping. For large fixed $B$ the relative error in that model is small. The products of selected primes are at most $`T^{\sum_j 2(B+j)2^{-j}}`$. The number of terms and periods, including lifts, are bounded by fixed powers of $T$. Counting complete residue boxes therefore incurs additive error in the proportion below $T^{-A}$ for any fixed $A$ by taking $R$ large relative to $A,k,B$. We take $A$ larger than $10(k+1)^2$, sufficient even after multiplying by two integrality moduli and fixed powers of $H$. This justifies the local calculation.

Write $\rho$ for the law of $D$ before weighting. Conditional on $D$ its primes choose one of $k$ labels uniformly. At every remaining prime each $E_e$ receives it with probability $1/(kp)$. Hence the conditional probability before weighting is

```math
 \pi_D(a)=\frac{k^{-\omega(DE)}}{E}
 \prod_{\substack{P\lt p\le T\\p\nmid DE}}\left(1-\frac{\beta}{p}\right),
 \qquad \beta=(k-1)/2.
```

Using the lower count in (4), the probability of $D,m$ relative to the mass $`\rho(D)/\prod_j m_j`$ is bounded by a constant times

```math
 G(D,m)=H^k\sum_a\pi_D(a)E\sum_K\mathbf1_{m\in V(a,K)},
 \tag{5}
```

with assignments restricted to the stated support. The factor from $K$ is $O(1/H)$. We prove

```math
 \sum_D\rho(D)\sum_m G(D,m)^2\Big/\prod_j m_j\ll1 .
 \tag{6}
```

This implies the lemma. Indeed $\rho$ is the squarefree conditioning of the prime law on $`(P,T]`$. For the primes in $`(T,Z_H]`$ the product $s$ of the free variables has reference probability $`s^{-1}\prod_{T\lt p\le Z_H}(1-1/p)\gg_R1/s`$ under $\nu$. There are boundedly many ordered factorizations since $`s\le Z_H^k`$ and all its prime factors exceed $T$. Cauchy–Schwarz on the preimages of each valuation vector gives the required bounded squared density from (6).

## 4. Intersections of projections

In the square of (5) use primes on the symbols of the second assignment to the same $D$. In any nonempty intersection

```math
 r'_j/r_j\asymp 2^{K'-K}\quad(1\le j\le k),
 \tag{7}
```

so there are only $O(H)$ exponent pairs per pair of assignments. For $a=a'$ the second estimate of (4) bounds the contribution by

```math
 \ll H^k\sum_D\rho(D)\sum_a\pi_D(a)^2 E F_C(DE)=o(1).
```

Indeed $`\pi_D(a) E\ll H^{-\beta-\gamma\log k} F_C(DE)`$ on the support, with $\beta+\gamma\log k>k$. For nonzero integers of magnitude at most a fixed power of $T$ we have $`F_C(n)\ll(\log H)^{O(1)}`$ by Mertens' prime sum below $H^2$ and the bound $O(H)$ on the number of prime factors above it.

For an edge $`e=\{j,l\}`$ among the free positions define

```math
 d_e=\gcd(E_e,E'_e),\qquad d=\prod_e d_e,\qquad
 L_{j,e}=D_j B_j/E_e,\qquad
 \Delta_e=L_{l,e} L'_{j,e}-L_{j,e} L'_{l,e}.
```

At a prime of $d_e$ the two congruences are binomials on the same two free units. Comparing their coefficient ratios, with the same $c_j,c_l$ in each, gives

```math
 d_e\mid\Delta_e .
 \tag{8}
```

Importantly $\Delta_e$ uses neither $E_e$ nor $E'_e$. Its vanishing is equivalent to $`r'_j/r_j=r'_l/r_l`$. If all these ratios agree, the assignments are equal. For each prime of $D$ its label is recovered from the ratios $r_j/r_l$ since the vector of valuations of $(r_j)_j$ has a single $-1$ and other entries zero. A prime of $E$ has two zero entries at its endpoints and ones elsewhere. This identifies its presence and its label since $k\ge3$. The same description applies to the second assignment.

Suppose $a\ne a'$. Choose an edge $f$ with $\Delta_f\ne0$. The joint version of the box bound is

```math
 \sum_{m\in V(a,K)\cap V(a',K')}\frac1{\prod_j m_j}
 \ll
 \frac{d}{EE'H^{k+2}} F_C(DEE')
 \prod_{\substack{p\mid\Delta_f\\p\nmid DEE'}}(1+C/p).
 \tag{9}
```

Above $P$ the two integrality congruences have rank two at a shared prime with different labels because the pairs have different supports. At a shared prime with identical label they have rank one by (8). This gives integrality density $d/(EE')$. Drop the unit tests at primes of $DEE'$ and the fixed tests up to $P$ for this upper bound. At other primes above $P$ the $k$ coordinates and two forms have distinct hyperplanes unless the two forms are proportional, which forces $p\mid\Delta_f$. This proves (9) by the same sieve.

Consequently (6) will follow if the average of

```math
 d F_C(DEE')\prod_{\substack{p\mid\Delta_f\\p\nmid DEE'}}(1+C/p)
 \tag{10}
```

over the off-diagonal intersections with weights $`\rho(D)\pi_D(a)\pi_D(a')`$ is $`O(H^{-(k-1)})`$. The prefactor is $`H^{2k} O(H) H^{-(k+2)}`$. We retain only necessary conditions for an intersection.

## 5. Coincident ratios and exceptional moduli

Fix $D$ and both labelings of its primes, retaining their conditional probabilities $`k^{-2\omega(D)}`$ in the outer average. Set $E_e=d_e u_e$ and $E'_e=d_e v_e$. Including $d F_C(DEE')$, the remaining weights are bounded by a constant times

```math
 H^{-2\beta} F_{C'}(D)
 \prod_e
 \frac{k^{-2\omega(d_e)} F_{C'}(d_e)}{d_e}
 \frac{k^{-\omega(u_e)} F_{C'}(u_e)}{u_e}
 \frac{k^{-\omega(v_e)} F_{C'}(v_e)}{v_e}.
 \tag{11}
```

This follows by using the formula for $\pi_D$ twice and bounding omitted Euler factors by $1+C'/p$. The product is over $`m_*=\binom{k}{2}`$ edges. In independent upper sums, each $u_e,v_e$ costs $`O(H^{1/k})`$ and each $d_e$ costs $`O(H^{1/k^2})`$ by Euler products on squarefree numbers. Thus (11) has total $`O(H^{m_*/k^2}F_{C'}(D))`$, since $`m_*/k=\beta`$. Factors $F_{C'}(D)$ have bounded expectation by the convergent product with local factors $1+O(1/p^2)$. We can bound the last product in (10) by a power of $\log H$ during the following exclusions.

Take $A_0=10(k+1)^2$. If $\Delta_e\ne0$ and a prime $p>H^{A_0}$ divides $d_e$, hold all factors except this prime fixed. By (8) the prime divides a fixed nonzero integer of magnitude $`T^{O_k(1)}`$ independent of it. The sum of the weights for this prime is $`O_k(H^{1-A_0})`$. Also, if a prime above $`T^{3/5}`$ is shared with different labels it occurs in two factors $u_e,v_{e'}$, costing $`O(\sum_{p>T^{3/5}}p^{-2})`$ after singling it out in both. Both errors times the unrestricted bound are $`o(H^{-(k-1)})`$ on averaging.

**This also eliminates every partial coincidence of ratios.** If a class of equal ratios $r'_j/r_j$ contains two different indices $j,l$, choose $t$ outside the class. There is such a $t$ off the diagonal by Section 4. A prime above $`T^{3/5}`$ in $`E_{\{j,t\}}`$ occurs in the ratio $r_j/r_l$ with nonzero valuation. Hence it occurs in the primed assignment, since $r'_j/r'_l=r_j/r_l$ and it cannot divide $D$. A different label was excluded. With the same label it divides $`d_{\{j,t\}}`$ on an edge with nonzero determinant, also excluded.

Thus all determinants may be assumed nonzero and all primes of $d$ at most $H^{A_0}$. The part with $d>T^{1/10}$ is negligible by inserting the factor $`(d/T^{1/10})^{1/(A_0\log H)}`$ in (11). At these primes $`p^{1/(A_0\log H)}\le e`$, so the changed Euler products cost powers of $\log H$ while the negative power of $T$ beats every power of $H$.

Now fix $f$, for instance $`\{1,2\}`$. Expand the last product in (10) over squarefree $z\mid\Delta_f$ coprime to $DEE'$ with weights $`C^{\omega(z)}/z`$. Terms with $z>T^{1/10}$ are negligible even under the unrestricted bound since their sum is at most
$`T^{-1/10}(1+C)^{\omega(\Delta_f)}=T^{-1/10+o(1)}`$, using $`\omega(n)!\le |n|`$. We are left with $`M=dz\le T^{1/5}`$.

## 6. The logarithmic and congruence savings

For each edge $e$ hold out the unique prime $q_e>T^{3/5}$ of $E_e$. It belongs to $u_e$ by the exclusions. Fix all other factors, including $u_e/q_e$, and fix $z$. We sum over the $q_e$ with weights bounded by constants times $1/q_e$.

In (7), $r'_j/r_j$ is a fixed factor times $`\prod_{e\ni j}q_e/\prod_e q_e`$. The differences of its logarithms from the first one have size $O(1)$. The map from edge logarithms to incident sums has row rank $k$ over the reals. Indeed a row dependence would give vertex weights adding to zero on each edge, and a triangle forces all weights to vanish. Subtracting the first row from the others therefore gives rank $k-1$. For the integer dyadic indices of the primes these are $k-1$ independent conditions up to bounded errors. Fix the indices outside any nonsingular minor. There are only boundedly many possibilities for the remaining indices, so there are $`O(H^{m_*-k+1})`$ boxes.

For each $d_e$ the congruence (8) prescribes a ratio of products of the $q$'s on the two incident stars, omitting the common edge. All factors are units modulo $d_e$. Fixing all but one incident prime other than $q_e$ determines the remaining prime modulo $d_e$. Such a prime exists because $k\ge3$. The condition $z\mid\Delta_f$ gives the same saving modulo $z$. These moduli are pairwise coprime, so there are at most $`\varphi(M)^{m_*-1}`$ admissible tuples of unit classes modulo $M$.

The [progression sieve, equation (10)](../ordinary/second-moment.md#1-elementary-sieving) bounds the sum of reciprocals of primes per unit class in each of these dyadic intervals by $`O(1/(\varphi(M)H))`$. Its hypotheses hold as $M\le T^{1/5}$ and each interval starts above $`T^{3/5}/2`$. The total bound is

```math
 \ll H^{m_*-k+1}\varphi(M)^{m_*-1}(\varphi(M)H)^{-m_*}
 =\frac{1}{H^{k-1}\varphi(M)}.
```

After taking this bound we can drop all remaining restrictions except the prime ranges, squarefreeness and coprimality needed to split $\varphi(M)$. The sums over $u_e/q_e,v_e$ cancel $H^{-2\beta}$ in (11). The sums over $d_e$ and $z$ are now uniformly bounded by Euler products with local factors $1+O(1/p^2)$ thanks to $1/\varphi(M)$. This proves the required estimate for (10), finishes (6) and proves the sampling lemma.
