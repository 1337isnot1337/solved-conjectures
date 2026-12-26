# A degree-uniform lower bound for short cyclic resultants

Let $`P\in\mathbb Z[x]`$ have degree $`n\ge1`$, nonzero constant term, and no root of unity among its roots. Multiplicities are allowed. Write $`h=\log M(P)`$ for its logarithmic Mahler measure and $`R_s=|\mathop{\mathrm{Res}}(P,x^s-1)|`$ for its positive integer cyclic resultant. For every integer $`X\ge n`$,

```math
 \frac1X\sum_{s=X}^{2X-1}\log R_s
 \ \ge\ \frac{3X-1}{2}\,h-Cn(1+h),                                  \tag{DA1}
```

with an absolute constant $`C`$. The upper bound on the same average is $`(3X-1)h/2+n\log 2`$. The estimate applies to every signature, including Salem units, and to nonmonic polynomials. For the monic minimal polynomial of a unit, $`R_s`$ also counts the fixed points of the $`s`$-th power of the companion toral automorphism. [The finite-period upper bound and its local implications](short-period-groups-of-salem-automorphisms.md).

Stewart's Lemma 5 treats the primitive cyclotomic factors individually. Among orders $`s`$ with at most $`k`$ distinct prime divisors and $`s>C(k)n(\log(n+1))^4/(\log\log(n+2))^3`$, it bounds by $`n`$ the number whose primitive cyclotomic norm is at most $`s^n`$. Equation (DA1) averages the full cyclic resultant over all integers in one interval and retains the actual Mahler measure in its leading term. [Stewart, “Exceptional units and cyclic resultants,” Lemma 5, pp. 412–414](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa155-4-05.pdf).

## A truncated logarithm from an integral resultant

Write $`a`$ for the leading coefficient and $`z_1,\ldots,z_n`$ for the roots. Put $`w_i=z_i`$ for $`|z_i|\le1`$ and $`w_i=1/\bar z_i`$ otherwise. Then

```math
 \log R_s=sh+\sum_{i=1}^n\log|1-w_i^s|,
 \qquad h=\log|a|+\sum_i\log^+|z_i|.                                  \tag{DA2}
```

This gives the stated upper bound. Write $`\log^-u=\max(0,-\log u)`$ for $`u>0`$. For positive integers $`b`$ and $`J\ge2`$ define

```math
 T_b(J)=\sum_{i=1}^n\log^-\!\left(J|1-w_i^b|\right).
 \qquad
 T_b(J)\ \le\ \frac{n\log J}{J-1}+\frac{J+1}{3}\,bh .              \tag{DA3}
```

Indeed put $`V_J(t)=\prod_{\ell=1}^{J-1}(1-t^\ell)^{J-\ell}`$, $`B_J=J(J-1)/2`$ and $`d_J=J(J^2-1)/6`$. On the unit circle its modulus is the Vandermonde determinant modulus for $`1,t,\ldots,t^{J-1}`$, bounded by $`J^{J/2}`$ by Hadamard. This extends throughout the disk by the maximum modulus principle. There also $`|1-t^\ell|\le\ell|1-t|`$, giving

```math
 |V_J(t)|\le J^{J/2}\min\{1,(J|1-t|)^{B_J}\}.
```

The resultant of $`P`$ and $`V_J(x^b)`$ is a nonzero integer. After reflecting the exterior roots its absolute value is exactly $`e^{bd_Jh}\prod_i|V_J(w_i^b)|`$. Taking logarithms and dividing by $`B_J`$ proves (DA3), including the leading coefficient contribution for a nonmonic input. [Vandermonde estimate](ramification-weighted-residue-orders.md#the-finite-inequality).

## One denominator for each conjugate

Take $`Q=16X`$. For each $`w_i=\rho_i e^{2\pi\mathrm i\theta_i}`$ choose a reduced fraction $`u_i/b_i`$ with $`1\le b_i\le Q`$ and $`|\theta_i-u_i/b_i|\le1/(b_iQ)`$ by Dirichlet approximation. Representatives of the angles may be taken modulo one. In the following estimates fix one root, suppress its subscript and let $`X\le s<2X`$.

If $`b\nmid s`$, put $`j=\mathop{\mathrm{dist}}(su,b\mathbb Z)\ge1`$. The angular distance $`\|s\theta\|_{\mathbb R/\mathbb Z}`$ is at least $`(j-1/8)/b`$. For $`0\le r\le1`$ one has $`|1-r e^{2\pi\mathrm i t}|\ge2\|t\|_{\mathbb R/\mathbb Z}`$, by minimizing over the radial variable. Each $`j`$ occurs at most $`2(X/b+1)`$ times, since $`u`$ is invertible modulo $`b`$. Hence

```math
 \sum_{\substack{X\le s<2X\\ b\nmid s}}\log^-|1-w^s|
 \le 2(X/b+1)\sum_{1\le j\le b/2}\log(b/j)
 \ll X+b\ll X.                                                        \tag{DA4}
```

For $`b=1`$ the sum is empty. The last estimate uses $`\sum_{j\le b}\log(b/j)\le b`$.

If $`b\mid s`$, write $`k=s/b`$ and $`v=w^b`$. Choose the argument of $`v`$ given by $`2\pi(b\theta-u)`$. Then $`k|\arg v|\le\pi/4`$. The terms $`1,v,\ldots,v^{k-1}`$ belong to one sector of angle at most $`\pi/4`$. Projecting their sum onto its bisector bounds its absolute value below by a constant times $`\sum_{j=0}^{k-1}|v|^j`$. This real sum is at least a constant times $`\min(k,1/(1-|v|))`$, with value $`k`$ when $`|v|=1`$. Since $`1-|v|\le|1-v|`$,

```math
 |1-w^s|=|1-v|\left|\sum_{j=0}^{k-1}v^j\right|
 \ge c\min(1,k|1-w^b|)                                               \tag{DA5}
```

for an absolute $`c>0`$.

## Summing the multiples

Group the roots by their chosen denominator $`b`$. At most $`n`$ different denominators occur. For an occupied $`b<2X`$ put $`J_b=\max(2,\lfloor\sqrt{n/b}\rfloor)`$. Whenever $`b\mid s`$ in the interval, $`J_b\le2k`$, since $`s\ge X\ge n`$ and $`k\ge1`$. By (DA5), the sum of the losses in this group at that $`s`$ is bounded by a constant times its number of roots plus $`T_b(J_b)`$. The latter sum over all conjugates dominates the sum over the group, since each truncated loss is nonnegative. There are at most $`2X/b`$ multiples of $`b`$ in the interval. Counting the additive constants once per root and period, the averaged sum of all losses on multiples is at most

```math
 O(n)+2\sum_{\substack{b<2X\\ b\ {\rm occupied}}}\frac{T_b(J_b)}{b}.
```

For $`b\le n/4`$, $`J_b`$ is comparable to $`\sqrt{n/b}`$ and $`J_b-1\ge J_b/2`$. In (DA3) the sum over even *all* such denominators is bounded by

```math
 C\sqrt n\sum_{b\le n/4}\frac{1+h+\log(n/b)}{\sqrt b}
 \le C' n(1+h).                                                       \tag{DA6}
```

The last estimate follows by integration, or by grouping $`b`$ between successive halvings of $`n`$. For $`b>n/4`$ we have $`J_b=2`$, giving $`T_b(2)/b\le4\log 2+h`$. Here we sum only over the at most $`n`$ occupied denominators, independently of $`X`$. Thus the average sum of the negative parts in (DA2) is at most $`Cn(1+h)`$. Together with (DA4) this proves (DA1).

## The period of the first exponential count

Fix $`\beta>0`$ and $`H>0`$. Among these polynomials with $`0<h\le H`$, the first positive integer $`s`$ with $`\log R_s\ge\beta n`$ satisfies

```math
 c_\beta\,\frac n h\ \le\ s\ \le\ C_{\beta,H}\,\frac n h.            \tag{DA7}
```

For the upper bound choose an integer $`X\ge n`$ for which $`Xh\ge (\beta+C(1+h))n`$. Equation (DA1) gives a qualifying period before $`2X`$. The bound $`h\le H`$ absorbs the lower restriction $`X\ge n`$ and integer rounding, even for $`n=1`$. For the lower bound, $`R_s`$ divides $`R_{js}`$ for every positive integer $`j`$, by multiplicativity of the resultant in its second argument. Applying the Vandermonde upper bound to the resulting product gives

```math
 \frac{\log R_s}{n}\le\frac{\log J}{J-1}
                    +\frac{J+1}{3}\,\frac{sh}{n}.
```

Choose a fixed $`J=J(\beta)`$ making the first term at most $`\beta/2`$. This proves (DA7) with $`c_\beta=3\beta/(2(J+1))`$. In particular a field-independent positive lower bound for Mahler measure in logarithmic units is equivalent, in any bounded-measure range on the stated nontorsion algebraic units, to obtaining $`\log R_s\ge\beta n`$ by $`s\le C_\beta n`$ uniformly. The estimates above determine the waiting time from the actual value of $`h`$. A field-independent upper bound for the waiting time divided by $`n`$ is the remaining issue for Lehmer's conjecture.

## Explicit loss, density of periods and an unconditional horizon

Write $`L_s=\sum_i\log^-|1-w_i^s|`$. For every $`X\ge n`$ the same argument gives
```math
 \frac1X\sum_{s=X}^{2X-1} L_s \le 60n+8nh.                             \tag{DA8}
```
Indeed (DA4) costs at most $`2(X+b)\le34X`$ per root. For (DA5), if $`|v|\ge1-1/k`$ the geometric sum has real part at least $`k/(e\sqrt2)>k/4`$, in the sector based at argument zero. Here $`k=1`$ is immediate. If $`|v|\lt1-1/k`$, then $`1-|v|^k\ge1-e^{-1}`$. Thus one can take $`c=1/4`$ in (DA5).

Use $`J_b=\max(2,\lceil\sqrt{n/b}\rceil)`$, which is at most $`2k`$ for the multiples in question. Their loss per root is at most $`\log8+\log^-(J_b|1-w_i^b|)`$. Their count is at most $`3X/b`$ for $`b<2X`$. For $`b\le n`$, $`J_b-1\ge\sqrt{n/b}/2`$ and $`J_b\le2\sqrt{n/b}`$. Consequently the first summand of (DA3) divided by $`b`$, summed over $`1\le b\le n`$, is at most
```math
 2\sqrt n\int_0^n t^{-1/2}\bigl(\log2+\tfrac12\log(n/t)\bigr)\,dt
 =4(1+\log2)n.
```
The height summand divided by $`b`$ costs at most $`5nh/3`$ there, using $`\sum_{b\le n}b^{-1/2}\le2\sqrt n`$. For $`b>n`$, the at most $`n`$ occupied denominators cost at most $`n\log2+nh`$ in total. Multiplying these sums by three and adding $`34n+n\log8`$ proves (DA8).

For $`0<\epsilon<1`$ and any integer
```math
 X\ge\max\{n,\ 2n(60+8h)/(\epsilon h)\},
```
at least $`(1-\epsilon)X`$ integers $`s\in[X,2X)`$ satisfy $`\log R_s\ge sh/2`$. Indeed a failure requires $`L_s>Xh/2`$ in (DA2), and Markov's inequality applies to (DA8). In particular, with $`X=\lceil n(62+8h)/h\rceil`$, the average of $`\log R_s`$ is at least $`2n`$, so at least one such period has $`R_s\ge e^n`$. In the other direction $`J=2`$ in the finite-period upper bound already gives $`s\ge(1-\log2)n/h`$ for every $`R_s\ge e^n`$.

Dobrowolski's bound now gives an unconditional degree-only consequence. For every nonzero algebraic integer of degree $`n\ge2`$ which is not a root of unity there exists $`s`$ with
```math
 R_s\ge e^n,\qquad
 s\le C_0 n\left(\frac{\log(n+1)}{\log\log(n+2)}\right)^3             \tag{DA9}
```
for an absolute effective $`C_0`$. Indeed $`h\gg(\log\log(n+2)/\log(n+1))^3`$ when $`h\le1`$. The displayed choice of $`X`$ also works when $`h>1`$. This bounds the initial run of $`s`$ for which $`\alpha^s-1`$ is a unit, and gives an exponential norm by the same horizon. Stewart's 2012 Corollary 1 gives an upper bound for the initial run with a fourth power of $`\log(n+1)`$ in the numerator. His 2013 Theorem 1.2 estimates the number of exceptions for individual primitive cyclotomic factors. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401). [Stewart, Corollary 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa155-4-05.pdf). [Stewart, Theorems 1.1–1.3](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf).

In the Salem case, writing $`\ell=\log\lambda`$ and the compact conjugates as $`e^{\pm i\theta_j}`$ gives the exact return count
```math
 R_s=4\sinh^2(s\ell/2)\prod_{j=1}^{n/2-1}4\sin^2(s\theta_j/2).
```
The negative logarithms from the compact conjugates alone, counted separately with multiplicity, have dyadic mean bounded by (DA8). For the torus model the first occurrence of $`e^n`$ fixed points therefore has $`s\ell`$ comparable to $`n`$ whenever $`\ell`$ is bounded. The periods of the quaternionic geodesic packet require separate estimates. The uniform bound on $`s/n`$ for all non-torsion units, equivalently Lehmer's gap, is open.

## The positive operator for the toral fixed-point count

Let $`\alpha`$ range over non-torsion algebraic units. Use the real scalar restriction of $`\mathbb Q(\alpha)`$ with its embedding inner product, given by summing the usual Hermitian products over all embeddings. Multiplication $`C`$ by $`\alpha`$ is normal for this metric. For a positive integer $`b`$ consider the inverse of the positive Gram operator of $`I-C^b`$,
```math
 B_b=\big((I-C^b)^*(I-C^b)\big)^{-1}.
```
Its eigenvalues are $`\nu_i=|1-z_i^b|^{-2}`$ for the conjugates $`z_i`$ of $`\alpha`$. This operator is attached to the toral determinant. The quaternionic period operator acts on a different space.

Suppose $`bh/n\to0`$. Then for each $`t\ge1/4`$,
```math
 \frac1n\#\{i:\nu_i>t\}\ \longrightarrow
 \ \frac2\pi\arcsin\!\left(\frac1{2\sqrt t}\right).
```
Indeed the logarithmic Weil height of $`\alpha^b`$ is $`bh/n`$. Its degree tends to infinity by Northcott's theorem since it is non-torsion. Bilu's equidistribution theorem gives normalized angular Haar measure for its conjugates in the limit. Every conjugate of $`\alpha^b`$ occurs with the same multiplicity in the list $`z_i^b`$, so the limit applies to this list. The boundary of $`|1-z|<1/\sqrt t`$ on the circle has zero Haar mass. Its arc length gives the formula. If $`h\to0`$, this conclusion holds for every choice $`1\le b\le An`$ at every fixed $`A`$. [Bilu's equidistribution theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

The logarithmic tail is uniformly controlled. Since $`|1-z_i^b|\ge|1-w_i^b|`$, (DA3) gives
```math
 \limsup\frac1n\sum_i\log^+(\nu_i/J^2)
 \le \frac{2\log J}{J-1}
```
for every fixed integer $`J\ge2`$. The right side tends to zero. The limiting fraction above $`t`$ decays as $`1/(\pi\sqrt t)`$. Even after removing any $`o(n)`$ eigenvalues, the remaining operator norm and its trace divided by $`n`$ both tend to infinity. For the trace, integrate the limiting tail up to a fixed cutoff, then let the cutoff increase.

These same spectral conclusions occur at zero entropy for an explicit family. Take $`\alpha`$ a primitive $`m`$th root of unity for $`m`$ the product of all primes up to a growing cutoff and $`n=\varphi(m)`$. Here $`m/n\to\infty`$ by the divergence of the sum of prime reciprocals. For $`1\le b\le An`$, the order $`m/\gcd(m,b)\ge m/(An)`$ tends to infinity, giving the same Haar limit. For fixed $`J`$ all the integer resultants with $`V_J(x^b)`$ used in (DA3) are eventually nonzero, since $`Jb<m`$. This proves the same logarithmic tail bound with $`h=0`$. In fact, with $`r=m/\gcd(m,b)>1`$, one has $`\log R_b/n=\log|\Phi_r(1)|/\varphi(r)`$. This tends to zero uniformly on the same window. Here $`r`$ is squarefree, so $`\Phi_r(1)=1`$ unless $`r`$ is prime, in which case the ratio is $`\log r/(r-1)`$. The identity follows by evaluating the cyclotomic product for $`x^r-1`$ at one after canceling $`x-1`$. Thus the limiting spectral law and subexponential short-period counts both occur for exact finite-order transformations.

## Counting orbits of exact period

For a non-torsion algebraic unit, let $`O_s`$ be the number of distinct orbits of the toral automorphism with least period exactly $`s`$. For every fixed $`\beta,H>0`$ and $`0<h\le H`$, the first $`s`$ with $`O_s\ge e^{\beta n}`$ is also comparable to $`n/h`$, with constants depending only on $`\beta,H`$.

Indeed $`O_s\le R_s`$ gives the lower bound in (DA7). To see the upper bound, take $`X=\lceil K n/h\rceil`$ for a constant $`K\ge H`$. By (DA8) at least half of $`X\le s<2X`$ have $`\log R_s\ge3sh/4`$ if $`K\ge8(60+8H)`$. Points whose least period properly divides $`s`$ number at most
```math
 \sum_{d\mid s,\ d \lt s}R_d\ \le\ s\,2^n e^{sh/2},
```
since every proper divisor is at most $`s/2`$. For fixed $`K,H`$, Dobrowolski's bound gives $`\log(2X)=o(n)`$ uniformly as the degree increases. Choose also $`K>4\log2`$ and $`3K/4>\beta`$. For large degree the displayed proper-divisor count is at most $`R_s/2`$ at every one of the selected periods. Thus $`O_s\ge R_s/(2s)\ge e^{\beta n}`$ there. At the finitely many smaller degrees and bounded measure, Northcott leaves finitely many units. For each such unit (DA8) supplies arbitrarily large $`s`$ with $`\log R_s\ge3sh/4`$, and the same subtraction eventually gives the threshold. Enlarging the constant covers them all. These are primitive orbits of an integral torus automorphism.

As a finite check, for Lehmer's polynomial of degree ten the first $`s`$ with $`R_s\ge e^{10}`$ is $`43`$, with $`R_{43}=29929`$. This follows by computing the 43 integer resultants with $`x^s-1`$. The estimates above are written proofs for arbitrary degree.
