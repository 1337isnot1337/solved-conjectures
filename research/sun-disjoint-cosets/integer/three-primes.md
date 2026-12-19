# A uniform finite reduction for three arbitrary primes

**Written partial theorem, 12 December 2026.** The [problem and source record](README.md) concern Sun’s integer conjecture. The [earlier reduction](../fixed-prime-reduction.md) gives a search bound for a specified finite set of primes. Here the primes themselves can vary.

**Theorem.** There is an effectively computable absolute $D_0$ with the following property. If Sun’s conjecture fails for any family of moduli collectively using at most three primes, it fails for at most $D_0+1$ classes with all moduli dividing $`\mathop{\mathrm{lcm}}(1,\ldots,D_0)`$. More generally, for any fixed finite set of primes, there is an effective bound allowing *one additional arbitrary prime* outside the set.

The cutoff below is very large. We have not performed the finite search, so even the three-prime conjecture is left open. No independent review or Lean verification.

## Setup

For a fixed set of allowed primes, suppose there is a counterexample. Minimize the number $k$ of classes and then the sum of the moduli. Write $S$ for the primes actually used, $s=\lvert S\rvert$, $D$ for the largest pairwise gcd, and $e$ for the number of moduli above $D$. We have $D\ge2$ by the Chinese remainder theorem. Put $U=2+\lceil\log_2 D\rceil$. Then

```math
 k=D+1,\qquad m_i\mid\mathop{\mathrm{lcm}}(1,\ldots,D),\qquad 1\le e\le U^s .
```

Indeed one can keep just $D+1$ classes and clip the moduli as in the [uncovered-set proof](README.md). Moduli exceeding $D$ are distinct and each exponent has fewer than $U$ choices. If none exceeded $D$, counting densities would suffice. For each $0<\delta<1$ the number of classes whose modulus lies outside $[(1-\delta)D,D]$ is at most

```math
 e(1+1/\delta).
 \tag{1}
```

This follows by summing $D/m_i-1$ over the moduli at most $D$. The sum is at most $e-1$.

We first prove a packing lemma for a family concentrated near $D$. The lemma uses minimality for the allowed set of primes, so in its applications it is important to minimize before imposing any size comparisons between primes.

## Packing into a short list of moduli

Suppose all but at most $H$ classes use a specified list of distinct moduli, called the list below. Here $H\ge1$ is an integer. Each listed modulus $M$ occurs, and

```math
 (1-\epsilon)D\le M\le D,\qquad
 D>4H^s,\qquad 0\le\epsilon<1/(4H^s).
 \tag{2}
```

We show that neither of the following situations can occur.

1. The list consists of $D$ alone.
2. There is a prime $R\in S$ with $R>32H^8$. The listed moduli have distinct $R$-exponents. When ordered by increasing $R$-exponent, the exponents of every other prime are each monotone, in either direction. The numerical values of $M$ are strictly monotone in this order.

### Filling the complement

Let $F$ be the complement of the listed classes and $f$ its indicator. If $h$ classes are off the list, then $W=D\mu(F)\le h-1\lt H$ by counting the $k-h$ listed classes. We must have $h>0$ and $F$ nonempty. We claim that $F$ can be partitioned into at most $H$ new classes of the listed moduli. For the first situation this is immediate.

In the second situation, use the digit representation from the [uncovered-set proof](README.md), with just the $R$-digits as large digits and all other coordinates collected as $z$. The support and majority arguments there apply unchanged to the sum of weight at most $D$ expressing $f$. Here we have subtracted just the listed classes from 1. In particular fixing any collection of $R$-digits at their defaults leaves mean at most $W/D$.

Take one coefficient $`h_{A,b}(z)`$ in the same subset expansion, with $a=\lvert A\rvert$ and $d=R^a$. We have

```math
 \mathbb E_z\,\lvert h_{A,b}(z)\rvert\le dW/D.
 \tag{3}
```

In fact fix every $R$-digit outside $A$ to its default. At each $z$, the absolute value is at most the sum of $f$ over the $2^a$ assignments appearing in the difference. These are distinct, so the sum over all $d$ assignments is at least as large. A nonzero coefficient requires $d\le D$.

Only terms fixing every digit of $A$ can survive. A term fixing exactly $a$ initial $R$-digits can therefore contribute only for $A$ the initial segment of length $a$, and there is at most one listed modulus $M$ with this exponent. For $a=0$ the constant 1 can be included with this part, even in the absence of such a modulus. All terms with higher $R$-exponent give a sum on $z$ of weight at most $D/(Rd)$.

If the matching modulus is absent or the segment is not initial, the coefficient vanishes. For $a>0$ this follows directly from (3), integrality and the support bound $Rd/D$. For $a=0$ with no matching modulus, all listed terms have higher exponent. The constant 1 also has weight at most $D/R$ since $R\le D$.

Otherwise write $M=dt$. The terms of exponent $a$ are invariant under translation of $z$ by $t$, using the Chinese remainder identification of $z$ with residues modulo the part of the common period prime to $R$. The difference of the coefficient and its translate therefore has weight at most $D/(Rd)$. Its support has measure at most $2dW/D$ by (3) and integrality. Since $R>2W$ the difference vanishes. This proves that the **entire coefficient** is constant modulo $t$, even when the higher-exponent terms involve incomparable moduli.

The final coefficient argument of the [uncovered-set proof](README.md) now applies. A value outside $`\{0,1\}`$ on one class modulo $t$ would force some proper subassignment to have value 1 at each of its points. Its majority labels would give restricted mean greater than $W/(dt)\ge W/D$. Hence every coefficient is Boolean. The nonzero pieces of the expansion are disjoint classes of modulus $dt=M$ as claimed. Each costs at least one unit of $W$.

### Classes meeting only one modulus

Call the new classes in $F$ tiles. Let $K_M$ be the number of tiles of modulus $M$ and $K$ the sum of the $K_M$. Fix $M$ and consider the off-list classes meeting tiles of just this modulus. Each lies in their union. For any such class of modulus $m$,

```math
 M/\gcd(M,m)\le K_M\le H,
```

since the left side counts all residues it meets modulo $M$. Hence all such $m$ are divisible by

```math
 c=\frac{M}{\gcd(M,\mathop{\mathrm{lcm}}(1,\ldots,H))}
 \ \ge\ \frac M{H^s}.
```

The denominator uses only primes of $S$, with each prime power at most $H$. By (2), $c>1$ and $D-M<c$.

Work in any residue modulo $c$. Keep the classes under consideration there, and add all the modulus-$`M`$ cells there that are **not** tiles of this modulus. These additions are disjoint from the retained classes. On identifying the residue with the integers, the moduli divide down by $c$. The pairwise gcds are at most $D/c$ and only allowed primes occur. If the count exceeded $`\lfloor D/c\rfloor=M/c`$, keeping $M/c+1$ of them would give a smaller counterexample. So the number retained is at most the number of tiles there. Summing proves the bound $K_M$. Over the whole list this accounts for at most $K$ classes.

### Classes meeting more than one modulus

Suppose the list in the second situation has $l$ members. An off-list class meeting tiles of more than one modulus gives positive mass to at least two different moduli even if we ignore individual intersections of relative measure below $1/(2H^2)$. In detail, on a class of modulus $m$ every nonempty intersection with an $M$-tile has relative measure $\gcd(m,M)/M$. Ignored intersections total less than or equal to $1/(2H)$. If only one modulus survives, its common denominator $M/\gcd(m,M)$ is at most $2H$, because at most $H$ tiles supply at least $1/2$ of the mass. A positive remainder then has size at least $1/(2H)$. In the case of a positive remainder the ignored total is strictly smaller than this, a contradiction.

In the order by $R$-exponent, mark the interval from the first to the last surviving position. It spans at least one gap. For its endpoint moduli $A,B$,

```math
 \frac{\mathop{\mathrm{lcm}}(A,B)}
 {\gcd(\mathop{\mathrm{lcm}}(A,B),m)}\le (2H^2)^2.
```

Indeed the missing factors in the lcm divide the product of the missing factors at the two ends. Every intervening modulus divides this lcm by coordinatewise monotonicity.

Two such intervals cannot span the same gap. Let $T$ be the lcm of the two consecutive moduli bounding a common gap. It is at least $(1-\epsilon)DR$, using the larger $R$-exponent together with the modulus of smaller exponent. Each of the two off-list moduli contains all but a factor of at most $4H^4$ of $T$. Their gcd is therefore at least $T/(16H^8)>D$. This proves that at most $l-1$ off-list classes meet more than one modulus.

### Paying for the gaps in an exact covering

The listed classes and the tiles together partition all residues. Order the different moduli numerically as $M_1<\cdots<M_l$, reversing the previous order if necessary. Let $\mu_j$ be the total density of classes of modulus $M_j$ in this partition. Then

```math
 D-\sum_j M_j\mu_j
 =D-M_l+\sum_{i=1}^{l-1}(M_{i+1}-M_i)\sum_{j\le i}\mu_j
 \ \ge\ l-1.
```

For the inequality, the indicator of the union up to position $i$ has period dividing the lcm of the first $i$ moduli, and also the lcm of the remaining moduli by taking the complement. Its period divides their gcd, which is exactly $\gcd(M_i,M_{i+1})$ by monotonicity of each exponent. The indicator is nonzero. Its mean is at least $1/\gcd(M_i,M_{i+1})$, and the gap is a positive multiple of this gcd.

Since $\sum_j M_j\mu_j=k-h+K$ counts the partition classes, the last display and $h\le K+l-1$ give $k\le D$, a contradiction. This includes the single-modulus situation with $l=1$.

## Isolating one unrestricted prime

Let $R$ be the largest prime in $S$. Define

```math
 Y=(2+2\cdot 30^{s+3}(s+1)^5)
       (1+\log(4U^2))
       \prod_{p\in S\setminus\{R\}}\max(1,\log p).
```

We prove the following bound on a minimal counterexample.

```math
 \log D\le 10^4(s+1)^4 Y^2 .
 \tag{4}
```

We use [Matveev’s theorem](https://doi.org/10.1070/IM2000v064n06ABEH000314) in the [multiplicative form of Theorem 2.1 here](https://pure.mpg.de/rest/items/item_3257551_3/component/file_3279391/content#page=2). For a product of powers of the smaller primes, with integer exponents bounded by $4U^2$ in absolute value, the distance from 1 is either zero or greater than $\exp(-Y)$. With $R$ included the lower bound becomes $\exp(-Y\max(1,\log R))$. Indeed the field is rational, the heights are $\log p$, one can omit zero exponents, and the coefficient in $Y$ dominates $1.4\cdot30^{j+3}j^{4.5}$ for $1\le j\le s$. An empty product is 1. All logs without a base are natural.

Suppose (4) fails. We have $Y>1+\log(4U^2)$. First note that if no modulus strictly below $D$ lies within relative distance

```math
 \rho=\exp(-100(s+1)^2Y^2)
```

of $D$, we are in the single-modulus situation. Indeed by (1) the number of moduli different from $D$ is at most $H=\lceil U^s(1+1/\rho)\rceil$. Then $\log H\le 103(s+1)^2Y^2$, so $D>4H^s$. Thus $D$ occurs and (2) applies with $\epsilon=0$. This is impossible. In this argument a distance exactly $\rho$ can also be counted outside by the same density estimate (1).

Consequently $\log R>100(s+1)^2Y$. Otherwise Matveev’s bound with $R$ included gives just this exclusion, applied to each $m_i/D$ with $m_i<D$. Here $D$ itself is supported on $S$ since it is a gcd.

Put

```math
 \Delta=\exp(-4Y),\qquad
 \eta=\exp(-20(s+1)^2Y).
```

We will use a modulus $`M_*`$ with $`0<1-M_*/D<\eta`$. Its existence follows from the single-modulus argument because $\rho<\eta$.

Consider any used modulus $M$ in $[(1-\Delta)D,D]$. Write

```math
 u(M)=v_R(M)-v_R(D),\qquad u_*=u(M_*).
```

Here $`u_*\ne0`$ since otherwise the smaller-primes bound already separates $`M_*/D`$ from 1. The rational number

```math
 (M/D)^{u_*}(M_*/D)^{-u(M)}
```

uses no $R$, and all its prime exponents have magnitude at most $2U^2$. Its logarithm has magnitude at most $4U\Delta$, so its distance from 1 is at most $8U\Delta<\exp(-Y)$. It must equal 1. By unique factorization,

```math
 v_p(M)-v_p(D)
   =\frac{u(M)}{u_*}\bigl(v_p(M_*)-v_p(D)\bigr)
 \quad(p\in S).
```

Thus distinct moduli in the interval have distinct $R$-exponents, and every exponent is monotone in that ordering. The numerical values are strictly monotone as well, by the same relation for logarithms. Moreover $1-M/D\le\lvert\log(M/D)\rvert\le2U\eta$.

Take this list in the second situation of the packing lemma, with

```math
 H=\lceil U^s(1+1/\Delta)\rceil,\qquad \epsilon=2U\eta .
```

The number off the list is at most $H$ by (1). We have $\log H\le(s+6)Y$, so $R>32H^8$, $D>4H^s$ and $4\epsilon H^s<1$ by the bounds above. The lemma contradicts minimality and proves (4).

## Consequences and effectivity

If all but at most one of the primes belong to a fixed finite set, the product defining $Y$ is bounded by a constant times $1+\log U$, even if the extra prime is smaller than the largest fixed prime. This follows by replacing the extra factor in the product by the omitted larger one. Hence (4) is an effective upper bound on $D$ depending only on the fixed set.

For at most three arbitrary primes the [uncovered-set theorem](README.md) gives at least two distinct primes at most $2(e-1)\le2U^3$ in a counterexample. Thus every factor in the product for $Y$ comes from a prime at most $2U^3$. We obtain

```math
 \log D\le C(1+\log U)^6
```

for an effective absolute constant $C$. For instance one may use $`C=10^4\cdot4^4\bigl((2+2\cdot30^6\cdot4^5)4\cdot4^2\bigr)^2`$, since the logarithmic factors are each at most $4(1+\log U)$.

For an explicit procedure, take $n=\lceil\log_2D\rceil$. Bound $n$ by increasing it from 256 until $(n-1)\log 2>C(1+\log(2+n))^6$. The ratio of the two sides is increasing from 256 onwards by differentiation. One may use strict rational interval bounds and skip a comparison that does not separate. Taking $D_0=2^n$ then suffices. The same procedure works with a constant depending on the fixed set in the preceding case. The initial clipping and the bound on $k$ now leave a finite search over moduli and residues, retaining the specified prime restriction and allowing repeated moduli.
