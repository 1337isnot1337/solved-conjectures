# Polynomial gaps between resets for truncated divisor counts

This is a working proof toward Erdős #257. For an integer $r\ge2$ let $d_r(n)$ count the integers $h$ in $[2,r]$ dividing $n$, and define

```math
 U_r(i)=\sum_{a\ge0}2^{-a-1}d_r(i+a).
```

**Theorem.** There are absolute constants $C,D$ such that every interval of $Cr^D$ consecutive positive integers contains an $i$ with $U_r(i)\le3/4$.

Hong proves a quasi-polynomial upper bound for reset gaps and asks whether the maximum length of a saturated window is polynomial. The following method also gives a polynomial bound on that length. It uses a different prime cutoff for each offset $a$. This makes the sieve most stringent at the offsets carrying most of the weight. [Hong, sections on polynomial certificates and the reset method](https://doi.org/10.5281/zenodo.23287959).

## Small primes and restrictions on larger primes

Choose an absolute integer $A$ later. It suffices to consider arbitrarily large $r$ with $A< T=\lceil\log_2(64r)\rceil$. Put $P=2(T+2)$ and

```math
 M=\prod_{p\le P}p^{1+\lfloor\log_p P\rfloor},
 \qquad y_a=r^{2^{-\max(0,a-A)/2}}\quad(0\le a\le T).
```

The products indexed by $p$ are over primes. Chebyshev's bounds give $\log M=O(P)=O(\log r)$. For $i=1+Mx$, the small-prime part of $i+a$ is exactly $1+a$ for $0\le a\le T$. Indeed each exponent in $M$ exceeds the valuation of $1+a$, and all prime factors of $1+a$ are at most $P$.

For each $P<p\le r$, forbid the residues of $x$ for which $p\mid 1+Mx+a$ for a shift with $p\le y_a$. Call the number of forbidden residues $\nu_p$. They are distinct since $p>T$, and $\nu_p/p<1/2$. Write $V=\prod_{P<p\le r}(1-\nu_p/p)$. Sample $x$ uniformly from the integers in an interval of $X$ consecutive integers that avoid every forbidden residue, with $i$ positive. The next estimate applies uniformly in the starting point.

## A relative counting estimate

For $X\ge r^{D_A}$ with $D_A$ sufficiently large, the number of survivors is at least $0.9 XV$. For every $d\le r$ whose prime divisors exceed $P$, the number of survivors additionally satisfying $d\mid 1+Mx+a$ is at most

```math
 \frac{1.1XV}{d}\prod_{p\mid d}(1-\nu_p/p)^{-1}+O_A(r^{B_A}),
```

where $B_A$ is independent of $D_A$ and $X$. The constants 0.9 and 1.1 can be used for every fixed $A$.

To prove the estimates, divide the primes into shells $r^{2^{-j-1}}<p\le r^{2^{-j}}$, starting at $j=0$ and stopping when the upper endpoint is at most $P$. Each shell has prime reciprocal sum bounded by an absolute constant, by Mertens' estimate, also at the truncated last shell. In shell $j$ one has $\nu_p\le A+2j+3$, by the formula for $y_a$. Thus $s_j=\sum_{p\text{ in shell }j}\nu_p/p\le c(A+j+1)$ with absolute $c$.

In one shell let $I_j$ be the indicator of surviving the shell. Let $H_j$ and $L_j$ be the usual inclusion-exclusion sums truncated at an even $K_j$ and the next odd $K_j+1$, respectively. Bonferroni gives $L_j\le I_j\le H_j$, with $H_j\ge0$. Under independent uniform residues at each prime the shell survival probability $v_j$ is at least $e^{-2s_j}$. The expectation of $H_j-L_j$ is at most $s_j^{K_j+1}/(K_j+1)!$. Take $K_j$ the smallest even integer above $c'(A+j+1)$ for a sufficiently large absolute $c'$. The factorial bound gives

```math
 0\le {\mathbb E}(H_j-L_j)\le 2^{-j-10}v_j.
```

The same bounds hold if any primes are omitted. For all shells together an upper bound on the survival indicator is $\prod H_j$, and a lower bound is

```math
 \prod_j H_j-\sum_j(H_j-L_j)\prod_{b\ne j}H_b.
```

The lower bound follows by telescoping $\prod H_j-\prod I_j$ and using $0\le I_j\le H_j$. Independence across shells in the residue model puts the upper expectation below $1.01V$ and the lower above $0.99V$.

For integers in the interval, expand these polynomials. Each choice of primes and one forbidden class per prime has the independent density in its main term by the Chinese remainder theorem, with counting error at most one. The number of terms, counted with coefficient multiplicity, is at most

```math
 (2+b)\prod_j\big(1+(T+1)r^{2^{-j}}\big)^{K_j+1},
```

where $b=O(\log\log r)$ is the number of shells. In fact each local expansion chooses at most $K_j+1$ primes and a forbidden residue per prime. The logarithm of this bound is $O_A(\log r)$, since $\sum_{j\ge0}(A+j+1)2^{-j}=O_A(1)$ and the terms from $\log(2+T)$ total $O_A((1+\log\log r)^3)$. The interval error is therefore $O_A(r^{B_A})$. Also $V\ge\exp(-O_A((1+\log\log r)^2))$, which is at least $r^{-1}$ for sufficiently large $r$. Enlarging $D_A$ absorbs the error in the lower estimate. For the upper estimate with $d\mid i+a$, drop the primes dividing $d$ from the sieve and add the single class modulo $d$. It is coprime to all remaining sieve primes and has density $1/d$. The term count stays within the same bound. This proves both assertions.

## Bounding the weighted divisor sum

For $a\le A$ all primes in $(P,r]$ have been excluded from $i+a$, so $d_r(i+a)=\tau(1+a)-1$ for large $r$. For $a>A$ put $Y=\max(P,y_a)$. Every divisor of $i+a$ up to $r$ consists of a divisor of $1+a$ and a factor whose primes all exceed $Y$. The factor 1 is allowed. The relative counts above, with $D_A$ large enough also to absorb $r$ error terms after division by $XV$, show that

```math
 {\mathbb E}(1+d_r(i+a))
 \le \tau(1+a)\left(1+2\prod_{Y\lt p\le r}
 \left(1+\frac{(1-\nu_p/p)^{-1}}{p-1}\right)\right).
```

Indeed, sum over the possible rough factors $d\le r$, dropping the product-size restriction only in the reciprocal main term. The Euler product is at most an absolute constant times $\log r/\log Y$. To see this, divide each local factor by $(1-1/p)^{-1}$. The quotient is $1+((1-\nu_p/p)^{-1}-1)/p\le\exp(2\nu_p/p^2)$. The sum of $2\nu_p/p^2$ for $p>P$ is bounded absolutely by $2(T+1)\sum_{n>P}n^{-2}$. Mertens' product estimate handles the remaining factors. In particular the expectation is at most $c_0\tau(1+a)2^{(a-A)/2}$ with an absolute $c_0$ independent of $A$.

The first $A+1$ shifts contribute at most

```math
 \sum_{a\ge0}(\tau(1+a)-1)2^{-a-1}
 =\sum_{h\ge2}(2^h-1)^{-1}\le 2/3.
```

The expected contribution from $A<a\le T$ is at most $c_1(A+2)2^{-A}$ by $\tau(1+a)\le 1+a$. Choose $A$ large enough that this is at most $1/32$. Beyond $T$ the contribution is at most $r2^{-T-1}\le1/128$. The expected sum is less than $3/4$, so at least one survivor works. Since $M$ and $X=\lceil r^{D_A}\rceil$ are polynomial in $r$, every interval of a suitable polynomial length contains such an $i$. For the bounded remaining $r$, the class $i\equiv1\pmod{\mathrm{lcm}(1,\ldots,r)}$ gives $U_r(i)\le2/3$ directly.

## Saturated windows

In Hong's backward cap recursion write $g_{e+1}=\lfloor(r-1)/2\rfloor$ and $g_i=\lfloor(d_r(i)+g_{i+1})/2\rfloor$. At any $i\le e$ it satisfies $g_i\le U_r(i)+r2^{-(e-i+1)}$. If $U_r(i)\le3/4$ and at least $\lceil\log_2(8r)\rceil$ terms remain, then $g_i=0$. A window longer than the theorem's gap plus this many terms therefore cannot have $g_i\ge1$ throughout. Hong's saturated-window characterization gives a polynomial bound for its maximum length. This assertion concerns finite harmonic orders. The application to the actual weights is in [the full-series carry argument](full-series-carries.md).
