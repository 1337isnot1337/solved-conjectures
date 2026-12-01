# Mean first returns at individual gaps

Count a factorial position $`n`$ only once, at the least positive gap $`h`$ for which $`(n+h)!\equiv n!\pmod p`$ and $`n+h<p`$. Allow $`0\le n<p`$. Let $`C_h(p)`$ be the number of positions counted at gap $`h`$. The full deficit is exactly

```math
p-\# A_p = \sum_{h=1}^{p-1}C_h(p).
```

**Partial theorem.** Let $`\mathbf E_X`$ denote the average over primes between $`X`$ and $`2X`$. For some absolute $`b>0`$,

```math
\mathbf E_X C_h(p) = 1+o(1)
\quad\text{uniformly for}\quad
1\le h\le b\frac{\log\log X}{\log\log\log X}.
```

Under GRH for the single-root fields of the polynomials below and for the rationals, the same holds uniformly for $`1\le h\le X^{1/4-\varepsilon}`$ for every fixed $`\varepsilon>0`$. Each assertion concerns the first return at each individual integer gap, including composite gaps. Counting all colliding pairs would count a start repeatedly.

## Removing earlier returns

Write $`R_h(p)`$ for the number of roots of $`F_h(T)=\prod_{j=1}^h(T+j)-1`$ modulo $`p`$. For $`p>h`$ its roots are exactly the starts of pairs at gap $`h`$. If the first return of a root is earlier, then it is also a root of $`F_i`$ for some $`1\le i<h`$. For monic integer polynomials $`f,g`$ with nonzero resultant, the number of their common roots in the prime field is at most the valuation at $`p`$ of their integer resultant. Indeed the Sylvester matrix modulo $`p`$ has nullity equal to the degree of the polynomial gcd. Its integer Smith form therefore has at least that many invariant factors divisible by $`p`$.

The polynomials $`F_i,F_h`$ are distinct and irreducible. A root of $`F_i`$ is within distance 1 of some integer between $`-i`$ and $`-1`$. Evaluation of $`F_h`$ at those roots gives

```math
\log\lvert\mathop{\mathrm{Res}}(F_i,F_h)\rvert
\le i\log\big((h+1)^h+1\big)\ll ih\log(2h).
```

For each dyadic prime interval, the sum of the valuations of an integer is at most the logarithm of its absolute value divided by $`\log X`$. Consequently

```math
0\le\mathbf E_X(R_h-C_h)
\ll \frac1X\sum_{1\le i\lt h}ih\log(2h)
\ll \frac{h^3\log(2h)}X.
```

This bound counts shared roots with their required multiplicity, even at primes dividing several resultants.

## Mean at one gap

The irreducible degree-$`h`$ polynomial gives a single orbit of roots and a field $`K`$ of degree $`h`$ with $`\log|d_K|\ll h^2\log(2h)`$. The same bound holds for the polynomial discriminant. Outside its prime divisors, $`R_h(p)`$ counts the prime ideals over $`p`$ having residue degree one. For the bad primes the normalized discrepancy is $`O(h^3\log(2h)/X)`$, since the two counts are each bounded by $`h`$.

Under GRH, the [prime ideal estimate](conditional-rate.md) applied to this single field gives

```math
\mathbf E_X R_h
=1+O\left(\frac{h^2\log^4(2X)}{\sqrt X}
             +\frac{h^3\log(2h)}X\right)
```

for $`2\le h\le X^{1/4}`$. Without GRH the [Thorner–Zaman and Stark estimates](unconditional-rate.md) give $`1+o(1)`$ uniformly at the logarithmic cutoff stated above. Those single-field estimates only use the degree and discriminant bound, so apply to all integer degrees. For $`h=1`$ the sole root is 0 and it is always a first return. Subtracting the earlier returns proves the theorem.

In particular, summing through either admissible cutoff $`H`$ gives mean first-return count $`(1+o(1))H`$. These estimates address the short end of the exact sum for the deficit. They give no estimate for the contribution from gaps comparable with $`p`$, and averaging over primes cannot detect all exceptional subsequences.
