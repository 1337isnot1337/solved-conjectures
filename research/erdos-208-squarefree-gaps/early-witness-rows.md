# Earlier witness rows in the first-occurrence bound

Partial result for [Erdős 208, issue 1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204), worker 33 number theory thread. Write

```math
a=(1+\sqrt{13})/6,\qquad L=\log H,\qquad Y=H^a.
```

With the notation of [Narrow phase bins](narrow-phase-bins.md), for sufficiently large $H$ there are at least $m!\exp(-CY/L)$ distinct positive starts of runs of $H$ nonsquarefree numbers at or below

```math
M_{\min}(H)\exp(-cY/L)
```

for absolute positive constants $c,C$. Here the minimum is over products of distinct prime squares covering the offsets by one class per square, and $m$ counts the offsets left by the small squares of a minimizing cover. This improves the earlier logarithmic saving of order $(H/L)^{5/7}$ by using smaller fixed row primes to shorten the character moment. It gives no uniform upper bound on squarefree gaps.

## Fewer rows and a shorter moment

Put $k=\lfloor bY/L\rfloor$, $s=4k$ and $K=\lfloor\exp(20k)\rfloor$ for a small fixed $b>0$. Use the [same witness distribution](witness-product-characters.md#the-witness-distribution). The last $s$ witnesses are replaced by a uniform subset of $s$ primes from a pool of $P\asymp H$ primes bounded by $B\asymp HL$. Their product is $U$ and the new modulus satisfies $M\le4^{8k}M_{\min}(H)$. Inspect just the $R\asymp Y/L$ primes in $[Y,2Y]$. All are fixed witnesses by the prime number theorem since $\sqrt H<Y$ and $2Y=o(HL)$.

Fix $1\le h\le K$ and prescribe one of $H$ equal phase bins per row on any $k$ inspected primes not dividing $h$. The joint indicator $F(U)$ is a product of indicators of $d_i U^{-2}$ modulo $p_i^2$ lying in intervals of at most $p_i^2/H+1$ residues, with $d_i$ a unit. These lengths are at most $p_i$ and are $O(Y^2/H)$. For normalized Fourier coefficients on the product of the unit groups, including the principal character, the [short-interval fourth moment](narrow-phase-bins.md#fourth-moment-for-a-shorter-residue-interval) and Parseval give

```math
\|\widehat F\|_4\le (C L^{1/4}/\sqrt{HY})^k,\qquad
\|\widehat F\|_1\le (CY/\sqrt H)^k.
```

Indeed each local fourth norm is bounded by the square root of the interval length times $O(p_i^{-3/2}L^{1/4})$. Each local mean is $O(1/H)$ by the two-preimage bound, so Cauchy–Schwarz gives the second estimate.

Put $`r=\lceil 2k\log(2Y)/\log B\rceil`$, so the product $Q$ of the inspected $k$ squares is at most $B^r$. Write $z(\chi)$ for the mean of a character on the prime pool. Orthogonality counts pairs of ordered $r$-tuples of pool primes with congruent products. For each first tuple there are at most $1+B^r/Q$ choices of the second product and at most $r!$ orderings per product. Thus

```math
\sum_{\chi\bmod Q}|z(\chi)|^{2r}
\le 2r!(B/P)^r\le 2(CkL)^r.
```

By the [distinct-subset estimate](witness-product-characters.md#character-moments-for-products-of-distinct-primes),

```math
|\mathbb E\chi(U)|\le C_0^s(|z(\chi)|^s+(s/P)^{s/2}).
```

Use Hölder with exponents $4$ and $4/3$ on the first term, since $4s/3\ge2r$ and the means have modulus at most one. Use the sum of absolute coefficients on the second term. After absorbing absolute constants the prescribed probability is at most

```math
\left[\frac{C L^{1/4}}{\sqrt{HY}}(CkL)^{3r/(4k)}\right]^k
+\left[\frac{CY}{\sqrt H}(k/H)^2\right]^k.
```

Both bases tend to zero. In fact $r/k=2a-2a\log L/L+O(1/L)$, and the logarithm of the first base is

```math
(3a^2-a-1)L/2+(1/4-3a^2/2)\log L+O(1).
```

The first coefficient vanishes and the second is negative. The other base is $O(H^{3a-5/2}/L^2)$ with negative power of $H$.

## From bins to starts

At most $\log K/\log Y=o(R)$ inspected primes divide $h$. A bin with at least $R/10$ rows therefore contains at least $R/20$ eligible rows. For $k\le R/40$, counting their $k$-subsets costs a factor at most

```math
H\binom Rk\big/\binom{\lfloor R/20\rfloor}k\le H\,40^k.
```

The union bound over $K$ frequencies tends to zero since both bases tend to zero and $\log H=o(k)$. Fix witnesses avoiding all these events.

At each frequency greedily form $\lfloor R/100\rfloor$ disjoint pairs of inspected phases separated on the circle by at least $1/H$. Early termination would put all remaining phases in an arc of length $2/H$, intersecting at most four bins, which is impossible. Apply the [pair-swap proof](narrow-phase-bins.md#cancellation-from-separated-phase-pairs) to this smaller number of pairs. Before each exposure at least $3H/5-2R/100\ge57H/100$ offsets remain. Each conditional factor is at most $1-c_1$ for an absolute $c_1>0$. Thus the Fourier coefficients of the permutation measure through $K$ are bounded by $\exp(-c_2R)\le\exp(-40k)$ on taking $b$ sufficiently small.

As in the [earlier discrepancy argument](narrow-phase-bins.md#choosing-witnesses-without-heavy-bins), Erdős–Turán now gives discrepancy $O(\exp(-20k))$. An initial arc of sufficiently large constant times this length contains at least a constant times $m!\exp(-20k)$ representatives. They are distinct and nonzero since each large square exceeds $H$ and recovers its assigned positive offset. Their starts are bounded by

```math
O(M\exp(-20k))\le M_{\min}(H)\exp(-(20-8\log 4)k+O(1)).
```

This proves the claim. The saving in the logarithm is still $o(H\log H)$. The argument relies on the linked earlier estimates. It has no independent review or formal verification, and priority is provisional.
