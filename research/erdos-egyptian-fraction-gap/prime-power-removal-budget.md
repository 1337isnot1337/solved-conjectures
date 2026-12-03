# A separate scale budget for small-base prime-power removal

Partial research for Erdős #287, issue #238. This replaces the appeal to the broad divisor maximum (11) at the prime-power discard in [Peng, §5.1, p. 12](https://hexagonmath.org/pdf/2612.00039v1#page=12). No new denominator cutoff follows.

Fix the data in Theorem 5.1 of the preprint, one normalized main-modulus convolution (or the normalized full weight if it satisfies the same pointwise bound), and an integer h in [2,x]. Put v=log x and assume 2<=F<=x, k>=3, v>1. Let
```
 L0(h)=Bh-A,        Li(h)=Ai h+Aj-Ai  (i not j,l).
```
Here A/B=1-Aj/Al in lowest terms, B>0. Both B and |A| are at most F, and L0 is positive; each Li is positive. Their values are at most x^3. Away from primes dividing F the root classes of all these lines are distinct and units. In particular for this *fixed h*, a prime divisor of the auxiliary product chooses one label only. There is no (k-2)^omega(q) factor in the actual-column modulus count at h.

Let W(h) be the sum of absolute q,t weights on the congruences containing h. The q,t are squarefree and coprime to F; their coefficient bounds are 4^omega(q), 2^(J omega(t)). A single bounded convolution has the same t bound when r and s are coprime: if it is necessary to expand into ordered factorizations t=rs first, replace J by J+1 to pay their number. Removing all size and support cutoffs only enlarges the weight, giving
```
 W(h) <= 5^omega_F(product_i Li(h)) * (1+2^J)^omega_F(L0(h)),
```
where omega_F counts distinct primes not dividing F. This is just the independent absent/present choice at each eligible prime; the two prime sets are disjoint. Any already-fixed original class condition may be dropped for the upper bound.

For any positive integer b <= x^(3d), splitting its prime divisors at sqrt(v) gives
```
 omega(b) <= sqrt(v) + 6d v/log(v).
```
Consequently write D=log(5)+log(1+2^J) and E=6[(k-2)log 5+log(1+2^J)]. Then
```
 log W(h) <= D sqrt(v) + E v/log(v).
```
For any fixed ε>0, it suffices that v>1, v >= (2D/ε)^2 and log v >= 2E/ε to pay W(h)<=x^ε. This is linear in k for log v with J fixed, instead of requiring the literal global (11).

A discarded prime power has prime base <=exp(v^(1/4)); there are at most exp(v^(1/4))(1+v/log 2) possibilities even counting the exponent-one terms. Their weighted contribution to the von Mangoldt sum is therefore at most `x^ε v (1+v/log 2) exp(v^(1/4))` in one such normalized block. This is much smaller than x for fixed ε<1. This count does not apply to the comparison column with free root choices.

## Other scale constraints

The weighted determinant and spectral multiplicity notes replace different uses of (11). This one still costs log v of order k, because the product of the k-2 auxiliary lines grows with k. The issue of multiple convolutions and the intermediate scale for endpoint and mixed-term errors are separate. In particular, the physical lemma contains (8) and (10) as independent starting conditions; none can be removed by changing only this estimate. Even the previously reduced occupancy dimension is enormous. The unenumerated finite range remains.

## Exact arithmetic check

For slopes 1 through k, k=3..10, use F=k!, every distinct ordered (j,l), and h=2..33. With t weight 8 per prime and q weight 4 per prime, unrestricted squarefree divisor enumeration matched the factored expression exactly at all 10,496 positions, over 876,671 q,t records. The eligible prime sets were disjoint in all tests; 6,879 positions had at least two auxiliary primes and one main prime. Products and weighted sums were checked in exact integer arithmetic.
