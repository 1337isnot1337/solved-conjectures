# Erdős #124: weighted staggered interior digit seeds

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Extends b722abe and 062e7b4: the virtual period can have gaps and the two coefficients need not form a four-digit alphabet. The result bounds omitted progressions at new steps; it does not establish ordinary-space completeness.

## Criterion

Use the admissible D, anchor A={a^e:e∈E}, and L=lcm(E) of b722abe. Choose phases t,k mod L and positive coprime integers u,c. Put F=a^L and

    θ = sum_(e∈E) a^((-t) mod e)/(a^e−1),

with nonnegative remainders. In one virtual period, include a label u·a^j for each e|t+j and a label c·a^j for each e|t+k+j, 0≤j<L. Suppose these unsigned subsums contain an integer interval of endpoint difference w satisfying

    w ≥ F−1,   w/(F−1) > u θ.

Then for every positive modulus q=u a^K±c with K≡k mod L, actual labelled unsigned correction sets of total weight O_D,s,u,c(q) hit every residue. The same holds for divisors of uniformly bounded cofactor. In particular omitted progressions of these steps have uniformly bounded length by 58e6254.

## Proof

Choose M≡t mod L sufficiently large and put m=a^M. In addition to the cutoff restriction M>max_e e(s−1), ensure that the part g of u supported on primes dividing a divides m, and that m>u+1. The rescaling t0=u/g is a unit mod m/g and q, by the prime support of g and gcd(u,c)=1. Pick fixed nonanchor helpers H of total V whose subset sums cover mod m as in b722abe, and denote by C the sum of the nonanchor starting powers weighted by 1/(b−1) after H.

For r periods take Y=m F^r. Use the physical anchor blocks [m,Y) and [a^K m,a^K Y), independently choosing actual labels. In the scaled residue coordinates (multiply by t0), their terms at position j are precisely (m/g) times the low digit u a^j or one of the two signs of the high digit c a^j. For the negative sign, complement the high labels to produce a common additive translate of the positive-template residue image. No negative physical label is used.

In integer virtual units, Minkowski addition of the r dilated period intervals gives a genuine interval of endpoint difference w(F^r−1)/(F−1): at each boundary the width in earlier periods is at least F^i−1 so consecutive translates by F^i meet or abut. Thus the scaled seed covers this interval's residue images with step m/g. Scaled helpers t0H cover all classes mod m/g, and can decrease the resulting consecutive interval endpoint difference by at most t0 V. The resulting difference W therefore satisfies

    g W ≥ (Y−m) w/(F−1) − u V.

The anchor restart cost is C_A(Y)=θY, because log_a Y≡t mod L. Since w/(F−1)>uθ strictly, choose fixed r with W≥t0(C_A(Y)+C). Now append all actual fresh powers x with t0 x<q using the new start Y on anchor rays and the selected helper-free starts on the others. The predecessor mass is ≥x−(C_A(Y)+C) by total reciprocal mass ≥1. Hence the scaled interval always overlaps or abuts its translate by t0 x. At q/t0 the same inequality gives final width ≥q. Undo the unit scaling to obtain full residue coverage.

For large K the shifted block lies above q/t0 and above the unshifted block, so there is no reuse. Its physical weight is O(a^K), and that of the append labels is O(q) by the geometric series on each ray. The fixed helpers and unshifted seed cost O(1). The bounded K exceptions follow from a repeating unit ray at each prime of q. All constants may depend on the chosen period data, D and s.

## Verified new coefficient pairs (one anchor of mass 71/315)

For a=2 and E={3,4,6} (i.e. A={8,16,64}), exact unscaled template intervals, with both endpoints included:

| u | c | K mod 12 | t | interval | θ |
|---|---|---|---|---|---|
| 1 | 5 | 0 | 0 | [301,5237] | 71/315 |
| 1 | 17 | 6 | 0 | [64,4361] | 71/315 |
| 3 | 5 | 1 | 11 | [1584,8569] | 142/315 |
| 5 | 3 | 11 | 0 | [1584,8569] | 71/315 |

No displayed interval is the full convex hull of its digit sumset. To replay the certificate, initialize the integer bitset P=1 and for each labelled period value z apply P←P OR (P<<z). Every bit in the listed interval is set. Each row passes the two width inequalities with F=4096.

In D={5,6,7,8,9,10,16,64} (mass exactly 1), tested the first three rows at cutoffs s=1,2, both signs, and respectively K=12,18,13. Chose the smallest M in phase meeting the cutoff and m>u+1, used smallest available nonanchor labels until the modulo-m bitset was full, and chose the first r paying the prefix cost. Checked distinct labels and full residue coverage by exact circular shifts: 12 cases, 50,823,168 bitset positions. The upper block is still represented by different wraps of q, so this gives no ordinary interval certificate.
