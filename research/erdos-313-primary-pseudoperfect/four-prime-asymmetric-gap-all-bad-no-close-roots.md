# All-denominator gap primes: removing the small-excess hypothesis

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This removes A<e from the endpoint valuation classification of [40f0190](four-prime-asymmetric-gap-all-bad-small-excess.md) and [86707cf](four-prime-asymmetric-gap-unequal-root-clusters.md). It applies to gap primes in all three denominators of the even-seed three-quadratic template. These are necessary conditions, not a complete template classification.

Use exponents (a,b,b), 0<b<e=v_l(d) and A=a+2b-e. If A=0 every endpoint valuation is zero. If A>0, at least two normalized quadratics vanish modulo l at 0 (and hence at -d): the derivative identity in the small-excess note rules out precisely one, without a bound on A. A vanishing quadratic F_i has a unique simple l-adic root x_i in the endpoint residue class, because its other reduced root is t_0. Write
```
r_i=v_l(x_i), s_i=v_l(x_i+d), R_i=r_i+s_i.
```
For nonvanishing normalized quadratics set all three quantities zero. The exact endpoint products give sum_i R_i=2A. For two vanishing quadratics set W_ij=v_l(x_i-x_j); set W_ij=0 if one is nonvanishing. Evaluating the identity at x_i gives
```
R_i + sum_{j!=i} W_ij = a+2b-a_i.
```
Call a root close if r_i>=e. Then also s_i>=e, so R_i>=2e. Any other root satisfies r_i=s_i<e, and its distance valuation to a close root is r_i.

## No root can be close

If there are exactly two roots, they must be indices 2,3 (as in the preceding notes). Their equations imply R_2=R_3=A and W_23=a+b-A=e-b. Thus if one were close, both would be close and their distance valuation would be at least e, a contradiction.

Suppose all three vanish. Root 1 is not close because its right side is 2b<2e. When a=b this excludes close roots immediately at every index. When a>b, compare the remaining two roots:
- If both are close, then W_12=W_13=r_1. The first equation gives r_1=b/2, and the two remaining equations give R_2=R_3=A-r_1. Therefore W_23=a+b-A=e-b<e, impossible for two close roots.
- If just one is close, say 3, and r_1!=r_2, then W_12=min(r_1,r_2), W_13=r_1, W_23=r_2. The left side for 3 exceeds the one for 2: its R_3 is larger and W_13>=W_12, while both share W_23. Their required right sides are equal, a contradiction. If r_1=r_2 instead, the first two left sides are equal, since R_1=R_2 and W_13=W_23, but their required right sides 2b and a+b are distinct.

Hence every endpoint valuation is below e and agrees indexwise across the two endpoints, even if their *sum* A is at least e. Substituting R_i=2r_i recovers exactly the previous root-distance system. The old formulas now apply to every A>0 in the all-denominator gap-prime case. For example, if a=b and A>0, the alternatives remain all equal (3 divides e and r_i=b-e/3) or two smaller equal radii (3b/2<e<2b, radii 2b-e,2b-e,e-b). Thus A<=e follows from the necessary formulas. Equality A=e needs the all-equal case e=3b/2, with r_i=e/3 and W_ij=e/3 for every pair. That equality case is impossible at l=3: the three numbers x_i/l^(e/3) would have to occupy distinct nonzero residue classes, but there are only two nonzero classes modulo 3. For a>b, the two-root case still gives A<=2(e-b). For three roots the three alternatives in the unequal-exponent note give the separate bounds A<=3b/2 (all equal), A<=2e-3b/2 (unique minimum), or A<3b/2 (two minima).
