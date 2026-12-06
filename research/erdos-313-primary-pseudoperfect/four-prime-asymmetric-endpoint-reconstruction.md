# Endpoint reconstruction and a quadratic lower bound on excess

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This is for the remaining (1,2,2,2) rational-polynomial branch at an even seed, not arbitrary four-prime extensions. It strengthens the [excess-denominator checkpoint](four-prime-asymmetric-excess-denominator.md).

Write q_i=P_i/A_i with least coefficient denominators A_i, P_i integral, and M=(product A_i)/d. Set C_i=P_i(0), E_i=P_i(-d), using the original variable t. All C_i,E_i are positive odd integers, product C_i=product E_i=M, C_i congruent to E_i mod d, and every C_i differs from its paired E_i (otherwise there is a forbidden centered quadratic). Put
```
P_i = l_i*t(t+d) + B_i*t + C_i,
B_i=(C_i-E_i)/d,   K_i=d*l_i-A_i,
r_i=C_i/E_i.
```
The l_i are positive integers. Differentiating the cleared identity at 0 and -d gives two signed moment constraints:
```
d sum_i(K_i/C_i) = sum_i(1/r_i)-3,
d sum_i(K_i/E_i) = sum_i(r_i)-3.
```
For example, at 0 the product derivative divided by the product is sum_i((d*l_i+B_i)/C_i), and the derivative of D=t(t+d) is d. Hence sum_i((K_i+B_i)/C_i)=0; the endpoint -d has the opposite sign. This proves the displayed equations with no assumptions at other points.

## Two equal endpoint ratios force an extra factor

Suppose r_1=r_2=r=m/n with coprime m,n>0, r!=1. Then r_3=r^(-2), so C_3=n²*c and E_3=m²*c for a positive integer c. Subtract r times the first endpoint moment from the second. The first two unknowns cancel and the third gives
```
d*K_3/C_3 = (5r+r^(-2)-5-r³)/(r^(-2)-r)
          = (r-1)²*(r²+3r+1)/(r²+r+1).
```
It follows that
```
d*K_3 = c*(m-n)²*(m²+3mn+n²)/(m²+mn+n²).
```
Let N=m²+mn+n². It is odd and coprime to mn. In particular its gcd with m²+3mn+n² is 1, since the difference is 2mn. Also gcd(N,(m-n)²) divides 3: the residue at m=n is 3n², and if 3 divides N then m=n mod 3 with 3 not dividing n, and N has valuation exactly one at 3 (expand at m=n+3h). Since d*K_3 is integral, this proves N/gcd(N,3) divides c. Thus two equal ratios entail a substantial extra endpoint factor.

## A lower bound for all excess denominators

After swapping endpoints if needed, take C_1>E_1 and C_2>E_2. There must be a third ratio below 1 since product r_i=1. Both differences are nonzero even multiples of d, so C_1,C_2>=2d+1. If r_1!=r_2, then they cannot both have C_i=2d+1, which would force E_1=E_2=1. Therefore one of these odd C_i is at least 2d+3, and M>= (2d+1)(2d+3).

If r_1=r_2, the preceding extra factor applies with m>n, both odd, so m>=3, N>=13 and c>=5. Thus M>=5(2d+1)², which is larger. In all cases the global necessary bound is
```
M >= (2d+1)(2d+3).
```

## Complete finite reconstruction at prescribed d and M

Enumerate ordered positive endpoint triples with each product M, and triples of denominators with product dM. Retain only the distinct-pair endpoint allocations, congruences, and denominator filters. For each allocation the two endpoint moment equations are two independent linear constraints on the three l_i: the rows (1/C_i) and (1/E_i) cannot be proportional unless all C_i=E_i, since the products are equal. The real solution set is empty or a line. Restrict the line to l_i>0. The leading coefficient in the cleared identity requires
```
sum_i(A_i/l_i)=d.
```
This is strictly convex on that line segment or ray (the second derivative in any nonzero line direction is a sum of positive multiples of squared direction coordinates, and hence positive). It therefore leaves at most two positive real triples, which can be found as roots of a cubic after writing the line in a linear parameter and clearing denominators. Test positive integer roots with least denominators and the full exact polynomial identity. This is exhaustive for the prescribed d,M; unlike a numerical sweep it does not need any independent coefficient-height cutoff. It supplies no uniform upper bound on M, and therefore no general exclusion or solution.
