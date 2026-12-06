# Two bad denominators outside the gap: a balanced crossing in the unit branch

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns only the even-seed three-quadratic template, and is an all-exponent local classification of endpoint valuations for a prime outside d in exactly two denominators.

Let l be such a prime. The [earlier denominator argument](four-prime-asymmetric-repeated-excess.md) gives equal exponents a>0. Put F=l^a q_1, H=l^a q_2, G=q_3, D=t(t+d), and J=(dG-D)/l^a, integral coefficientwise at l. We have
```
J F H = D G (F+H) + l^a,     G = D/d mod l^a.
```
Here l is outside D(t_0) for the integral seed t_0, by the Gauss argument. At either endpoint 0,-d the total valuation of F H G is exactly 2a. Take X=t-t_0 and reduce modulo l^a. Both F and H vanish at t_0 in this ring, so write F=X f, H=X h there, with f,h of degree at most one. These two polynomials are primitive modulo l because F,H are. Since DG is invertible modulo X², the identity forces F+H=u X² modulo l^a, with scalar u. Canceling the monic X (or X²) gives
```
f+h = u X,      J f h = (u/d) D²      mod l^a.
```

Write j for the coefficient valuation of J. If j>=a, then both endpoint values of G, equal to l^a J/d there, have valuation at least 2a. Their valuation is therefore exactly 2a, and F,H are units at both ends. This is concentration in the good index.

Otherwise u has valuation exactly j, by comparing primitive products in the second congruence. For 0<j<a, modulo l, h=-f, and (J/l^j) f h is a nonzero multiple of D². Because J has degree at most two, f and h must be linear. They have the same root, one of 0,-d, and J/l^j has a double root at the other endpoint. At the shared root of f and h, instead, J/l^j is a unit, so G has valuation a+j at that endpoint. This alone is not contradictory because F and H vanish there. At the **other** endpoint F and H are units, so G must have valuation 2a. To rule the case out one needs a higher-precision test at this other endpoint, not the reduction alone.

## Higher-precision test for 0<j<a

Work modulo l^(a-j) in (J/l^j) f h=(u/l^j d)D². The root of f and that of h both reduce to the same endpoint, say 0. Both have unit leading coefficients, and the leading coefficient of J/l^j is also a unit. By unique coprime monic factor lifting, the product of the monic normalizations of f,h is t² modulo l^(a-j). In particular the sum of their roots is zero in this ring. This gives complementary roots but does not by itself force either root to vanish to more than ceil((a-j)/2); the resulting lower bounds are compatible with the exact endpoint total. Thus the intermediate j branch remains open; the reduction only proves that its two bad indices vanish at the same endpoint modulo l and are units at the other.

## Exact result in the unit-J branch

When j=0, the identity f+h=u X rules out f and h sharing a root at either endpoint modulo l. The multiplicity two of both roots of D² then requires J to vanish at both and have degree two with unit leading coefficient. The two linear f,h have their simple roots at different endpoints. Swap F,H if needed and write their roots as v and -d+w modulo l^a. Hensel lifting the two distinct simple roots of J and comparing the two monic factors of D² now gives
```
J = lambda (t+v)(t+d+w),     v²=w²=0 mod l^a
```
for a unit lambda. Thus at 0, F and J have valuation at least ceil(a/2), and H is a unit. At -d, H and J have the same lower bound, and F is a unit. Because G=l^a J/d at each endpoint and the total is exactly 2a, **a must be even**, say a=2m. At 0 the respective valuations of F,H,G are (m,0,3m); at -d they are (0,m,3m). In words, the good index keeps three quarters of the excess exponent at each endpoint and the remaining quarter crosses between the two bad indices. This allocation holds at every exponent in the unit-J branch.

For a single repeated prime, the concentration branch is excluded globally by the [earlier endpoint obstruction](four-prime-asymmetric-repeated-excess.md): both endpoint triples are pairwise coprime, with at most one index having a same-index common prime. The new crossing result gives a multiple-of-four excess exponent when J is a unit. It does not exclude intermediate J or solve the conjecture.
