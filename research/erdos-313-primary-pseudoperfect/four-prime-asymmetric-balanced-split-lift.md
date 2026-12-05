# Split-prime endpoint valuations balance at every exponent

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). The scope is the even-seed (1,2,2,2) identity. This note strengthens the single-bad-denominator part of the [repeated-excess classification](four-prime-asymmetric-repeated-excess.md).

Let l be an odd prime outside d, appearing in just one least coefficient denominator A_3 to exponent a>0. Put F=l^a q_3, G=q_1, H=q_2 and D=t(t+d). The established primitive-polynomial argument shows that dGH-D(G+H) is coefficientwise divisible by l^a, and that F is a unit at both endpoints 0,-d. Thus the two good values have total valuation exactly a at each endpoint. Assume the split case: both dG-D and dH-D reduce to nonzero multiples of D modulo l.

Work in R=Z/l^a Z. Then
```
(dG-D)(dH-D)=D² .
```
Both factors have unit leading coefficient, so each admits a unique split into monic linear factors lifting t and t+d, by Hensel lifting each simple root. Write their roots as u,-d+v and u',-d+v', respectively. The monic factor of the product reducing to t² must be t², and the one reducing to (t+d)² must be (t+d)²: uniqueness of coprime monic factor lifting applies even when each of the two separate factors has a double root. Therefore u'=-u, v'=-v and u²=v²=0 in R. With kappa a unit the factors are
```
dG-D = kappa*(t-u)*(t+d-v),
dH-D = kappa^(-1)*(t+u)*(t+d+v).
```
Consequently u,v are multiples of l^ceil(a/2), and the four good endpoint values are divisible by this same power. Their pairwise valuations at an endpoint sum exactly to a. It follows that **a=2m is even and every good endpoint value has valuation exactly m**. No one-bad-denominator split with an odd exponent is possible, independent of size. The complementary (non-split) one-bad case still holds at any exponent: reduction in (dG-D)(dH-D)=D² allocates t² to one factor and (t+d)² to the other, giving precisely one good value with valuation a at each endpoint, at different indices.

## Cubic test lifts to l^m

The root description implies G=rD, H=sD modulo l^m. In the same way as in the [first cubic test](four-prime-asymmetric-split-cubic.md), P_3 divides 1+rho D³ in (Z/l^m Z)[t], with rho=rs a unit. Suppose l=2 mod 3 and P_3 is quadratic modulo l. Use the exact integral specialization at t_0 to put U=D(t_0); then 1+rho U³=0 modulo l^m. The factor D²+UD+U² is coprime to D-U modulo l, and P_3 modulo l is a multiple of D-U. Therefore this other factor is invertible in the quotient by the monic normalization of P_3 modulo l^m (lift the inverse from modulo l by the nilpotent geometric series). It follows that the monic normalization of P_3 is D-U already modulo l^m, not merely modulo l. In particular l^m divides C_3-E_3, and L_3³=rho C_3³ modulo l^m.

## Exact finite check for one repeated prime, all exponents in this slice

Suppose M=l^a S, with S squarefree, l not dividing dS and l occurring in just one denominator. The complementary allocation is excluded by the earlier endpoint obstruction: each endpoint triple is internally pairwise coprime and there is no same-index common prime. Thus only the balanced split remains. Set U=l^m, so C=(U c_1,U c_2,c_3), E=(U e_1,U e_2,e_3). The [squarefree-core reconstruction](four-prime-asymmetric-squarefree-core-test.md) now goes through with U in place of l. Its two rational unknowns dK_i/U have reduced denominator **exactly U**: at the good indices K_i=dL_i-A_i is a unit because the leading coefficient of d q_i-D is a unit at l. The common denominator, if an odd prime power, recovers both l and m; reject if l divides dS. In the denominator allocation step put all of U² on A_3 rather than only a square of a prime.

I reran the exact endpoint/leading-equation check over all 1,213 odd squarefree cores 3<=S<=3000. The core S=1 is immediately excluded by its equal third endpoints. The scan included 59,304 oriented allocations and 456,104 k values before linear-system checks. After endpoint congruences there were 150,428 gap/prime records, including 1,372 with m>1. There were 153,400 allocations of coefficient denominators and zero leading-equation survivors. This check also retains the previous exponent-two gap-prime checks; it makes no claim for higher exponents at gap primes, higher exponents with two or three bad denominators, or untested S.
