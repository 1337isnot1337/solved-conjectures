# Repeated-prime allocations and the one-collision obstruction

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This strengthens the [squarefree-excess closure](four-prime-asymmetric-squarefree-excess-closure.md) for the even-seed (1,2,2,2) polynomial branch. It does not settle general nonsquarefree excess.

## Only one repeated index is still impossible if the endpoint triples are pairwise coprime

Use the earlier C_i,E_i,A_i,K_i and endpoint derivative moments. Assume each of the triples C and E is internally pairwise coprime, but allow g_i=gcd(C_i,E_i)>1. Put c_i=C_i/g_i, e_i=E_i/g_i. The derivative congruences still give
```
d*K_i=C_i+E_i+lcm(C_i,E_i)*z_i
      =g_i*(c_i+e_i+c_i*e_i*z_i),   z_i an integer.
sum_i c_i*z_i = sum_i e_i*z_i = -6.
```
At a negative index positivity forces z_i=-1 and at least one of c_i,e_i equal to 1. Then d*K_i=g_i. There must be at least two negative indices: if there were one, the two sums would require c_i>=6 and e_i>=6. If at most one g_i is nontrivial, a negative index with g_i=1 forces d=1 and K_i=1. As in the squarefree argument, there can be at most one such negative index, since its contribution to the leading sum is A_i/(A_i+1)>=1/2. Thus exactly two indices are negative and one of them is the unique nontrivial-g_i index.

The two negative indices have opposite reduced endpoint shapes, say (c_1,e_1)=(1,b) and (c_2,e_2)=(a,1); if their 1's were on the same side that side's sum would be >=-2. Put z=z_3>=0. The two sums give a=5+z*c_3, b=5+z*e_3. Since product c_i=product e_i, we get (5+z*c_3)*c_3=(5+z*e_3)*e_3. The positive function x→5x+z*x² is strictly increasing, so c_3=e_3 and C_3=E_3. This gives a forbidden centered quadratic. Therefore a surviving template must either split a prime between two entries at at least one endpoint, or have cross-endpoint common primes at two different indices.

## A prime of multiplicity two in M: precise allocation patterns

Let l^2 exactly divide M, and first assume l does not divide d. Then l is coprime to the seed product D0 (as before). The sum of the coefficient-denominator exponents at l is 2, so the only patterns are (2,0,0) and (1,1,0).

**One bad denominator, exponent a.** More generally, suppose only q_1 has coefficient denominator at l, of exponent a, and let F=l^a*q_1, G=q_2, H=q_3. The exact equation is
```
F*[dGH-D(G+H)] = l^a*(1+DGH).
```
Taking Gauss valuations, the bracket has valuation a. Evaluating at either root of D shows F is a unit there (the bracket is divisible by l^a there and the product equals l^a). For l not dividing d, the good polynomials therefore have total endpoint valuation a at each endpoint, and their reductions obey (dG-D)(dH-D)=D². If the reductions are complementary, the entire exponent is concentrated in one good index at each endpoint, with different indices. If both factors are proportional to D, both G,H vanish at both endpoints. For a=2 this gives exponent one in each of the two good indices at both endpoints, with F always a unit.

**Two bad denominators.** In fact outside d their exponents must agree. To see this, let exponents a>=b>0, F=l^a*q_1, H=l^b*q_2, G=q_3. Reduction first gives G=D/d modulo l, and the exact identity
```
(dG-D)*F*H = D*G*(l^b*F+l^a*H)+l^(a+b)
```
forces l^b to divide every coefficient of dG-D, by primitivity of F*H. Put J=(dG-D)/l^b. If a>b, reducing and canceling F gives J*H=D²/d; but H vanishes at t0 modulo l where D is a unit. Thus a=b. For a=b the reduction instead gives
```
d*J/D² = 1/F+1/H  in F_l(t).
```
At either root of D each F,H has at most a simple zero since both already vanish at nonzero t0, distinct from either root of D. Thus J is divisible by D modulo l. In particular at both endpoints G's valuation is at least a+1. For a=1 the endpoint total must be 2, so the entire exponent is on the single good index at both endpoints and F,H are units there. Also, if J were not zero modulo l, then J=kappa*D for a nonzero kappa and the equation factors as (d*kappa*F-D)(d*kappa*H-D)=D². The two factors cannot both be proportional to D because F,H vanish at t0. Complementary allocation would then put F or H zero at one endpoint, impossible at total valuation 2. Hence J=0 modulo l and G=D/d modulo l² in this case.

**If l divides d.** Let e be its exponent in d. When b=0 in the gap-prime denominator lemma, a=e+2 and the same Gauss argument shows F is a unit at both endpoints. The two good constants both vanish modulo l and their endpoint valuations sum to 2, so they are both one at both endpoints. When b>0, all primitive normalized polynomials vanish at t0 modulo l, and the total valuation at each endpoint is 2. If it were concentrated in one polynomial, that polynomial would have a simple zero at 0 modulo l (its other root is t0), and the derivative of the product at 0 would be a unit. The derivative of the cleared identity, after dividing by d, is divisible by l, contradiction. Thus there are two exponents one at 0, and the same indices occur at -d because l divides d. The valuation total 2 then gives exponent one at each.

In particular if M has only one repeated prime and it occurs exactly twice, all the other primes have the complementary simple allocation. The complementary exponent-two case and the same-index concentrated exponent-two case are both excluded by the global obstruction above. Only the two-index split at both endpoints can survive: outside d it must come from a single bad denominator of exponent two, with both good polynomials proportional to D modulo l. No claim excludes this split case.
