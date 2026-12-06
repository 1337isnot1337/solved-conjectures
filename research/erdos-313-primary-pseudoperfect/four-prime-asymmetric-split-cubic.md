# A cubic residue test for split denominator primes

Partial work on [Erdős #313](https://www.erdosproblems.com/313) and [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207), in the even-seed three-quadratic branch. This is a necessary local condition, not a classification or an infinitude result.

Write D=t(t+d), q_i=P_i/A_i with least positive coefficient denominators, P_i=L_i D+B_i t+C_i and E_i=P_i(-d). Suppose l is an odd prime outside d that occurs in exactly one denominator, say A_3, to any exponent a>0, and that its two good quadratics have the split reduction q_1=rD, q_2=sD modulo l. In particular this is the surviving case of a=2 outside d in the [single-squared-prime slice](four-prime-asymmetric-squarefree-core-test.md). Assume a specialization at the admissible seed t_0 (all three q_i(t_0) integers). We have l outside D(t_0), as established by the Gauss argument.

Put F=l^a q_3 and G=q_1, H=q_2. The integral-coefficient identity at l is
```
F * (dGH-D(G+H))/l^a = 1+DGH .
```
The quotient is integral coefficientwise by primitivity of F. Thus, reducing and replacing F by its unit multiple P_3, we obtain
```
P_3 | 1+rho*D^3    in F_l[t],    rho=r*s.
```
Unlike a residue test at a single seed, this requires a polynomial factor. Since P_3(t_0)=0, substitution shows rho is nonzero and D(t_0)^3=-1/rho. In particular r=L_1/A_1 and s=L_2/A_2 are units modulo l. The same divisibility holds at every such split prime even when the excess contains several repeats.

## Complete list of possible local shapes when l=2 mod 3

Let U be the unique cube root of -1/rho in F_l. The factor D-U contains every rational root of the cubic-in-D polynomial. The other factor is coprime to D-U: at D=U it takes the nonzero value 3U². Here l>=5. Reduction of P_3 has a rational root t_0, hence is nonconstant. If it has degree two it splits (counting multiplicities) because it has a rational root; any second root also lies on D=U, with the ramified double root allowed only when D-U itself has multiplicity two. Therefore there are just two cases:
- **Linear:** L_3=0 mod l and C_3 != E_3 mod l. The seed is fixed modulo l, t_0=-d C_3/(C_3-E_3). In particular `1+rho*(d²*C_3*E_3/(C_3-E_3)²)^3=0 mod l`.
- **Quadratic:** P_3=L_3(D-U) mod l. Hence `C_3=E_3 mod l` and `L_3³=rho*C_3³ mod l`. Also `d²-4*C_3/L_3` must be a square (zero allowed) since the seed is a rational root. 

For l=1 mod 3 the same two possibilities may occur, but there is a third: P_3 has distinct roots t,z with D(z)/D(t) a nontrivial cube root of unity. For example l=7, d=1, r=3, s=5, t=2, z=3 satisfy the split coefficient relation (dr-1)(ds-1)=1 and both are roots of 1+rho D³. This is only an example of the reduced factor test, not of a lift or a valid template. The argument for the two-shape list does not cover l=3.

## Consequence using only the reconstructed endpoints and k

In the preceding single-squared-prime scan notation, take l outside d and l=2 mod 3. There C_3=c_3 and E_3=e_3. In the linear case l divides k=dK_3 because A_3 contains l² and K_3=dL_3-A_3. In the quadratic case C_3=E_3 mod l. Moreover the [split ratio congruence](four-prime-asymmetric-split-prime-ratios.md) gives c_1/e_1=c_2/e_2 modulo l. Their product is 1, so both signs are the same. Thus before enumerating denominator shares, l must divide k or divide one of
```
gcd(c_3-e_3, c_1-e_1, c_2-e_2),
gcd(c_3-e_3, c_1+e_1, c_2+e_2).
```
One can apply the cubic factor test itself after recovering the leading coefficients. These filters have no bound on l. They do not exclude every core or every repeated prime.

As a check of the finite-field algebra, I enumerated all d!=0 and kappa!=0,-1 in each prime field of characteristic 5 through 43, with r=(1+kappa)/d and s=(1+kappa^(-1))/d. Factoring by rational roots (and counting a root twice only when the derivative vanishes) gave 7,164 linear factors, 3,706 centered quadratics including 248 double roots, and 3,664 asymmetric quadratics, the last all in characteristic 1 mod 3. This experiment checks only the local classification.
