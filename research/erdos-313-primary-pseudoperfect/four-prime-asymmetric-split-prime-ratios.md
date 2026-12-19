# A squared prime split across two endpoint entries must match their ratios

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This gives stronger necessary conditions for the surviving split allocation of an exponent-two prime in the even-seed (1,2,2,2) branch from [the repeated-excess checkpoint](four-prime-asymmetric-repeated-excess.md).

## Prime-power discriminant test with only one bad coefficient denominator

Suppose l^a is the only positive coefficient-denominator exponent at l, on q_1. Write F=l^a*q_1, G=q_2, H=q_3, and D=t(t+d). The exact equation
```
F*[dGH-D(G+H)] = l^a*(1+DGH)
```
implies the bracket has all coefficients divisible by l^a, since F is primitive and the parenthesized polynomial has constant 1. At the genuine seed t0, q_1(t0) is integral and D0=t0(t0+d) is a unit at l. The original identity gives D0*G(t0)*H(t0)=-1 mod l^a. Combining it with the bracket gives G(t0)+H(t0)=-d/D0² mod l^a. Thus
```
d²+4D0³ = [D0²*(G(t0)-H(t0))]²  (mod l^a).
```
This upgrades the old simple-prime test to the entire denominator prime power. In particular an exponent-two split prime outside d cannot have valuation exactly one in d²+4D0³.

## Ratio tests in the exponent-two split case

Write C_i=P_i(0), E_i=P_i(-d). The split prime l occurs once in each of C_1,C_2,E_1,E_2, after reordering. Define c_i=C_i/l and e_i=E_i/l for i=1,2.

**Outside d.** This case has one bad exponent 2 on q_3, so G=q_1=P_1/A_1 and H=q_2=P_2/A_2 are unit-denominator polynomials. The proportional reduction is dG-D=kappa*D and dH-D=kappa^(-1)*D mod l. Differentiating the bracket at 0 and -d and dividing by the unit d gives the two relations
```
(G'(0)-1)*H(0)+(H'(0)-1)*G(0) = 0 mod l²,
(G'(-d)+1)*H(-d)+(H'(-d)+1)*G(-d) = 0 mod l².
```
Because the derivative multipliers reduce to (kappa,kappa^(-1)) at 0 and their negatives at -d, division by l gives
```
(c_2*A_1)/(c_1*A_2) = (e_2*A_1)/(e_1*A_2) = -kappa^(-2) mod l.
```
In particular c_1/e_1=c_2/e_2 mod l, and the negative of either displayed unit ratio must be a square.

**At a gap prime with two or three bad indices.** The gap-prime pattern (a,b,b) forces all three bad if b>0. Normalize them by the local denominator powers to F_i. At each endpoint the two vanishing reductions (on indices 1 and 2) have simple roots, since both also vanish at nonzero t0 modulo l. Differentiate the cleared identity at either endpoint and divide by d; its right side is divisible by l² because all coefficient denominators contain l and every product of two endpoint factors contains l. Thus the first derivatives at the two vanishing indices, which are nonzero modulo l and agree at both endpoints since l divides d, give the same linear relation on the two endpoint values divided by l. Therefore c_1/e_1=c_2/e_2 mod l here as well. Replacing F_i by P_i rescales both endpoint values by the same unit, preserving the conclusion.

**At a gap prime with one bad index.** If e=v_l(d), its exponent must be e+2, and the two good polynomials G,H have G+H=0 coefficientwise mod l^e. For e>=2 their values divided by l at both endpoints sum to zero modulo l, again giving c_1/e_1=c_2/e_2 mod l. If e=1 the bracket has coefficients divisible by l³. Its derivative divided by d gives the same two displayed derivative equations modulo l², but now G'=-H' modulo l and G' takes the same value j at both endpoints. The unit ratios are then (j+1)/(j-1) and (j-1)/(j+1). The denominators and numerators are nonzero modulo l, as the two good values at each endpoint divided by l are units and l is odd. Hence this last case requires c_2*e_2*A_1²=c_1*e_1*A_2² modulo l.

Finally, if M=l² or M=l²*r for one simple prime r, there is no surviving split allocation at all. The exponent-two split contributes the same factor at both endpoints for each of the three indices, and a single complementary simple prime affects at most two indices. The untouched index is centered, already impossible. With further simple primes, the congruences above are necessary but no contradiction for every split allocation is known.
