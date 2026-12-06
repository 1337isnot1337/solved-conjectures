# The original quadratic boundary admits exact l-adic lifts

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This upgrades the [two-scale residue match](four-prime-asymmetric-gap-two-scale-residues.md). Every gap residue admitted by the equal-exponent boundary test lifts to an exact quadratic identity locally, with an integral seed specialization. It is not a rational template, a prime specialization, or an infinitude result.

Write pi=l^m, d=pi³ delta, tau the unit seed, and F_i=L_i(t-pi*r_i)(t-tau-pi²*s_i), with l>=7. The normalized residual polynomial is
```
T(t)=pi*delta*product F_i - t(t+d)*sum_{i<j} F_i F_j - pi^4 .
```
Define seven integral polynomial equations in r_i,L_i,s_i: the coefficients of z^0,...,z^3 in T(pi*z)/pi^4, the coefficients of z^0,z^1 in T(tau+pi²*z)/pi^4, and the coefficient of t^6 in T(t). Both scaled polynomials are integral coefficientwise by the trial root factors. If the seven equations vanish then T is zero: it has order at least four at 0, order at least two at tau!=0, and degree at most five. Conversely T=0 clearly gives those seven equations.

## Rank of the reduced system

Order the equations as the four near 0, the leading coefficient, then the two near tau. Modulo l, the first five are precisely the five coefficient conditions of the endpoint linear identity from [the boundary calculation](four-prime-asymmetric-gap-cubic-boundary.md), with p_i=-tau L_i(z-r_i). Indeed the fifth equation is -sum L_i L_j, which differs from the degree-four endpoint coefficient by the unit tau². These five only depend on the six r_i,L_i modulo l. Their Jacobian has rank five:

- The linear-identity parametrization [by its roots and Vandermonde](four-prime-asymmetric-gap-boundary-linear-lift.md) also works over dual numbers of the residue field at this solution. The polynomial divisions use only units (distinct roots, nonzero leading coefficients and nonzero roots). It gives exactly P=sum_{i<j} r_i r_j=0 and Delta=the fixed signed delta; delta²=Delta² pins the sign locally because 2Delta is a unit. The three L_i are then uniquely determined by partial fractions.
- The gradients of P and Delta are independent: the radial direction differentiates them to 0 and 3Delta, and the gradient of P is nonzero because the r_i are distinct. Thus the first five equations have a one-dimensional tangent kernel in their six coordinates.

For the final two equations put v_i=tau L_i and w_i=-tau L_i s_i. Their seed identity is -tau² Q(v z+w)=1, where Q(x)=sum_{i<j}x_i x_j. At the reduced solution Q(v)=0, Q(w)=-1/tau² and the polar bilinear form has B(v,w)=0. The two gradients with respect to w are independent: Q is nondegenerate in odd characteristic (its matrix determinant is 1/4), and v,w cannot be proportional since Q(w) is nonzero. Since w depends diagonally on s by units, the last two rows have rank two in the s coordinates. The full seven-row Jacobian therefore has rank seven.

## Lift and interpretation

The preceding residue construction provides a reduced solution with all s_i nonzero and with the needed distinct root residues. Fix two coordinates outside a unit seven-by-seven minor. Correct the remaining coordinates successively modulo l^(k+1) by solving with that minor; the polynomial linearization error is divisible by l^(k+1) at step k>=1. The resulting l-adic limit satisfies all seven equations exactly. Consequently q_i=F_i/pi² satisfy the original identity over Q_l, their coefficient denominator exponents are exactly 2m because L_i are units, and q_i(tau) are l-adic units because s_i are nonzero modulo l. This works for every allowed delta residue, any lift of delta, m>=1 and any unit tau. It rules out a stronger obstruction based solely on existence of these local coefficient/seed solutions at this one prime.

As a numerical cross-check, for l=7, m=1, delta=tau=1, one solution modulo 7 has (r,L,s)=((1,2,4),(4,1,2),(2,6,1)). Exact integer evaluation of the seven normalized polynomials verifies a lift modulo 7^5=16807:
```
r=(14442,9809,2083), L=(4771,14897,9018), s=(8640,6,1).
```
This numeric example checks the seven normalized congruences, not equality over the rationals. A global rational obstruction or construction remains necessary.
