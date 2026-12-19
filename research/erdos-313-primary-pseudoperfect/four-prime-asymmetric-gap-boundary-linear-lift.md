# Every admissible boundary residue lifts in the linear relaxation

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This follows the [finite-field cubic-class test](four-prime-asymmetric-gap-cubic-boundary.md). It tests whether that boundary obstruction can be strengthened using just the identity with three linear polynomials after rescaling. It does **not** lift the required three quadratics or enforce the original seed.

Let l>=7 be prime, delta an l-adic unit, and h any multiple of l. Consider the exact relaxed identity over the l-adic integers:
```
delta p_1 p_2 p_3 - z(z+h) sum_{i<j} p_i p_j = 1 .
```
Write p_i=b_i(z-r_i), with b_i,r_i and the distinct root differences units. Put R=product(z-r_i)=z³-Sz²+Pz-T, where S,P,T are the elementary symmetric functions of the roots, and Delta their Vandermonde. The conditions
```
P+hS+h²=0,     Delta=±delta
```
are sufficient. Indeed R(z)-R(0)=z(z+h)(z-S-h). Put Q=z-S-h and choose
```
1/b_i = delta*Q(r_i)/R'(r_i).
```
These values are units: Q(r_i)=T/[r_i(r_i+h)]. The partial fraction identity is sum_i (1/b_i)/(z-r_i)=delta Q/R. Also product_i Q(r_i)=T since R(S+h)=R(0), while product_i R'(r_i)=-Delta². Hence product_i(1/b_i)=-delta³ T/Delta²=-delta T=delta R(0), which verifies the relaxed identity upon clearing denominators. Conversely for h!=0, evaluating the cleared identity at 0 and -h forces R(0)=R(-h), hence the first constraint; for h=0, differentiate there to get P=0. Partial fractions and the same product identity then force Delta=±delta.

## Lifting from any admissible reduced solution

In the boundary test the residual roots -1/u_i are distinct nonzero and satisfy P=0, Delta=±delta modulo l. Fix the sign for that residue. The two functions P+hS+h² and Delta have independent gradients modulo l: the radial vector (r_1,r_2,r_3) differentiates them to 2P=0 and 3Delta!=0, respectively, whereas the gradient of the first is not zero (its entries modulo l are S-r_i, which cannot all vanish for distinct roots). A two-by-two Jacobian minor is therefore a unit. Fix the remaining root coordinate and apply Hensel lifting to solve both equations exactly. The construction of the b_i then lifts the given reduced linear identity, with the same root residues, for every h in l Z_l and every delta lifting the admissible gap residue.

In the actual rescaling h=l^(2m)*delta. However, the actual p_i have nonzero quadratic coefficients with prescribed valuation m and obey congruences at the original seed. Taking the p_i linear here ignores those constraints. The calculation therefore records a dead end for upgrading the obstruction using only the relaxed identity; it does not show the boundary is attainable by the original quadratics.
