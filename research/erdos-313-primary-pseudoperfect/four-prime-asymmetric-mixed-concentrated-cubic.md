# Concentrated outside-gap repetitions: fixed-core bounds and a cubic reduction

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This concerns only the even-seed (1,2,2,2) polynomial extension construction. It does not resolve the infinitude question.

Allow the balanced and all-bad gap allocations of [the previous note](four-prime-asymmetric-multiple-balanced-gap-bound.md), and also allow concentrated two-bad primes outside the gap (the case j≥a in [the two-denominator classification](four-prime-asymmetric-two-denominator-core-bound.md)). No crossing or complementary allocations are allowed here. All valuations still agree indexwise at the two endpoints. Fix the oriented squarefree core S. Both endpoints have the form C_i=w_i c_i, E_i=w_i e_i, with c_i,e_i the simple-prime allocations. The gap and all the nonconcentrated factors still have the same finite bounds as before: a concentrated prime is outside d and is a unit in the local argument at every other prime. The stripped endpoint ratios remain c_i/e_i. Fix one of these finitely many nonconcentrated records; write
```
U_i = product of l^a over concentrated primes with good index i,
Z = U_1 U_2 U_3,
C_i = C0_i U_i², E_i = E0_i U_i²,
A_i = A0_i Z/U_i .
```
The U_i are pairwise coprime. The coefficientwise divisibility d q_i - D ≡ 0 (mod l^(2a)) in the concentrated case gives l^(2a) | K_i at its good index (A_i is an l-adic unit there). Thus K_i=H_i U_i², with H_i a positive integer. Both derivative moments now become linear in these three integer H_i, independently of the U_i. For example they give
```
0 < H_i < (C0_i/d) (sum_j E0_j/C0_j - 3).
```
(The reflected side offers a second bound.) If the displayed sum minus 3 is nonpositive there are no solutions. Consequently there is only a finite list of H triples for each nonconcentrated record.

Set s_i=H_i/A0_i>0, x_i=K_i/A_i=s_i U_i³/Z. The leading equation sum 1/(1+x_i)=1 is equivalent, by expanding, to x_1 x_2 x_3=2+x_1+x_2+x_3. Hence the exact remaining leading equation is
```
s_1 U_1³ + s_2 U_2³ + s_3 U_3³ = (s_1 s_2 s_3 - 2) U_1 U_2 U_3.
```
No auxiliary hypothesis on the number of concentrated primes at a single index is needed.

**Finiteness if concentrated primes miss any index.** If some U_i=1 and V=max U_i then Z≤V². For an index j with U_j=V, the positive equation gives s_j V³≤(s_1s_2s_3-2) V², bounding V independently of all the primes or powers in it. This proves a fixed-core finite search even with arbitrarily many concentrated primes, provided they occur on at most two good indices. The other partial restrictions and the full coefficient check still apply to every survivor.

## The full polynomial identity bounds the all-three case as well

Use t for the seed variable and D=t(t+d). For fixed H define the three fixed quadratics
```
V_i = H_i D + d(B0_i t + C0_i),   B0_i=(C0_i-E0_i)/d,
a_i = A_i/U_i² = A0_i Z/U_i³,    y_i=1/a_i,
d q_i = D + y_i V_i.
```
Here B0_i is integral: d is coprime to U_i. The leading coefficients satisfy dL_i=A_i+K_i, so the formula is an exact polynomial expansion. Set A0=A0_1 A0_2 A0_3 so that product_i y_i=1/A0, regardless of U. Expanding the full equation d q_1 q_2 q_3 - D sum_{i<j} q_i q_j=1 after multiplying by d² cancels the terms containing two V factors and gives
```
D² sum_i y_i V_i = V_1 V_2 V_3/A0 - 2D³ - d².
```
If the right side does not divide by D² as a polynomial, discard the record. Otherwise the coefficient equations are linear in the three y_i, and have rank at least two: their evaluation vectors at 0 and -d are d(C0_i)_i and d(E0_i)_i, which are not proportional because the three endpoint ratios are pairwise distinct. Thus the affine space is empty, a point, or a line. On the positive portion of a nonconstant line the sum of log(y_i) is strictly concave (its second derivative is minus the sum of squares of the direction components divided by y_i²). It can equal log(1/A0) at most twice. This leaves at most two positive y triples, without needing to analyze rational points on the leading cubic.

For any such triple the ratios U_i/U_j are recovered by taking the positive cube root of y_i A0_i/(y_j A0_j). If these are rational, they specify at most one primitive positive integer ratio, and pairwise coprimeness forces precisely the primitive scale. The linear equations and product equation can be solved as polynomial equations of degree at most three over the rationals and tested exactly. Then check allowed prime allocations and seed specialization. This proves fixed-core finiteness even when concentrated repeats occupy all three good indices. It does not cover crossing or complementary allocations, nor bound the possible oriented cores.

## A sharper explicit bound: the opposite determinant

There is a direct finite divisor search for the concentrated weights, bypassing cubic solving and the enumeration of H. For a concentrated prime l contributing l^a to U_k, let i,j be the two other indices. The right side of the full-identity equation is integral over Z_l because A0 is an l-unit and each V is integral. Dividing by the monic polynomial D² preserves coefficient integrality (polynomial long division). Thus the polynomial sum_i y_i V_i is integral at l.

At this prime v_l(y_k)=2a while v_l(y_i)=v_l(y_j)=-a. Multiply by l^a and evaluate both endpoints modulo l^a. Since d is a unit, the two coefficients l^a y_i, l^a y_j are units in the kernel of the matrix with rows (C0_i,C0_j) and (E0_i,E0_j). Its determinant must vanish modulo l^a, by the adjugate. Removing the nonconcentrated l-unit weights yields
```
l^a divides c_i e_j - c_j e_i.
```
Consequently the product U_k of *all* concentrated prime powers on k divides the single opposite determinant. This is a uniform finite divisor bound on each U_k at fixed oriented core, independently of the number of primes. As in the balanced split test the determinants are nonzero. Unlike the prior proof, it already gives explicit denominator allocations to feed directly into reconstruction. It still requires the equal-endpoint-valuation regime.

The argument can also be applied one prime at a time before choosing any stripped core: set Z_i=dq_i-D. At a concentrated l their coefficient valuations are -a,-a,at least 2a. Thus product Z_i is integral over Z_l, and the identity D² sum Z_i=product Z_i-2D³-d² gives integral sum. Multiply by l^a, evaluate at the endpoints and take the two-column determinant as above. This proves l^a | C_i E_j-C_j E_i even if other primes have asymmetric endpoint weights. The stronger claim in the stripped core needs their weights to be equal.
