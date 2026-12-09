# Erdős #137: critical-shell rigidity for balanced triples

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. The previous [triple gap](quartic-defect-triple-exclusion.md) excluded diameters below one small constant times X^(4/45). Here any fixed multiple is excluded as X grows.

Fix balance constants and H. For three distinct values N_i=D_i³U_i² in [X,X+H] with positive integral factors, assume D_i,U_i are all comparable to X^(1/5), and that the D_i are distinct. Then in every sequence of such triples as X tends to infinity,
    (max D_i−min D_i)/X^(4/45) → ∞.
This concerns normalized products. Any fixed smooth normalization in width three can be absorbed into X and H.

## The integer data at the critical scale

Suppose to the contrary there is a sequence with diameter O(X^(4/45)). Order by D_1<D_2<D_3, so shifts h_ij=N_j−N_i are signed and additive. Set d0=2D_1, u0=2U_1, rho=d0/u0, and x_ij=X^(1/9)(D_j−D_i)/d0. The x satisfy x_13=x_12+x_23. The [uniform pair gap](uniform-shift-relative-gap.md) bounds x_12,x_23 away from zero, while the putative diameter bounds all x from above.

For each pair use the integer quartic defects W,V in the [exact two-remainder formulas](dual-quartic-positive-remainders.md), taking L=1 since the N_i are already normalized. Uniformly along this sequence,

    W_ij = rho (896 h_ij + 11 x_ij⁹) + O(X^(−1/9)),
    V_ij = rho^(−2) (1296 h_ij + 528 x_ij⁹) + O(X^(−1/9)).

For the first residual the coefficient in the exact formula tends to 77/224=11/32; d³u²=32X(1+O(X^(−1/9))) and d/d0,u/u0=1+O(X^(−1/9)), giving 11 after scaling. For the dual residual the coefficient tends to 76032/(243²·3), and z/t=3/2+O(X^(−1/9)) by the log relation. Combining its ninth power and the factor 32 yields 528 exactly. The shift terms have the same uniform error. The asserted scale comparisons follow directly from U_i=√N_i D_i^(−3/2).

The shifts and defects are bounded integers, so pass to a subsequence on which they are constant. Set ΔW=W_13−W_12−W_23 and ΔV similarly. The ninth-power excess of x_13 over x_12 and x_23 is bounded away from zero, so ΔW,ΔV are positive. Eliminating it yields
    rho³ = 48 ΔW/ΔV + O(X^(−1/9)).
Consequently rho=r+O(X^(−1/9)) for a positive r with rational cube. Pairwise elimination also gives
    V_ij rho³ + 41712 h_ij rho −48 W_ij = O(X^(−1/9)).
Taking limits in this identity, any nonzero h_ij forces r rational. It follows from the W equation that each x_ij tends, with error O(X^(−1/9)), to a positive real y_ij with y_ij⁹ rational. Also y_13=y_12+y_23.

## Rational rigidity forces collinearity

If positive reals y,z have y⁹,z⁹,(y+z)⁹ rational, then y/z is rational. In a common normal splitting field, every automorphism fixes those rational powers and hence preserves the complex magnitudes of y,z,y+z. The equality case of the triangle inequality forces the images of y,z to have the same complex argument, so their ratio is unchanged. It is then fixed by all automorphisms and lies in Q.

Thus the two neighboring D gaps have ratio p/q+O(X^(−1/9)) for fixed positive coprime integers p,q. The two neighboring gaps in reversed U order have the same ratio up to O(X^(−1/9)), by the pair log relation z=(3/2)t(1+O(X^(−1/9))) and the sum scale comparisons. Each denominator of either gap ratio is O(X^(4/45)). A distinct rational with such a denominator differs from p/q by at least a constant times X^(−4/45), which exceeds the O(X^(−1/9)) error for large X. Both gap ratios therefore equal p/q exactly. The three (D_i,U_i) are collinear.

Finally they lie within O(H X^(−1) u0) of the strictly convex graph U=√X D^(−3/2). Its chord excess at D_2 is at least a constant times u0 times the product of the two relative D gaps, hence ≫u0 X^(−2/9). This is larger than the allowed vertical errors, contradicting collinearity. The proof does not bound a growing multiple of X^(4/45), nor show that any candidate triple is clustered at this scale.
