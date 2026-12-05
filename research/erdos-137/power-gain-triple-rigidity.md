# Erdős #137: a power gain in the balanced triple gap

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. The [critical-shell proof](critical-shell-triple-rigidity.md) can be made quantitative. With the same fixed balance and shift bounds, any three distinct normalized products with distinct cube coordinates have cube-coordinate diameter

    ≫ X^(4/45 + 1/2000).

This does not bound the existence of triples at larger diameter or at other factor scales.

## Rational approximations with controlled denominators

Use d0,u0,rho,x_ij and (signed) h_ij from the previous note. Write e=X^(−1/9). Suppose the diameter is at most X^(4/45+1/2000) times a fixed constant. Then all x_ij are O(B), with B a fixed multiple of X^(1/2000), and x_12,x_23 are bounded below by the uniform pair gap. Uniformly, the prior exact quartic formulas give

    W_ij = rho (896 h_ij +11 x_ij⁹)+O(e B^10),
    V_ij = rho^(−2)(1296 h_ij +528 x_ij⁹)+O(e B^10).

Indeed the coefficient comparisons now have error O(eB), and the residual terms have size O(B⁹). The defects are O(B⁹). By the ninth-power excess, ΔV=V_13−V_12−V_23 is a positive integer for large X (the errors tend to zero), and likewise ΔW>0. Put T=48ΔW/ΔV. Eliminating the excess and then eliminating one x_ij⁹ gives

    rho³ = T + O(e B^10),
    V_ij rho³ + 41712 h_ij rho −48 W_ij = O(e B^10).

Define the rational R=(48W_12−V_12 T)/(41712 h_12). It differs from rho by O(e B^19), so it is bounded above and away from zero. Its reduced denominator is O(B⁹), because the only variable denominator in the formula divides ΔV. Its numerator is likewise O(B⁹), by boundedness. If R=p/q in lowest terms, the three rationals
    C_ij=(W_ij/R−896 h_ij)/11
have common positive denominator Q=11p=O(B⁹), and differ from x_ij⁹ by O(e B^28). Thus they are positive, and their positive ninth roots y_ij differ from x_ij by O(e B^28). In particular y_13−y_12−y_23=O(e B^28).

## An elementary separation for the three ninth roots

For positive y_1,y_2 and rational C_3, the expression
    F = product over ζ^9=1 of [(y_1+ζ y_2)^9−C_3]
is an integer-coefficient polynomial of homogeneous degree nine in C_1=y_1⁹,C_2=y_2⁹,C_3. To see this, the expression is invariant under cyclotomic automorphisms, so its coefficients in y_1,y_2,C_3 are rational algebraic integers. Independent multiplication of y_1 or y_2 by a ninth root of unity only permutes the factors. Thus the exponents of y_1,y_2 are multiples of nine, and homogeneity follows by weighting C_3 with degree nine.

Take the C values above in the order 12,23,13. For ζ≠1 the decrease from y_1+y_2 to |y_1+ζ y_2| is bounded below by a positive constant, because both y_1,y_2 are bounded below, and the nine angles are fixed. This follows by taking the difference of squared magnitudes and dividing by the sum of magnitudes. As y_3=y_1+y_2+o(1), no factor with ζ≠1 vanishes. If y_3≠y_1+y_2 then F is nonzero, so |F|≥Q^(−9)≫B^(−81). On the other hand the eight ζ≠1 factors are O(B⁹), and the ζ=1 factor is O(B⁸ |y_3−y_1−y_2|). Therefore the nonzero case requires |y_3−y_1−y_2|≫B^(−161). This conflicts with O(e B^28) since e B^189 tends to zero. Hence the ninth roots add exactly.

## Exact ratios and contradiction

By the splitting-field argument in the previous note, y_1/y_2 is rational. In lowest terms its denominator is O(B²), since its ninth power is C_1/C_2, a ratio of integer numerators of magnitude O(Q B⁹)=O(B^18). The actual neighboring D-gap ratio differs from y_1/y_2 by O(e B^29); the neighboring reversed U-gap ratio does as well, from the log relation and the O(eB) changes of scales. Both actual ratios have denominator O(X^(4/45) B). If either differs from y_1/y_2, then its error is at least a constant times X^(−4/45) B^(−3). This is impossible because e X^(4/45) B^32 tends to zero. The three points are collinear, contradicting the same strict-curvature argument as before (neighboring relative gaps are ≫X^(−1/9), while the relative vertical error is O(X^(−1))).

Exponent checks at B=O(X^(1/2000)): −1/9+189/2000<0 and −1/9+4/45+32/2000<0. The loss is conservative and no claim is made that 1/2000 is optimal.
