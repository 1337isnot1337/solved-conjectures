# The asymmetric three-quadratic obstruction cannot be completed at 2 alone

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This follows the [modulo-16 restrictions](four-prime-asymmetric-two-adic.md). The conclusion is local: exact polynomials over the 2-adic field, not positive rational templates or new primary pseudoperfect numbers.

For **every** C in 1+16 Z_2, there exist three genuine quadratic polynomials f,g,h over Z_2 with nonzero, pairwise different centered slopes, satisfying
```
F(f,g,h) := fgh - D(fg+fh+gh) = C,  D=y(y+1).
```
All three evaluate to 2-adic units at every y in Z_2. In particular this includes every prescribed odd integer first gap d, for which the normalization needs C=d^(-4).

## Certificates and lifting

A coefficient triple in the table is ordered (constant, linear, quadratic). Fix the constant and linear coefficients of h as listed, and vary the other seven. The determinant is for the polynomial coefficient map of F in degrees 0 to 6, with columns in order (f_0,f_1,f_2,g_2,g_0,g_1,h_2). Every listed determinant has valuation exactly 2. Direct multiplication gives F(f,g,h) congruent to the indicated constant class coefficientwise mod 128.

```
C mod 128 | f | g | h | Jacobian determinant
  1 | (7,13,-11) | (-11,6,16) | (-5,-6,-16) | 19518315729900
 17 | (-1,-3,-11) | (1,-10,-16) | (-17,10,16) | -5890027725108
 33 | (7,-3,21) | (5,-2,-16) | (-21,2,16) | 4721788734504156
 49 | (-9,13,-11) | (5,6,-16) | (-21,-6,16) | -346621701705300
 65 | (-1,-3,-11) | (-7,6,-16) | (-9,-6,16) | 705024288684
 81 | (15,-3,-11) | (9,6,16) | (-25,-6,-16) | -10645951414612500
 97 | (15,-3,-11) | (-15,-10,16) | (-1,10,-16) | 3764297004300
113 | (23,-3,21) | (-11,-2,16) | (-5,2,-16) | -702585366537700
```

To reproduce the determinants, a derivative column for coefficient j of one polynomial is the coefficient vector of y^j times
```
(other1)(other2) - D(other1+other2).
```

For any exact C in the listed residue class the initial residual has valuation at least 7, where the valuation of a vector is the least of the valuations of its entries. The Newton correction by the inverse of this seven-coordinate Jacobian is consequently divisible by 2^5 (the adjugate is integral). Polynomial Taylor expansion gives a new residual of valuation at least 2(7-2)=10. Subsequent corrections remain divisible by 2^5, so the determinant remains congruent to its initial value mod 8 and retains valuation 2. In each step the residual precision m rises to at least 2m-4. Thus the iteration converges and the final coefficient vectors agree with the witnesses mod 32.

## The lifted solutions are asymmetric

The quadratic coefficients of g,h are both 16 modulo 32 and their linear coefficients have valuation 1; for f the quadratic coefficient is odd. The centered slope for a vector (a0,a1,a2) is a1/a2-1, after writing the monic polynomial in the form D+s(y+1/2)+b. Thus g,h both have centered slope of valuation -3. The slope of f has valuation 3, since in all table rows f_1-f_2 is 8 or 24 mod 32. These valuations are preserved along the lifts.

It remains to verify that g and h do not have equal centered slopes. This implication works over any characteristic-zero field: if their common slope were u and the third slope were v, write the monic polynomials as Q_i=D+s_i x+b_i, x=y+1/2. The nonzero constant in the identity prevents two Q_i from sharing a root, so b_g differs from b_h. Reducing the exact identity modulo Q_i for i=g,h leaves a nonzero scalar multiple of (u*x+b_i)((v-u)*x+b_f-b_i) equal to a constant. Its linear coefficient after subtracting u(v-u) Q_i is u*b_f+(v-2u)b_i-u²(v-u); subtracting the two equations gives v=2u. But here v_2(v)=3 and v_2(2u)=-2, impossible. Finally f=1+D and g=h=1 modulo 2; D vanishes at either element of F_2. Hence all three values are 2-adic units at all 2-adic integer arguments.

The local argument proves existence for the entire allowed right-side class, not just surviving residues at a finite precision. Its Newton limits need not have rational coefficients; it supplies no positive rational template, no simultaneous global integrality or primality, and no solution to the conjecture.
