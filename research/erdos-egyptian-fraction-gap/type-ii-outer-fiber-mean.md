# Put Type II fiber multiplicities on the outer side of Cauchy

Partial work for Erdős #287, issue #238. This replaces the worst-case bound for the fiber n1|c in [Peng, Lemmas 5.3 and 5.8, pp. 14 and 18–19](https://hexagonmath.org/pdf/2612.00039v1#page=19). It is separate from the determinant counts and from the spectral-level divisor bound in Appendix A.

## A weighted compatible-class inequality

For each g let outer records i map to y_i and prescribe z_i mod a_g. Give the compatible triples (i,u,h) coefficients W(g,i,u,h), where u ranges mod a_g b_g with u=z_i mod a_g, and h ranges mod b_g. Let I(g,y,u,h) be an arbitrary inner sum depending on i only through y. For each cell (g,y,u,h) let d(g,y,u,h) be the number of compatible i in it. Then
```
 |sum_{compatible records} W(g,i,u,h) I(g,y_i,u,h)|^2
 <= [sum_{compatible records} d(g,y_i,u,h) |W(g,i,u,h)|^2]
    [sum_{g,y,u,h} |I(g,y,u,h)|^2].
```
Combine the outer coefficients inside each cell, then apply Cauchy in the cells. Within each cell, bound the squared combined coefficient by its cardinality times its sum of squared coefficients. The second factor is the same unrestricted square used by Peng after pulling out the maximum fiber. In particular, expanding it still gives each pair of pairs exactly once when their two congruences hold. No coprimality of a_g and b_g is needed, and the coefficient may be zero on any subset.

## Insert the divisor weight before summing over the outer records

Use g=(t,q1,q2), y=(r1',r2'n1), a_g=|t|ℓ, b_g=Δ q1 q2, and z_i=n1 mod a_g. At fixed g,y the possible n1 are divisors of c=r2'n1, so the cell size is at most tau(c). Because every record has b_g^2 compatible (u,h) before tests, the first factor is at most
```
 sum_{t,q1,q2,r1',r2',n1} (Δ q1 q2)^2 tau(r2'n1) W_max^2.
```
This count retains the Fourier integrations and the normalized envelope constants separately, as in the published argument. For this arithmetic count, assume the absolute outer coefficient is bounded by a fixed divisor power on r1',r2',n1 and fixed log factors, times [4(k-2)]^omega(q1) [4(k-2)]^omega(q2). Fixed stripped divisors in the coefficients can be pulled out as fixed divisor powers. The product label bound follows by summing the individually absolute coefficients: there are at most (k-2)^omega(qi) labels, each with weight at most 4^omega(qi).

Separate tau(r2'n1)<=tau(r2')tau(n1). The main variables now cost O(R^2 V K) times fixed log powers by ordinary divisor means. For Z=4(k-2), the squared label weight is (Z^2)^omega(q). On the squarefree q of the application this equals tau_(Z^2)(q), with tau_m the ordered m-factor divisor function. Thus on q in [Q,2Q),
```
 sum_{q squarefree} q^2 Z^(2 omega(q))
 <= 8 Q^3 (1+log(2Q))^(Z^2-1).
```
For fixed stripped data the first factor therefore has length O(Δ^2 Q^6 R^2 V K) with a log power O(k^2), plus fixed log powers and separate stripped-factor constants. No tau(c) maximum is required. This treats the outer arithmetic count for (16); the unrestricted inner square is unchanged.

The log power here reflects using the entire worst-case label family in the *outer coefficient*. This is not a proof that either a smaller label exponent or a completely revised explicit scale works in the full argument. Small data, Fourier norms, the level factor in Appendix A, and zero-frequency comparisons remain separate.

## Exact sanity checks

In 3,900 finite signed examples I grouped records with y=n1*r2' by (y,u,h), used nontrivial compatible classes even when gcd(a_g,b_g)>1, and deleted a subset of the records. The exact square, the weighted product bound, and the maximum-fiber product bound were in the asserted order in every case. The weighted upper bound was strictly below its maximum-fiber counterpart in 3,227 cases. The checks processed 3,194,100 records in 2,901,315 cells. They test the finite inequality, not the spectral input.
