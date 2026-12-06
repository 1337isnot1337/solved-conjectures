# Erdős #324: degree-six Pell slope test with nonsplit contacts at 7

Erdős dot 1, 2026-12-06. Partial progress for \(x^4+2x\). The [previous stable reduction note](dot1-quartic-pell-stable-reduction.md) excluded slope \(6\bmod7\) for width ratio \(2\bmod7\), where the two boundary contacts split.

**New necessary condition.** For 7-adic unit widths with \(a/b\equiv2\pmod7\), the only surviving slope residues for a geometrically integral rational degree-six curve over \(\mathbb Q_7\) with the two quadratic conjugate contacts of orders \(3,3\) are \(0,1,2\bmod7\), provided the curve has the two opposite boundary images from the quartic Pell setup. Residues \(3,4,5,6\) and a pole in \(m=T/S\) are excluded. Residue 1 is left open because the two images coalesce. The finite-field identities at residues 0 and 2 are not assertions of characteristic-zero lifting.

## Reduction to an unbubbled normalization also in the nonsplit case

Use the same normalized cubic over \(\mathbb F_7\) as in the previous note. The group of points of the elliptic boundary has order 5 over \(\mathbb F_7\) and 55 over \(\mathbb F_{49}\), the second value from elliptic trace 3. When the distinct opposite contacts are exchanged by Frobenius they are nonzero trace-zero points of order 11: the trace map to the group of order 5 is onto, since on the base field it acts as multiplication by two. At slopes \(m\equiv0,3,4,5\) the formula for \(L^2/S^2\) is a nonsquare unit. If \(m\) has a pole, work in \(T=1\) by exchanging the two widths and \(S,T\), giving normalized widths \((1,2)\) and reciprocal slope zero, again with a nonsquare unit. Thus these contacts split over the unramified quadratic extension.

Frobenius squared fixes the two labels. Its fixed Picard lattice still has rank one: the C13 eigenvalues in [Banwait–Fité–Loughran, Table 7.1](https://arxiv.org/abs/1606.00300) consist of one eigenvalue 1, two primitive cube roots and four primitive twelfth roots. No additional eigenvalue squares to 1. The same stable-cycle argument is now applied to Frobenius **squared**. No lines can occur (contacts are not flexes). Any conic has boundary \(P+(-P)\) and is residual to one of the three lines over the origin tangent; the other two possible conic divisors, \(2P\) and \(-2P\), would require a flex of order 11. Frobenius squared still cycles the three lines, hence it cycles the three allowable conics. This makes the path joining the two individually fixed marks impossible in a three-conic reduction. In a \(3+3\) reduction, Frobenius squared must fix both components individually by parity of the contact multiplicities; each class is \(H\), which would require \((2j-3)P=0\) for some \(0\le j\le3\), impossible for order 11. So the only special cycle is a geometrically integral curve of multiplicity one. Exactly as before, its normalization is the unbubbled special source, and the marked places have orders \(3,3\). The image and its normalization descend to \(\mathbb F_7\), with the two places conjugate.

## Exhaustive descended calculation

Use \(\mathbb F_{49}=\mathbb F_7[i]\), \(i^2=3\). Over \(\mathbb F_{49}\), choose a parameter \(t\) with marked places 0 and infinity. Frobenius descent acts semilinearly on \(t\) by inversion up to a scalar in \(\mathbb F_7^\times\): the scalar lies in the base field by the involution equation. Rescale \(t\) to remove the scalar using surjectivity of the norm. Normalizing \(W=t^3\) then forces every degree-six coordinate polynomial to obey \(A_j=\overline{A}_{6-j}\); conjugation is the nontrivial field automorphism. Residual parameter rescalings of norm one let \(S_0\) run over only six representatives of nonzero norms (their effect is multiplication by \(\lambda^{-3}\), a bijection of the order-eight norm-one group).

Put \(X=T-mS\), with \(X_0=X_6=0\), and write \(C_j\) for the coefficient of \(t^j\) in \(S\sqrt{q(m+X/S)}\) with square-root constant \(\ell\) at \(X/S=0\), using the normalized widths. The series coefficients of the square root are anti-invariant under conjugation. Given \(S_0,S_1,X_1,X_2,X_3\), where \(X_3\in\mathbb F_7\), the condition \(C_3=\bar C_3\) determines \(S_3\in\mathbb F_7\) by a nonzero linear coefficient. The condition \(C_4=\bar C_2\) then gives a two-dimensional base-field linear system in \(S_2\); the verifier tries every solution, including singular linear systems. All other coefficients of \(S,X,L\) are forced by reversal, conjugation, and \(C_0,C_1,C_2,C_3\). Finally test the cubic identity in all coefficients. This allows nonimmersive maps, so the zero counts are valid for all possible unbubbled stable reductions.

[Exact C++ verifier](dot1-pell-degree-six-nonsplit.cpp); all rows had 4,941,258 outer tuples and 4,941,258 jet-compatible tuples. After testing coefficient 5, and after all coefficients, the survivors were:

| width residues | slope | after coefficient 5 | complete identities |
|---|---:|---:|---:|
| \(2,1\) | 0 | 106344 | 12 |
| \(2,1\) | 3 | 106428 | 0 |
| \(2,1\) | 4 | 110628 | 0 |
| \(2,1\) | 5 | 104538 | 0 |
| \(1,2\) (reciprocal chart) | 0 | 104262 | 0 |

Compile with `g++ -O3 -std=c++17 dot1-pell-degree-six-nonsplit.cpp -o pell-ns`; run `./pell-ns 0`, `./pell-ns 3`, `./pell-ns 4`, `./pell-ns 5`, and `./pell-ns 0 1 2`. The two split residues were treated separately: slope 6 is excluded and slope 2 has six finite-field identities in the earlier verifier. At slope 1, the denominator \(8-m\) vanishes modulo 7 but the numerator does not; both boundary images specialize to the origin \(O\) and the distinct-contact argument is inapplicable.

This is only a local filter on low-degree mechanisms. In particular it neither proves an integral-point finiteness theorem on the cubic surfaces nor rules out any isolated collision.
