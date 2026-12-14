# Non-Pfaffian witnesses in the fully supported one- and two-block residual

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written partial in the three-mark residual. Direct audit only; no independent review, priority claim, or exact dyadic conclusion.

Assume the setting of [the two-block reduction](https://github.com/1337isnot1337/solved-conjectures/blob/0e7875f3b300756f5ca83a40df38065bd58fe9c7/research/erdos-gyarfas-conjecture/AT-MOST-TWO-MATCHING-COMPONENTS.md) and that the exact marked-stratum sign table is nonaffine. Then **the completion is non-Pfaffian regardless of the number of allowed components**. The one-component argument was given in [the local witness theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0e7875f3b300756f5ca83a40df38065bd58fe9c7/research/erdos-gyarfas-conjecture/ODD-THREE-MARK-PFAFFIAN-WITNESSES.md). Here is the argument for two components (indeed it works for any of the exact three-track chains before excluding long chains).

Fix an empty-stratum perfect matching. If the completion had a Pfaffian signing, vertex switches within each matching-covered component would make every internal edge positive. The proof is the directed potential used in the one-component case: first normalize the fixed matching edges, then the reversal sum on each internal directed cycle is zero because it is an exchange of two empty-stratum matchings, and the directed component is strong. The remaining sign changes are only on the seam edges. Every assignment of **one** edge at each seam is feasible: in each component any opposite-color port pair may be deleted while retaining a matching, as in the two-block reduction. For an exact marked singleton, its original determinant sign is constant regardless of every unmarked seam choice. A Pfaffian signing must align all these terms. Vary an unmarked seam choice, holding all other choices fixed. This shows its three signs are equal. In a chain, switch all the vertices of each component if necessary so that every unmarked seam becomes positive (start at one end and propagate); the internal signs do not change. All negative signs are now confined to the original marks, making the sign table affine, a contradiction.

## 1. The witness must cross the interface

By [Little's theorem as stated in Robertson–Seymour–Thomas](https://web.math.princeton.edu/~pds/papers/even/paper.pdf), a non-Pfaffian bipartite completion contains a conformal odd subdivision of $K_{3,3}$. In the two-block case such a subdivision cannot be wholly inside a shore. If it were, all six lifted base matchings with the same complementary matching would have the same exact mark set (all marks lie in the cut), yet the product of their determinant signs is negative by [the witness parity argument](https://github.com/1337isnot1337/solved-conjectures/blob/0e7875f3b300756f5ca83a40df38065bd58fe9c7/research/erdos-gyarfas-conjecture/ODD-THREE-MARK-PFAFFIAN-WITNESSES.md). This also shows that every witness uses at least two marked edges on distinct independent bundles in the sense of the placement restrictions, not merely that it meets the interface.

Use the two shores $U,V$ and the six-edge cut given by the chain: three marked edges point $V$ to $U$ in the first-color to second-color orientation, and three unmarked edges point $U$ to $V$. For a bundle let its path be traversed from its first-color branch end $a_i$ to its second-color branch end $b_j$. Each live cut edge has bundle-selection coefficient $+1$ if its occurrence is used when the bundle is selected, and $-1$ if it is used when the bundle is not selected. The odd-indexed local edges along the path are the selected matching, so $+1$ means traversal in the first-to-second color direction. Therefore for every individual bundle, not just every matching,
```math
w^{\rm marked}_{ij}-w^{\rm unmarked}_{ij}
 = [b_j\in U]-[a_i\in U],
```
where each weight is the sum of these live coefficients over that kind of cut edge. At a passage from $V$ to $U$ either a marked edge contributes $+1$ or an unmarked edge contributes $-1$ before subtraction; both yield $+1$ to the difference. The reverse passage yields $-1$. Summing along a bundle gives the formula. Marks or unmarked seam edges in the fixed complementary matching contribute constants only, not live coefficients.

## 2. Branch-position restrictions for the six-edge interface

Up to swapping shores, at most three branch vertices lie in $U$. Write $a,b$ for the counts of its first- and second-color branch vertices. The number of bundles whose ends are on different shores is
```math
a(3-b)+b(3-a).
```
The total number of cut edges in the witness is at least this number, has the same parity (each extra passage along an odd path is part of a pair), and is at most six. Thus:

| Branch vertices in the smaller branch shore | Crossing bundles | Possible numbers of cut edges used |
| --- | --- | --- |
| None | 0 | 2, 4 or 6 (there are at least two live marks) |
| One | 3 | 3 or 5 |
| Two of opposite colors | 4 | 4 or 6 |
| Two of the same color | 6 | 6 |
| Three, split 2+1 | 5 | 5 |
| Three of the same color | 9 | Impossible |

When the crossing-bundle count is five or six, every cut passage lies on a distinct bundle and each such bundle crosses exactly once. With two first-color branch vertices and no second-color branch vertex in $U$, the six crossings occupy exactly two rows of the base graph, and each marked edge is selected **oppositely** to its bundle bit (its traversal from $U$ to $V$ opposes its own color orientation). Their three live positions must be a three-edge path or an adjacent pair plus a disjoint edge; the witness parity theorem rules out a star, and a three-edge matching cannot fit two rows. In the path case the exceptional stratum **uses** the mark in its middle bundle; in the pair case it uses exactly one of the two marks in the adjacent positions. If instead two second-color branches are in $U$, transpose and reverse these polarities: in the path case the middle mark is not used in the exceptional stratum; in the pair case exactly one remains used. These are necessary placement conditions, not cycle length bounds.

The proof uses saturation of the empty and singleton strata, the exact routing structure, and Little's theorem, not the false claim that arbitrary signs of off-diagonal minors are independent. The remaining challenge is to turn one of the confined witness types into a cycle with the required dyadic length or a contradiction. No result is asserted about a nonaffine graph outside the full-support residual hypotheses.
