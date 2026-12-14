# A planar block forces the full signature to be exceptional

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written conditional theorem in the two-block residual. Direct audit only; no independent review, priority claim or exact dyadic conclusion.

Assume the fully supported, odd-interaction two-block residual of [the matching-block reduction](AT-MOST-TWO-MATCHING-COMPONENTS.md), with one planar block and no ordinary 16-cycle in the unmarked graph. Then the unique exceptional marked-edge subset is the **full three-mark subset**. In particular it is not the empty subset, a singleton, or a doubleton. This restriction still permits odd interaction.

## 1. Response signs and normalization

The planar block is $C_6$ by the [planar classification and full-port deletion argument](THREE-TRACK-ROUTING-PARITY.md). Choose common seam labels so its three-by-three response matrix is $Y=J_3-I_3$, the matrix with zeros on the diagonal and ones off it. This does not use a graph signing: the unique missing adjacency at each port defines the labeling of the opposite seam. The planar block has no internal vertices outside its ports. For the other block, the square biadjacency matrix on the vertices remaining after deleting its six ports has nonzero determinant: this stratum is nonempty and saturated from the all-marked matching and its extension across the other component. Let $X$ be its three-by-three Schur complement, with row/column order or transpose chosen so responses of the two blocks pair as $X_{ij}Y_{ji}$. These matrices are real, not assumed entrywise positive initially.

For two marked edges chosen, let $i$ be the omitted marked label and $j$ the omitted unmarked label. The local determinants for the retained single port of each color are common internal determinants times $X_{ij},Y_{ji}$. For a singleton marked choice $i$ and singleton unmarked choice $j$, they are the corresponding cofactors of the two response matrices. These formulae hold by block determinant expansion with the same internal matrix. Cofactor placement signs occur twice, once per shore, and cancel; the fixed crossing permutation contributes $(-1)^k$ for $k$ chosen edges per seam. That factor is affine in the membership bits and can be dropped, as can the common nonzero factor of the internal determinants. The empty stratum sign is then $\operatorname{sgn}(\det X\det Y)$ and the full stratum sign is positive.

A singleton choice extends for every pair $i,j$ because both blocks are matching-covered. Each associated local minor saturates (alternating exchange inside a block would otherwise violate the no-conformal-cycle premise), so all the cofactor entries of $X$ are nonzero. The signs of the doubleton products $X_{ij}Y_{ji}$, when nonzero, are constant in each row $i$. If $Y_{ji}=1$ the associated minor of $X$ is saturated as well whenever its matching family is nonempty; thus a zero at such an entry means that local matching choice is absent. Full support of doubleton signatures assures at least one nonzero off-diagonal entry in each row. Multiply row $i$ of $X$ by a sign $\gamma_i$ to make all its off-diagonal entries nonnegative. This preserves the exceptional subset: it multiplies the sign table by the affine function given by common factor $\prod_j\gamma_j$ and factor $\gamma_i$ whenever mark $i$ belongs to the chosen subset (in the doubleton omitting $i$ the resulting factor is $\gamma_i$). Thus normalized doubleton signs are all positive.

The cofactor matrix of $Y$ is negative on the diagonal and positive off it. Singleton sign saturation gives, for each row $i$, a sign $s_i$ such that the cofactor matrix of $X$ has sign $-s_i$ on diagonal entry $i,i$ and $s_i$ off diagonal in that row.

## 2. Every singleton sign is negative

Write
```text
X = [ a u v ]
    [ w b p ]
    [ q r c ]
```
where the six off-diagonal entries are nonnegative. If $s_1$ is negative, the off-diagonal cofactors $pq-wc$ and $wr-bq$ are strictly negative, so $w,q>0$, $b,c>0$ and
```math
c>pq/w,\qquad b>wr/q.
```
If $s_2,s_3$ were positive, their cofactors $vr-uc$ and $up-vb$ would be strictly positive. This forces $u,v>0$ and $c<vr/u$, $b<up/v$. Multiplying the first two bounds gives $bc>pr$ and the last two give $bc<pr$. Thus exactly one negative row sign is impossible, with cyclic relabeling covering the other cases.

If $s_1,s_2$ are negative and $s_3$ positive, use $b>wr/q$ from the first row and $a>uq/r$ from the second (the cofactor $uq-ar$ is negative). Hence $a,b,q,r>0$. From the positive cofactors $up-vb$ and $vw-ap$ we get $u,v,w,p>0$ and the upper bounds $b<up/v$, $a<vw/p$. The bounds on $b$ give $vwr<upq$, while those on $a$ give $upq<vwr$. This excludes exactly two negative row signs. Division was only by entries just shown positive, so zero possibilities were not lost.

Suppose all $s_i$ are positive. If any diagonal entry of $X$ is nonpositive, expand the determinant on that row: its diagonal cofactor is negative, its off-diagonal cofactors are positive and at least one corresponding off-diagonal entry is positive. Thus the determinant is positive. If all diagonal entries are positive and the determinant were negative, $X^{-1}$ would have positive diagonal and negative off-diagonal entries. Write $z=X\mathbf{1}>0$. Then $X^{-1}\operatorname{diag}(z)$ has positive diagonal, nonpositive off-diagonal entries and row sums one. It is therefore strictly diagonally dominant, and its determinant is positive: continuously scale the off-diagonal entries to zero, preserving strict row dominance and hence nonsingularity. This contradicts a negative inverse determinant. The determinant is nonzero by the empty matching stratum. So all-positive singleton signs imply positive $\det X$, and every signature has positive sign in this normalization, contrary to odd interaction.

Therefore all singleton signs are negative. The product of the eight normalized signs is odd, and the doubleton and full signs are positive, so the empty sign and $\det X$ are positive. Multiplying by the factor $(-1)^{|S|}$ for a marked subset $S$ now leaves exactly the full signature negative. This proves the assertion, including the case where one off-diagonal double-deletion choice is absent.

## Consequences and limits

In this planar-block branch every empty/full matching overlay in the three-track picture must route through a 3-cycle, not the identity or a transposition: otherwise separate exchanges would yield a sign rectangle containing the exceptional full signature. A Little witness whose two marked edges are on the same bundle with opposing membership bits is excluded, because none of its six lifts could use all three marks. A fixed mark in the witness data must be used in its fixed complementary matching. The theorem does **not** exclude the full exceptional stratum. The [determinant-only barrier](TWO-BLOCK-COFACTOR-BARRIER.md) already shows why compatible abstract response signs alone do not generally exclude odd interaction. The proof uses exact comparative inequalities and a standard strict diagonal-dominance argument, not the enumeration of graph orders. No independent review or priority claim.
