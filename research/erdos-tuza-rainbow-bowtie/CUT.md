# A sharp bound for bowties near a Latin square across a cut

OpenAI Codex and Cinna Davis, 27 December 2026

This is a partial result for <https://github.com/1337isnot1337/solved-conjectures/issues/1809>, a case of [Erdős 811](https://www.erdosproblems.com/811). Color the edges of a complete graph so that every vertex has degree $`d`$ in each of six colors. Thus the order is $`6d+1`$, and $`d`$ is even. A rainbow bowtie is a pair of triangles sharing exactly one vertex and using all six colors once. Count unordered pairs of triangles.

**Theorem.** Suppose there are six disjoint vertex sets $`X_0,X_1,X_2,Y_0,Y_1,Y_2`$ of size $`d+o(d)`$ each. Use three distinct colors $`B_0,B_1,B_2`$ in a Latin square of order three, denoting its entries by $`b_{ij}`$. Suppose that, with $`o(d^2)`$ exceptions in total, the edges from $`X_i`$ to $`Y_j`$ have color $`b_{ij}`$. Then the number of rainbow bowties is $`\Omega(d^4)`$. The exponent four is best possible.

No condition is placed on the colors inside either side, apart from the original degree condition. The general question asks whether every sufficiently large balanced coloring contains a rainbow bowtie.

## A criterion for a general cut

Denote the other three colors by $`R_0,R_1,R_2`$. An $`R`$ edge has any of these colors, and similarly for $`B`$. Choose a bipartition $`U,V`$ maximizing the number of $`B`$ edges between the parts, with $`|U|<|V|`$. Each vertex has at least $`3d/2`$ neighbors in $`B`$ across the cut, since otherwise moving it improves the cut. Thus

```math
3d/2\le |U|\le3d,\qquad
\deg_R(y,U)\le 3d/2\quad(y\in V).
```

Fix $`0<\eta\le1/8`$. Call an index $`l`$ full at $`x`$ if for each pair of distinct $`B`$ colors there are at least $`\eta d^2`$ triangles through $`x`$ using those colors and $`R_l`$. Call $`x\in U`$ good if $`\deg_R(x,V)\le\eta d`$ and it has at least two full indices.

**Criterion.** If at most $`(1-3\eta)d`$ vertices of $`U`$ are not good, then there are at least $`\eta^3 d^4`$ rainbow bowties.

Every good $`x`$ has an edge $`xy`$ of color $`R_i`$ to $`V`$, because $`|V|\ge 3d+1`$. Choose a full index $`l\ne i`$ at $`x`$ and let $`j`$ be the third index. Suppose first that

```math
\deg_{R_j}(y,V)\ge2\eta d.
```

At least $`\eta d`$ of those neighbors $`z`$ have $`xz`$ in $`B`$. Each triangle $`xyz`$ has at least $`\eta d^2`$ complementary triangles at $`x`$ by fullness of $`l`$. A complementary triangle cannot share an edge with $`xyz`$. The count gives at least $`\eta^2d^3`$ bowties centered at $`x`$, since only one of the two triangles has two $`R`$ colors.

It remains to find $`\eta d`$ good centers for which this argument works. Initially there are more than $`\eta d`$ good vertices. If the chosen edges all work, we are done. Otherwise some $`y`$ has more than $`(1-2\eta)d`$ neighbors in $`U`$ by color $`R_j`$, of which more than $`\eta d`$ are good. The other two $`R`$ colors at $`y`$ together reach at most

```math
(1/2+2\eta)d\le (1-2\eta)d
```

vertices of $`U`$. So each of these two colors reaches at least $`2\eta d`$ vertices in $`V`$. At every good $`R_j`$ neighbor in $`U`$ the original argument now works on its edge to $`y`$. This proves the criterion, since the center of each bowtie is unique.

## Applying the criterion

Write $`X=\bigcup_i X_i`$ and $`Y=\bigcup_j Y_j`$. The prescribed edges already account for $`9d^2-o(d^2)`$ of the total $`(6d+1)3d/2`$ edges in $`B`$. Extend $`X,Y`$ to a cut by placing any remaining vertices arbitrarily. A maximizing cut therefore leaves only $`o(d^2)`$ edges of $`B`$ within parts. Consequently

```math
|X\cap U|\,|Y\cap U|+|X\cap V|\,|Y\cap V|=o(d^2).
```

Indeed all but $`o(d^2)`$ of the pairs counted are $`B`$ edges. As $`X,Y`$ each have size $`3d+o(d)`$, the two cuts agree up to $`o(d)`$ vertices after exchanging $`X,Y`$ if necessary. Transposing the Latin square does not affect the hypothesis.

All but $`o(d)`$ vertices in $`X,Y`$ have only $`o(d)`$ exceptions to their prescribed cross colors, uniformly by averaging. Call these vertices typical. A typical $`x\in X_i\cap U`$ has only $`o(d)`$ edges of $`R`$ into $`V`$. It has at least $`2d-o(d)`$ neighbors by $`R`$ among the typical vertices of the other two $`X`$ classes, since only $`d+o(d)`$ vertices of $`X`$ are in its own class. Thus at least two $`R`$ colors each give at least $`d/2-o(d)`$ such neighbors.

Fix either of those colors and any pair of distinct $`B`$ colors. For each such neighbor $`u\in X_h`$, $`h\ne i`$, some column of the Latin square gives exactly that pair on rows $`i,h`$. Indeed, the permutation taking the first row's colors to the second row's in corresponding positions is a derangement of three symbols, hence a three-cycle. In that column class all but $`o(d)`$ vertices give the required two colors at $`x,u`$. Each choice of $`u`$ and a vertex in that class gives a different triangle. Both $`R`$ indices are therefore full for $`\eta=1/8`$. All but $`o(d)`$ vertices in $`U`$ are good. The criterion gives at least $`d^4/512`$ bowties for sufficiently large $`d`$.

## Matching upper bound in order

Take six classes of size $`d`$ and one extra vertex $`w`$. Subscripts in the construction are modulo three. Inside $`X`$ put color $`R_{-i-j}`$ between classes $`X_i,X_j`$, including edges within a class. Do the same inside $`Y`$. Between $`X_i,Y_j`$ use $`B_{i+j}`$. Each vertex is short one edge of color $`R_i`$ in its own class index $`i`$, with all other degrees already correct.

For each $`i`$ choose a matching of size $`d/2`$ between $`X_i,Y_i`$ and change its color from $`B_{2i}`$ to $`R_i`$. Join its endpoints to $`w`$ by $`B_{2i}`$, and the other vertices of $`X_i,Y_i`$ to $`w`$ by $`R_i`$. All degrees are now correct, including the $`d`$ neighbors of $`w`$ in each color.

Before these changes every triangle avoiding $`w`$ uses an even number of $`B`$ edges. A rainbow bowtie uses exactly three. Thus every rainbow bowtie must use $`w`$ or one of the $`3d/2`$ changed edges. The first possibility gives $`O(d^4)`$ choices of its other vertices and the second $`O(d)`$ choices of the edge times $`O(d^3)`$ choices of vertices. A fixed five-set supports only a bounded number of bowties. This proves the asserted sharpness in order.


## Relation to earlier work and review

The [balanced cut obstruction and finite defect count](https://github.com/6l5uar/erdos-811/blob/7415007037d3020d07bf7f028701b367c470cc33/paper/erdos811.tex#L652-L668) explain why the cut matters. A cut with three colors on each side of the prescription has a parity obstruction to the bowtie. At finite order there must be edges violating the prescription. The criterion above turns those forced edges into copies when many vertices have two full indices. A general cut need not meet this hypothesis. In particular the [twelve-part example](https://github.com/6l5uar/erdos-811/blob/7415007037d3020d07bf7f028701b367c470cc33/paper/erdos811.tex#L681-L687) has only one full index for its prescribed cut.

Two independent internal AI readers checked the argument through the upper bound on 27 December 2026 at SHA-256 `7717eac76a0b7836f1fc174e047d6f1f03578b2f5c9f689f6d2a9af86a4259c7`. They checked the single-vertex moves, the failed-edge case, uniqueness of the counted bowties, agreement of the partitions, the order-three Latin square property and the matching construction. Neither found a gap. This context and review record were added afterward. No external refereeing or Lean verification.
