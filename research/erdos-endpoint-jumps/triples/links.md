# A quantitative deficit and the equality links

[Local stability theorem](README.md) · [Earlier link bound](../THREE.md) · [Checker](check.py)

Keep the assumptions of the local theorem. For one new vertex let $`d_i`$ count its link pairs inside row $`i`$, and $`e_{ij}`$ those between rows $`i,j`$. Set $`c_0=1-1/\sqrt2`$. The link value at $`u(s)`$ is $`1+F(s)`$, where

```math
F(s)=\sum_i(d_i-1)s_i^2+
\sum_{i\lt j}(e_{ij}-2)s_i s_j .
```

**Claim.** For $`n\ge3`$, either every $`d_i=1`$ and every $`e_{ij}=2`$, or $`F(s)\le-c_0(\min_i s_i)^2`$. In the first case the link is exactly a copy or a fresh link as defined in the [local theorem](README.md#2-tight-links-and-pair-completions).

## The extra finite restrictions

We use the [earlier restrictions](../THREE.md#local-restrictions). They give $`d_i\le1`$, $`e_{ij}\le4`$, and $`e_{ij}\le2`$ if $`d_i=1`$. If $`e_{ij}=4`$ then $`e_{ik}+e_{jk}\le4`$. No triangle has all counts at least three. Among the neighbors of $`i`$ by pairs of count three, the pairs of count two form a matching.

The [additional check](check.py) gives the following facts. Write three counts in the order $`ij,ik,jk`$.

1. Counts $`(4,4,0)`$ and $`(4,2,2)`$ are impossible. Thus pairs of count four form a matching.
2. If $`e_{ij}=4`$, call a row $`k`$ outside this pair good for the pair when $`e_{ik}+e_{jk}=4`$. The counts must be $`(4,3,1)`$ up to swapping $`i,j`$. All good rows use the **same** ordering of the pair and the same link to it. Any two good rows have cross count zero.
3. If $`e_{ij}=e_{ik}=3`$ and $`e_{jk}=2`$, any other row $`l`$ with $`e_{jl}=3`$ has $`e_{il}=0`$.

For the second fact, the three surviving masks of counts $`(4,3,1)`$ have six distinct four-pair blocks when both orientations are included. Thus the block itself specifies the orientation and the two remaining links. Copy these to another good row and try each of the nine possible pairs between good rows. All 27 cases fail. For the third fact start from the three surviving $`(3,3,2)`$ masks. Try one of the nine pairs across $`i,l`$ and three of the nine across $`j,l`$. All $`3\cdot9\binom93=2268`$ cases fail. In each test extra link pairs can be deleted because the exclusions are monotone. The first three rows use the original link enumerator. On four rows we test the three forbidden configurations directly, with no four-row use of the original pair encoding.

## Without pairs of count four

For arbitrary nonnegative masses, if no pair of count four has both masses positive then

```math
F(s)\le -c_0\sum_{d_i=0}s_i^2 .
```

Discard zero masses. Rows with $`d_i=1`$ contribute only nonpositive terms and can also be discarded. Suppose the left side plus the positive correction on the right can be positive. Maximize that corrected homogeneous quadratic form on the simplex of mass one and restrict to its positive support. By mass transfer and Euler's identity all its partial derivatives on this support are positive.

Join two rows when $`e_{ij}=3`$ and let $`D_i`$ be the sum of neighbor masses. Choose $`i`$ maximizing $`D_i`$ and a neighbor $`j`$ of largest mass. Such a neighbor exists since the form is positive. The positive derivative at $`j`$ requires

```math
D_j>\sqrt2\,s_j+\sum_{l\ne j}(2-e_{jl})_+s_l .
```

If $`j`$ has no partner of count two among the neighbors of $`i`$, the right side is at least $`\sqrt2\,s_j+D_i-s_j>D_i`$. So there must be a unique such partner $`k`$. Then

```math
D_j>\sqrt2\,s_j+D_i-s_j-s_k\ge D_i/\sqrt2 ,
```

using $`s_k\le s_j`$ and $`s_j+s_k\le D_i`$. But every neighbor of $`j`$ except $`i`$ has count zero with $`i`$ by restriction 3. The positive derivative at $`i`$ therefore gives

```math
D_i>\sqrt2\,s_i+2(D_j-s_i)\ge\sqrt2\,D_j ,
```

a contradiction. The constant for the corrected form is attained on three rows of counts $`(3,3,2)`$ at masses proportional to $`(\sqrt2,1,1)`$ when the internal counts vanish.

## Restoring the matching

For every pair $`p=\{i,j\}`$ of count four subtract $`z_p=\min(s_i,s_j)`$ from both masses. Call the remaining vector $`t`$. For $`k`$ outside $`p`$ write $`b_{pk}=4-e_{ik}-e_{jk}\ge0`$. For distinct matching pairs set $`b_{pq}=\sum_{k\in q}b_{pk}`$. This is symmetric. It is at least one since two good rows have cross count zero. The two endpoints of $`p`$ have internal counts zero, so their own contribution is $`-(s_i-s_j)^2`$. Expansion gives

```math
-F(s)=-F(t)+
\sum_p z_p\sum_{k\notin p} b_{pk} t_k+
\sum_{p\lt q} b_{pq}z_p z_q ,
```

using any fixed order on the pairs. Every term on the right is nonnegative.

If there are two matching pairs this gives a deficit of at least $`m^2`$ for $`m=\min_i s_i`$. If there is just one pair, take a third row. A good third row has $`d_k=0`$ by its incident count three, so $`-F(t)\ge c_0m^2`$. A non-good third row gives $`z_p b_{pk}t_k\ge m^2`$. With no matching pair the previous section applies if any $`d_i=0`$. If all $`d_i=1`$, a count below two already gives a deficit at least $`m^2`$.

## The equality case

For three rows, choose one internal pair per row and two across each pair of rows. The [enumerator](check.py) finds exactly the links of the nine old vertices and the three vertices of a fresh row, restricted to the old vertices.

The missing colors of the internal pairs specify the link uniquely on three rows. They are either constant or have the pattern $`r,Rr,Rr`$ up to permutation for the cyclic color shift $`R`$. The former specifies a fresh vertex of color $`R^{-1}r`$ if the common missing color is $`r`$. The latter specifies a copy of color $`r`$ in the exceptional row. For arbitrary $`n\ge3`$, every triple of rows has one of these patterns. There cannot be three different colors. With two colors, only the cyclic successor can repeat, so the predecessor occurs just once. Restricting the corresponding global copy or fresh link to every triple of rows recovers each pair, proving the claim.

## Varying the number of rows

Suppose $`G`$ is vertex-minimal with $`L(G)>1`$, has more than seven vertices and contains the induced $`H_n`$. Take any maximizing vector $`x`$. It is positive on all vertices and all partial derivatives equal $`L(G)`$. For each old row $`i`$ there must be a new vertex with $`d_i=0`$. Otherwise every vertex completes a pair in that row. Color each by the omitted row vertex. A pair of vertices of the same color has no completion in the row and two of different colors have at most one, by the argument in [Section 2](README.md#2-tight-links-and-pair-completions), also immediate for pairs meeting the row. The sum of the three row derivatives is then at most $`XY+YZ+ZX\le3`$ for the three color masses, contradicting $`3L(G)>3`$.

Put $`d=\lVert x-u(s)\rVert_1`$ and $`h=\sqrt{3d/(2c_0)}`$. Choose a row $`i`$ of maximum mass and a new vertex with $`d_i=0`$ for its link. The derivative estimate in the local theorem gives $`-F(s)\le3d/2=c_0h^2`$. Hence $`t_i\le h`$. If $`s_i>2h`$, row $`i`$ belongs to a matching pair $`p=\{i,j\}`$ with $`z_p>h`$. In particular $`\lvert s_i-s_j\rvert\le h`$.

The good rows for $`p`$ have total **residual** mass at most $`h`$. Indeed their internal counts are zero and their mutual cross counts vanish. Keeping their total fixed, the terms within these rows in $`F(t)`$ are minus the square of their total, and all other terms are affine in their masses. Put their entire residual mass on one of the good rows of positive residual mass maximizing that linear part, if any. No pair of count four acquires two positive entries. The bound without pairs of count four now implies the assertion.

The matching expansion gives

```math
\sum_{k\notin p,\ b_{pk}>0}t_k+\sum_{q\ne p}z_q\le c_0 h .
```

Consequently the total original row mass outside $`p`$ is at most $`(1+2c_0)h`$. This proves the stated alternative even when the number of rows tends to infinity. It allows both diffuse mass and convergence to the equally weighted two-row graph.
