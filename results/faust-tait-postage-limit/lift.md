# Filling every integer in a good block

Here we give the higher-order version of the [two-stamp covering lemma](https://github.com/1337isnot1337/solved-conjectures/blob/b5cba6bee2bb321425ab09f46f716cfcb6fe2e9e/research/rohrbach-finite-bases/cover.md). The role of the extra position rows is to choose the correct coarse sum from $`h`$ possibilities before we know the representing edge.

## Statement

Take a fixed finite simple $`h`$-uniform hypergraph, $`h\ge2`$, with arbitrary integer marks $`a_v`$. The sum of an edge is the sum of its marks. Partition possible sums into buckets of consecutive integers. Assume

* each used sum has exactly $`g\ge1`$ edges,
* the edges in each bucket are pairwise vertex-disjoint, and
* for each edge there is only one bucket incident to every vertex in it.

Here incidence means that the vertex belongs to some edge with sum in the bucket. Call $`m`$ good if $`m-h+1,\ldots,m`$ are all used and in the same bucket.

For arbitrarily large integers $`P`$ with successive available ratios tending to one, we construct finite integer sets $`A_v`$ with

```math
 |A_v|\le(1+o(1))(P/g)^{1/h},\qquad
 A_v\subseteq P[a_v-o(1),a_v+1+o(1)]
```

such that every good block $`[mP,(m+1)P)\cap\mathbb Z`$ is covered by sums using one point from each vertex of an edge. We assume at least one edge, as otherwise there are no good blocks.

## Matrices

Order the vertices of each edge arbitrarily. For every exact sum assign its edges bijectively to the slots $`0,\ldots,g-1`$, which can be reused at another sum in the bucket. Start with the $`b_0`$ occupied buckets and pad with empty buckets to have $`b`$ in all, with $`b-1\ge hb_0`$. Take $`d=hb+1`$ rows, one slot and $`h-1`$ position rows for each bucket, plus one global row.

Give a vertex $`v`$ an input column $`X_v=(T_v,Z_{v,1},\ldots,Z_{v,b-1})^{\mathsf T}`$ and a $`d\times b`$ integer matrix $`U_v`$.

* In an incident bucket make its slot row zero. For $`1\le i\lt h`$ make position row $`i`$ read $`T_v`$ if this is the $`i`$-th vertex of the incident edge, and zero otherwise. There is at most one incident edge in that bucket.
* Leave the rows at every other bucket free.
* Make the sum of all rows read $`T_v`$ by choosing the global row last.

For each edge $`(v_1,\ldots,v_h)`$ concatenate its matrices horizontally and delete the common bucket's slot row to get a square matrix $`W`$. We may choose the free coefficients simultaneously to make every $`W`$ nonsingular.

For a single edge, adding all other retained rows to the global row gives $`\sum_i T_{v_i}`$. Together with the retained position rows of its bucket this determines all $`h`$ first coordinates. On the remaining $`h(b-1)`$ rows the $`Z`$ columns can be specialized to a permutation matrix. Each row in another occupied bucket is free on at least one vertex. Assign each such row a different column from an available vertex, possible greedily since there are at most $`hb_0`$ such rows and each vertex has at least that many columns. Padded buckets are free everywhere and fill the rest. Hence each determinant is a nonzero polynomial. Their product has a nonvanishing integer specialization by induction and the univariate root bound.

## The lattices

Index all rows by $`0\le j\lt d`$. Let $`D`$ be a positive common multiple of $`d!`$ and all absolute determinants just obtained. For $`p\equiv1\bmod D`$ tending to infinity put

```math
 m_j=p+jD,\qquad P=\prod_j m_j,\qquad
 q=\left\lceil\left(\frac{\max_j m_j}{g}\right)^{1/h}\right\rceil .
```

The moduli are pairwise coprime by the difference argument in [the block construction](joint.md), and $`P\sim p^d`$ gives the asserted successive ratios. For any edge, write $`\Lambda`$ for the diagonal of its retained moduli. As there, $`X\mapsto WX\bmod\Lambda`$ on integer vectors is onto and its kernel is $`R\mathbb Z^{hb}`$ with

```math
 R=W^{-1}\Lambda W=pI+J
```

for a fixed integer matrix $`J`$. In particular on any prescribed solution class, the coordinates of $`Y=R^{-1}X`$ can be shifted independently by arbitrary integers. We have $`WY=\Lambda^{-1}WX`$.

## The points

Give $`v`$ an additional integer input $`0\le r_v\lt q`$. In the slot row of each incident bucket, if $`v`$ is the $`i`$-th vertex of the edge and its slot is $`l`$, use the offset

```math
 q^{i-1}r_v+\mathbf1_{i=h}\,lq^h .
```

Set all position and nonincident offsets to zero. Put minus the sum of the slot offsets in the global row. Write $`O_v`$ for this vector. Use all the scalar inputs and all integer inputs $`X_v\in[-H,p+H]^b`$ with $`H`$ a sufficiently large constant fixed below. Let $`A_v`$ consist of the resulting integer values

```math
 L_v=P a_v+\sum_j(P/m_j)(U_vX_v+O_v)_j .
```

The row entries in this formula are signed, without modular reduction. Their sum is $`T_v`$ and each is $`O(p)`$, uniformly over the inputs for fixed data. Since $`1/m_j=1/p+O(1/p^2)`$,

```math
 L_v/P=a_v+T_v/p+O(1/p),\qquad
 |A_v|\le q(p+2H+1)^b\sim(P/g)^{1/h}.
```

## Solving for a target

Take an arbitrary integer $`S`$ with $`m=\lfloor S/P\rfloor`$ good. For each row let $`z_j\in[0,m_j)`$ be the integer determined by $`(P/m_j)z_j\equiv S\bmod m_j`$. In the good bucket let $`a`$ be the slot row and $`c_i`$ its position rows.

Since $`z_a\lt gq^h`$, write

```math
 z_a=lq^h+\sum_{i=1}^h q^{i-1}r_i,\qquad
 0\le l\lt g,\quad 0\le r_i\lt q .
```

Put $`u_i=z_{c_i}/m_{c_i}`$ for $`i\lt h`$. Take

```math
 s=\left\lfloor S/P-\sum_{i\lt h}u_i\right\rfloor
 \in\{m-h+1,\ldots,m\}.
```

Use the ordered edge with sum $`s`$ and slot $`l`$. This assigns $`r_{v_i}=r_i`$, so all offsets on that edge are now known. Write $`O=\sum_i O_{v_i}`$. Stack the inputs into $`X`$ and solve the retained congruences $`WX\equiv z-O\bmod\Lambda`$, without the box constraint. The slot equation already holds. Hence $`\sum_i L_{v_i}\equiv S\bmod P`$ by the Chinese remainder theorem.

Let $`Y_i`$ denote the first coordinate of the $`i`$-th block of $`Y=R^{-1}X`$. The position rows give $`Y_i=(WX)_{c_i}/m_{c_i}\equiv u_i\bmod1`$ for $`i\lt h`$. The sum of all retained linear rows reads the sum of the first coordinates. Consequently

```math
 \frac1P\sum_i L_{v_i}=s+\sum_i Y_i+e,
 \qquad e=\sum_j O_j/m_j=O(1/p).
```

The error estimate uses the zero sum and $`O(p)`$ size of the offsets, including those from other incident buckets. The congruences allow us to choose representatives as follows.

```math
 Y_i=u_i\quad(i\lt h),\qquad
 Y_h=S/P-s-\sum_{i\lt h}u_i-e .
```

Take all remaining coordinates in $`[0,1)`$. The definition of $`s`$ gives $`-C/p\le Y_h\le1+C/p`$ for some fixed $`C`$. Now $`X=(pI+J)Y`$ remains integral, and it lies in the required box if $`H`$ exceeds $`C`$ plus twice the largest absolute row sum over all the $`J`$ matrices, for sufficiently large $`p`$. The exact sum identity gives $`\sum_i L_{v_i}=S`$. This proves coverage, including targets touching the endpoints.
