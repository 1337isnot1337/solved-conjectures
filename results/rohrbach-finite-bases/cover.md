# Lifting a prescribed block to a complete interval

Here is the part of the construction that gives **exact coverage**. It uses the simultaneous linear maps from the [sumset lifting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/64c2960a0fb055a4624030c1a9952e9e24516041/research/erdos-819-quasi-sidon/sharp/lifting.md). We give the needed construction and the surjectivity argument in full. The position coordinate will select one of two possible coarse sums *before* we know which edge to use.

## Hypotheses and conclusion

Fix a finite simple graph on $`V`$ with integer marks $`0\le h_v\lt M`$. Call $`h_v+h_w`$ the sum of the edge $`vw`$. Partition the integers into buckets $`[jB,(j+1)B)`$ of some fixed positive integer width $`B`$. A bucket is incident to a vertex if it contains a sum of an edge through that vertex. Assume the following.

* Every sum used has exactly $`g\ge1`$ edges.
* Within each bucket the edges form a matching.
* The ends of each edge share just one incident bucket.

Call $`m`$ **good** if both $`m-1`$ and $`m`$ are used and in the same bucket. We will find arbitrarily large integers $`P`$, with ratio of successive available values tending to one, and finite subsets $`A_v`$ of the integers such that

```math
 \begin{gathered}
 |A_v|\le(1+o(1))\sqrt{P/g},
 \qquad A_v\subseteq P[h_v-o(1),h_v+1+o(1)],
 \\ {}[mP,(m+1)P)\cap\mathbb Z
 \subseteq\bigcup_{vw\in E}(A_v+A_w)
 \quad\text{for every good }m .
 \end{gathered}
```

All graph data are fixed in the limit. We can assume there is at least one edge.

## Linear maps with a common choice at each vertex

Orient the edges arbitrarily. For **each sum** assign its edges bijectively to the slots $`0,\ldots,g-1`$. They can be reused at another sum in the same bucket. Take a list of all incident buckets and pad it with empty buckets until its size $`b`$ is at least $`2|V|+2`$. Use $`d=2b+1`$ rows, a slot row and a position row per bucket and one global row. Write

```math
 X_v=(T_v,Z_{v,1},\ldots,Z_{v,b-1})^{\mathsf T}.
```

At each vertex choose an integer $`d\times b`$ matrix $`U_v`$ on these variables.

* For every incident bucket make the slot row zero. Make the position row read $`T_v`$ at a left endpoint and zero at a right endpoint. This is well-defined by the matching hypothesis.
* For every other bucket leave the rows free.
* Set the global row so the sum of all rows reads $`T_v`$.

For an edge from $`v`$ to $`w`$, delete the common bucket's slot row from $`[U_v\ U_w]`$ to get a square matrix $`W`$. We choose the free coefficients so that all these matrices are nonsingular.

Indeed for one edge, adding all other rows to the global row gives $`T_v+T_w`$. The common position row gives $`T_v`$. On the remaining $`2b-2`$ rows, fill the $`Z`$ columns by a permutation matrix. Each row is free on at least one side because there is no other shared bucket. At most $`2(|V|-1)\le b-1`$ rows are forced to use either given side. Assign these first to distinct columns on that side, then match the rest arbitrarily. Thus the determinant polynomial is nonzero for each edge. The product of these polynomials is nonzero and takes a nonzero value over the integers by induction on the number of variables and the univariate root bound.

## Residues and the kernel

Index the rows by $`0\le j\lt d`$. Take a positive common multiple $`D`$ of $`d!`$ and all the absolute determinants just obtained. For $`p\equiv1\pmod D`$ tending to infinity set

```math
 m_j=p+jD,\qquad P=\prod_{j=0}^{d-1}m_j,\qquad
 q=\left\lceil\sqrt{\frac{\max_j m_j}{g}}\right\rceil .
```

The moduli are pairwise coprime, since a prime dividing one and a nonzero difference of two would divide $`D`$ and $`p`$. They are also coprime to all the determinants. We have $`P\sim p^d`$, giving the stated ratios.

For a fixed edge and its $`W`$, take $`\Lambda`$ diagonal with the moduli of the retained rows. The map $`X\mapsto WX\bmod\Lambda`$ from $`\mathbb Z^{2b}`$ onto these residues is surjective. Indeed, $`W`$ is invertible modulo each modulus and one can combine solutions by the Chinese remainder theorem. Its kernel is $`R\mathbb Z^{2b}`$, where

```math
 R=W^{-1}\Lambda W=pI+J,
 \qquad J=W^{-1}\mathop{\mathrm{diag}}(jD)W .
```

Here the diagonal uses the retained indices. The matrix $`J`$ is integral by the adjugate formula and independent of $`p`$. The columns of $`R`$ are in the kernel and its determinant is the index $`\det\Lambda`$. In particular, on any solution class the vector $`Y=R^{-1}X`$ is specified modulo $`\mathbb Z^{2b}`$ and may be shifted by any integer vector. The relation between the two coordinate systems is

```math
 WY=\Lambda^{-1}WX .
```

## The point sets

Give each vertex an additional integer input $`0\le r_v\lt q`$. Define the offset vector $`O_v(r_v)`$ by the following rules. In each incident bucket with edge slot $`l`$ put in the slot row

```math
 r_v\quad\text{at the left end},\qquad
 lq^2+q r_v\quad\text{at the right end}.
```

Put minus the sum of these entries in the global row, and zero elsewhere. For a sufficiently large **fixed** integer $`H`$ use all integer inputs $`X_v\in[-H,p+H]^b`$ and $`0\le r_v\lt q`$. Take $`A_v`$ to be the set of the values

```math
 L_v=P h_v+\sum_{j=0}^{d-1}(P/m_j)(U_vX_v+O_v)_j .
```

Use these integer expressions directly, with signed entries. The vectors in the sum have entries $`O(p)`$ and row sum $`T_v`$. Since $`1/m_j=1/p+O(p^{-2})`$, we have

```math
 L_v/P=h_v+T_v/p+O(1/p),\qquad
 |A_v|\le q(p+2H+1)^b\sim\sqrt{P/g}.
```

## Solving for an arbitrary target

Let $`S`$ be any integer in a good block $`[mP,(m+1)P)`$. For each row $`j`$ take $`z_j\in[0,m_j)`$ satisfying $`(P/m_j) z_j\equiv S\bmod m_j`$. Let $`a,c`$ be the slot and position rows of the shared bucket of $`m-1,m`$.

1. Since $`z_a\lt m_a\le gq^2`$, write $`z_a=lq^2+r_v+q r_w`$ uniquely with $`0\le l\lt g`$ and the two scalar inputs in range. The symbols $`v,w`$ designate the left and right ends to be determined.
2. Put $`u=z_c/m_c`$ and $`s=\lfloor S/P-u\rfloor`$. Then $`s\in\{m-1,m\}`$. We can now take the edge from $`v`$ to $`w`$ with sum $`s`$ and slot $`l`$. This specifies both entire offset vectors.
3. With $`O=O_v+O_w`$, solve $`WX\equiv z-O\bmod\Lambda`$ on the retained rows, stacking $`X_v,X_w`$ into $`X`$. This is possible by surjectivity. The deleted row is already correct by step 1. Hence for every solution $`L_v+L_w\equiv S\bmod P`$, even before imposing the box restriction.

Write $`Y_L,Y_R`$ for the two coordinates of $`Y=R^{-1}X`$ corresponding to $`T_v,T_w`$. We have the **exact** identities

```math
 Y_L=(WX)_c/m_c,\qquad
 Y_L+Y_R=\sum_{j\ne a}(WX)_j/m_j,\qquad
 (L_v+L_w)/P=s+Y_L+Y_R+e ,
 \qquad e=\sum_j O_j/m_j .
```

The first two follow from the position row and the sum of the rows of $`W`$. The error $`e`$ is $`O(1/p)`$ uniformly in the scalar inputs, since the offsets are $`O(p)`$ with row sum zero. There is no offset at the position row, so $`Y_L\equiv u\bmod 1`$. By the congruence from step 3 we can choose both representatives as follows.

```math
 Y_L=u,\qquad Y_R=S/P-s-u-e .
```

Choose every other component of $`Y`$ in $`[0,1)`$. We have $`0\le S/P-s-u\lt1`$. Thus all components lie between $`-C/p`$ and $`1+C/p`$ for some constant $`C`$ independent of $`p,S`$. Now $`X=(pI+J)Y`$ is integral, since we changed the initial $`Y`$ by an integer vector. Its entries are in $`[-H,p+H]`$ once we take $`H`$ larger than $`C`$ plus twice the largest absolute row sum among the finitely many matrices $`J`$ and take $`p`$ large. The exact identities give $`L_v+L_w=S`$, as required.
