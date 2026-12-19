# The center restriction in arbitrary dimension

The following is a structural result for the [weighted reduction](triangles.md). Use the unpinned and lifted classes from the [link argument](links.md), with $`r\ge 2`$. Each factor on an edge is a plane ellipse. For lifted products take the centers in the original $`2r`$ coordinates and include the origin in the center set.

**Theorem.** Suppose a finite pattern covers every pair of its vertices and contains an edge. It consists of just one edge in either of the following cases.

1. The entire center set lies in an affine subspace of dimension at most four.
2. The problem is lifted and the center set on **each edge** spans at most two dimensions. The two-dimensional spaces may be different.

Consequently, under either center restriction the supremum of the weighted polynomial is $`r^{-r}`$ at every order. Indeed one can pass to a pair-covered support of minimum size among the maximizers, discarding isolated vertices. The hypotheses persist. On one edge the arithmetic-geometric mean bound is sharp, and orthogonal circles with a common center realize the product. This does not restrict the dimension of the center set in the general reduction.

## The dual basis

Use the [structure theorem](structure.md), adjoining the extra circle as in [the lifted argument](links.md#the-class-used-for-the-induction) when the height $h$ is positive. Write $`U_i=\mathop{\mathrm{im}} A_i`$ for the direction plane, $c_i$ for the center and $`D_i=A_iA_i^T`$. One matrix $A_i$ can be used throughout because changing its circle coordinates only applies a right orthogonal factor.

For every edge $E$, fix the positive weights $`b_i(E)`$ supplied by the structure theorem, abbreviated to $b_i$ on that edge. Use the following conventions for its mean $m_E$ and scatter matrix $T_E$.

* In the unpinned case use just the listed centers on $E$, with their weights.
* At height $`h>0`$ include also the origin with weight $`1/h^2`$. This is the weight of the added circle by restricting the matrix identity to its new two-plane.
* In the pinned case $`h=0`$ use the origin as a fixed mean, with no extra term in the scatter.

With a free mean use the weighted mean, including the extra term when present. In sums marked by a star include that same extra term. We have

```math
T_E=I+\sum_{j\in E}^{*} b_j(c_j-m_E)(c_j-m_E)^T
    =\sum_{j\in E} b_j D_j,\qquad
A_i^T T_E^{-1} A_j=\delta_{ij} b_i^{-1} I_2
\quad (i,j\in E).
```

Indeed the columns $`\sqrt{b_i}A_i`$ form a square basis, which gives the inverse identity. There is an order of the vertices on the edge such that

```math
A_i^T T_E^{-1}(c_j-m_E)=0 \qquad(j\le i).
```

This follows because each centered offset lies in the span of the earlier planes. The added two-plane projects out in the lifted case.

## Absorbing common vertices

Let $Q$ be the set of vertices in **every** edge for which the chosen $b_i$ is the same on every edge. Suppose the conclusion fails. Then $`J_E=E\setminus Q`$ is always nonempty.

Form a fixed background from $Q$ and the extra origin when present. Let $o$ be its weighted mean and $B$ its total weight. In the pinned case use $`o=0`$ as fixed mean. When there is no background (unpinned with $`Q=\varnothing`$), choose $o$ in the affine span of all centers and set $`B=0`$. Write

```math
T_0=I+\sum_{q\in Q}^{*} b_q(c_q-o)(c_q-o)^T,\qquad
P=T_0^{-1/2},\quad F_i=PA_i,\quad V_i=PU_i,\quad
z_i=P(c_i-o),\quad u_E=P(m_E-o).
```

The following identity uses the vanishing first moment of the background when the mean is free. For a fixed mean omit the $B$ term, with $`u_E=0`$.

```math
M_E=P T_E P
 = I + B u_E u_E^T
     + \sum_{j\in J_E} b_j(z_j-u_E)(z_j-u_E)^T .
```

Write $`R_E=M_E^{-1}`$ and $`S_E=\mathop{\mathrm{im}}(M_E-I)`$. Thus $S_E$ is spanned by the displayed offsets with positive weights. In particular it equals the span of the $z_j$ on $J_E$ when the mean is fixed or $`B>0`$. With no background it is the direction space of the affine span of the centers on $E$. In every case $`I-R_E`$ is positive semidefinite with image $S_E$. The dual identities become

```math
F_i^T R_E F_j=\delta_{ij}b_i^{-1}I_2,\qquad
F_i^T R_E(z_j-u_E)=0\quad(j\le i).
```

Call $`i\in J_E`$ terminal on $E$ if $`V_i\perp S_E`$. The last member of $J_E$ is terminal. Indeed $`F_i^T R_E`$ kills every listed offset in the sum over $J_E$ and also $u_E$ when $`B>0`$, by the weighted mean identity. Since $`R_E S_E=S_E`$, the claim follows. More generally, with fixed mean or $`B>0`$ the last member with $`z_j\ne 0`$, if present, is terminal. The later listed offsets all equal $`-u_E`$, so their contribution combines with the background in the mean identity. In the case of no background the last vertex whose center differs from any prescribed center $z$ is terminal, provided such a vertex exists. If there are later vertices they all have center $z$ and the same argument applies.

## Two lost dimensions

Let $W$ be the span of all $z_j$, including those for $Q$. For every vertex outside $Q$, projection of $V_i$ to $W$ has rank two. Otherwise take $`0\ne v=F_i a\perp W`$. In every incident edge $`R_E v=v`$, so $`\lVert v\rVert^2=b_i^{-1}\lVert a\rVert^2`$. Also $v$ is perpendicular to all other planes by the dual identities and pair coverage. As every edge spans, $i$ is mandatory and its weight is fixed, contradicting $`i\notin Q`$.

A terminal vertex therefore gives $`\dim S_E\le\dim W-2`$. Under hypothesis 1 this gives $`\dim S_E\le2`$ on every edge. The same conclusion under hypothesis 2 follows directly since $S_E$ lies in the transformed span of that edge's centers with the origin.

Fix a vertex $i$ terminal somewhere. In those coordinates $`F_i^T F_i=\rho_i I_2`$ for some $`\rho_i>0`$. The vertex must be nonterminal on some other incident edge $G$. Otherwise its whole plane would be orthogonal to every other plane by pair coverage, so it would be mandatory with constant weight. On $G$,

```math
F_i^T(I-R_G)F_i=(\rho_i-b_i(G)^{-1}) I_2 .
```

The scalar is strictly positive by nonterminality. Thus $`S_G`$ has dimension exactly two and meets $`V_i^\perp`$ trivially. As $`R_G(z_i-u_G)`$ lies in this intersection, necessarily $`z_i=u_G`$.

## Closing the two cases

**Fixed mean or positive background weight.** A vertex $i$ terminal somewhere satisfies $`z_i\in V_i^\perp`$ from its terminal edge. In the nonterminal edge $G$ it has $`z_i\in S_G`$, hence $`z_i=0`$. If any edge had a nonzero $z_j$ outside $Q$, the last such vertex would be terminal, a contradiction. Thus all $S_E$ vanish, also impossible since a terminal vertex must be nonterminal somewhere. This proves both lifted cases and handles nonempty $Q$ in the unpinned problem.

**No background.** Here we use hypothesis 1. There is an edge $G$ with $`\dim S_G=2`$, by taking any terminal vertex and an edge on which it is nonterminal. Then $`\dim W=4`$. On every edge of center dimension two the terminal vertices have at least two distinct centers. To see this, take the last vertex and the last vertex with center different from its center. For each terminal $j$ on $G$,

```math
W\cap V_j^\perp=S_G .
```

Indeed both spaces have dimension two. Choose one such $j$ and take an edge $H$ on which it is nonterminal. Then $`\dim S_H=2`$ and $`S_H\cap S_G=0`$. The two affine center planes of $G,H$ meet at just $z_j$. Choose a terminal vertex on each edge whose center differs from $z_j$. Each of the two chosen centers lies outside the other's affine plane.

These two vertices cannot be covered together. On a covering edge they cannot both be nonterminal, since they would both be at the mean. But if either one is terminal, the other center lies in its translate of $`W\cap V_i^\perp`$, precisely its original affine center plane. This final contradiction proves the theorem.

The proof is a written argument, with no independence assumption on speeds or origins across edges. It gives no conclusion for an unrestricted family whose centers exceed the stated dimensions.
