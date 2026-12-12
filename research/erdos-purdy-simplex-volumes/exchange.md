# What changes when two equal-volume products share factors

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. A written structural result for [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373), with an author check and [example calculations](check_exchange.py). No independent review or Lean verification.

## Comparison theorem

Consider the lifted or unpinned [weighted reduction](triangles.md) in ambient dimension $2r$, $r\ge2$. The lifted columns are $(x_i,h)$ with the same $h\ge0$ for every vertex. At zero height we obtain the prescribed-origin problem. Each edge is an $r$-set of arcs on whose product the volume, or the lifted Gram determinant, is positive and constant. The constants need not agree between edges for the upper bounds below.

Write $U_i$ for the direction plane of the ellipse at $i$, $A_i$ for its two-column shape matrix, $D_i=A_iA_i^T$ and $c_i$ for its center. The plane, center and $D_i$ depend on the vertex. The positive coefficients $b_i(E)$ and the mean $m_E$ of the [dual basis identity](centers.md#the-dual-basis) may depend on the edge.

Let $E,F$ be distinct edges, and let $q=|F\setminus E|=|E\setminus F|$. Then the following hold.

1. Among their common vertices at most $q-1$ have $b_i(F)>b_i(E)$, and at most $q-1$ have $b_i(F)\lt b_i(E)$. There is no assumption that the differing factors are in general position.
2. If $s$ common vertices are [sinks](links.md#sinks-and-blockers) on $E$ and nonsinks on $F$, then $2s\le q$ at zero height and $2s\le q-1$ at positive height or unpinned. This also applies with the edges interchanged. Both bounds on $s$ are sharp for comparisons of two edges, even if every two direction planes meet only at zero.

The coefficient comparison controls changes of the speeds in the normalized frame. The sink comparison counts several changes at once. At positive height the case of two replacements was noted in the [earlier handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-7648904541). Below we deduce a one-edge theorem under a connectivity hypothesis. That hypothesis is a remaining restriction, so these statements alone do not give the unrestricted asymptotic.

## Proof of the coefficient comparison

Extend $b_j(E)$ and $b_j(F)$ by zero outside the respective edges. Write $\Delta_j=b_j(F)-b_j(E)$. At positive height include a fixed origin of weight $1/h^2$ when taking a weighted mean. In the unpinned case take the ordinary weighted mean. Write $B_F$ for the total weight on $F$, including the fixed weight when present. At zero height the origin is the fixed mean, with no extra weight.

Put $z_j=c_j-m_E$ and $z=m_F-m_E$. Subtracting the two matrix identities, expressing both scatters about $m_E$, gives

```math
 \sum_j\Delta_j D_j=\sum_j\Delta_j z_jz_j^T-B_Fzz^T. \tag{1}
```

At zero height omit the last term. In the two free-mean cases the extra origin, if present, has unchanged weight. Recentering the scatter of $F$ subtracts exactly the displayed rank-one term.

Let $S$ be the common vertices with $\Delta_i>0$ and write $p=|S|$. Assume $p>0$. The $2r$ columns formed by the $A_j$ for $j\in E$ are a basis. Take $L$ to be the map extracting the $2p$ coordinates on $S$ in that basis. Thus $LA_i$ is a coordinate inclusion for $i\in S$ and vanishes on the other factors of $E$.

Apply $L$ and its transpose to (1). The left side is positive definite in $2p$ dimensions, since the terms indexed by $S$ give a positive diagonal matrix and the other surviving terms are positive semidefinite. On the right only the terms from $S$ and $F\setminus E$ can supply positive directions. One of these terms vanishes. Indeed take the first vertex $i$ of $S$ in the [structure order](structure.md). Its offset $z_i$ lies in the span of strictly earlier direction planes of $E$, so $Lz_i=0$. The extra plane used to derive the positive-height identity projects to zero in the original space. The positive terms therefore have combined rank at most $p-1+q$. This gives $2p\le p-1+q$. Reverse the comparison for decreases.

This argument also bounds increases from $E$ to a convex combination of coefficient vectors of other edges. Here $q$ is the number of vertices outside $E$ in their union. For $q\ge1$ average (1) before the projection. All recentering terms retain the same nonpositive sign.

## Proof of the sink comparison

Project orthogonally onto the direct sum $V$ of the $s$ planes of the changed sinks of $E$, and denote this projection by $P$. It suffices to take $s>0$. Every center on $E$ projects to the projection of $m_E$, including the fixed origin when applicable. Every other direction plane on $E$ is perpendicular to $V$.

For a changed sink $i$ the restriction of $D_i$ to its plane is a positive scalar $R_i^2$ times the identity. Also $b_i(E)R_i^2=1$. On $F$ the [dual basis formula](centers.md#the-dual-basis) gives

```math
 A_i^T T_F^{-1} A_i=b_i(F)^{-1} I_2,\qquad
 T_F=I+\mathop{\mathrm{scatter}}_F\succeq I.
```

Consequently $b_i(F)\ge b_i(E)$. Equality would force $T_F^{-1}$ to fix $U_i$ pointwise, since the difference from the identity is semidefinite. Then all centered offsets on $F$ are perpendicular to $U_i$, and so are all its other planes by the off-diagonal dual basis formula. The circle would still be a sink. Hence every such coefficient strictly increases.

In (1) restricted to $V$ the left side is now positive definite. On the right all old offsets have zero projection. The $q$ vectors $Pz_j$ from new vertices must span $V$, giving $2s\le q$.

Suppose equality holds and the mean is free. The $q$ projected vectors are then independent. The weighted mean of the projected offsets on $F$ is $Pz$, a positive linear combination of all $q$ vectors. Since $q\ge2$, this is neither zero nor any one of them. On the other hand take the first vertex of $F$ in the structure order whose direction plane projects nontrivially onto $V$. Such a vertex exists because the planes on $F$ span the space. Its center must project to the mean, because its offset from $m_F$ lies in the span of preceding planes. Its offset from $m_E$ thus projects to $Pz$, impossible since this projection must be zero or one of the $q$ vectors. This proves the stronger bound.

## A consequence for connected links

Suppose a finite pattern in the positive-height or unpinned problem covers every pair and has an edge. Assume that for every vertex $i$ one can pass between any two edges containing it by a chain of edges all containing $i$, replacing at most two factors per step. Then the pattern consists of one edge.

Indeed choose a sink $i$ of any edge. The sink comparison propagates its status through the whole chain at $i$. Pair coverage now puts every other plane in $U_i^\perp$. Hence $i$ is in every edge by spanning. Use the [common projection at the sink](links.md#the-link-at-a-sink) to remove it. The resulting lifted problem has positive height. In the initially lifted case the removed column has a nonzero component in its own plane, so its line does not meet the other columns' affine space at height $h>0$. In the unpinned case the new height is the circle radius. Pair coverage and all the required chains pass to the reduced pattern, since the removed vertex was compulsory. Iterate, stopping at order one where pair coverage allows only one vertex.

Equivalently, a minimum maximizing support with polynomial strictly above $r^{-r}$ must have a vertex with disconnected incident edges under these moves. Pair coverage on such a support follows by merging weights of any uncovered pair, as in the weighted reduction.

## Examples with the maximum number of changes

Take any $s\ge1$. Use $q=2s$ at zero height and $q=2s+1$ for either free mean. Put $r=s+q$. Split the space orthogonally as $V\oplus W$ of dimensions $2s$ and $2q$. Take $s$ shared unit circles centered at zero on orthogonal coordinate planes in $V$. Write $X$ for the matrix of one point on each, so $X^T X=I_s$.

The $q$ private circles of $E$ are centered at zero on orthogonal coordinate planes in $W$, with common radius $R$. For $F$ take $q$ other pairwise orthogonal planes in $W$ and use radius one. The two decompositions can have trivial intersections across them. In $W=\mathbb R^q\otimes\mathbb R^2$, apply a Householder reflection in the first coordinate space with normal $(1,2,\ldots,q)$. No reflected coordinate vector is proportional to an original one.

Take the centers of the private circles of $F$ to be the columns of a matrix $C$ in $V$ with $CC^T=I_{2s}$. At zero height use the identity. With free mean choose as rows any orthonormal basis of the orthogonal complement of the all-ones vector in $\mathbb R^q$, so $C\mathbf1=0$. The shared points are sinks on $E$. Every shared plane sees nonzero projections of some new centers on $F$, so none remains a sink.

To verify the volumes directly, let $G$ be the ordinary Gram matrix of one point on each arc of $F$. Then

```math
 G=\begin{pmatrix}I_s&X^TC\\ C^TX&I_q+C^TC\end{pmatrix},
 \qquad \det G=2^s.
```

Indeed the lower block has determinant $2^{2s}$ and the Schur complement is $I_s/2$. When $C\mathbf1=0$ the block inverse gives $\mathbf1^T G^{-1}\mathbf1=2s+q$. The determinant after adjoining a common height $h$ is therefore $2^s(1+h^2(2s+q))$ for the free-mean examples. At height zero only $\det G$ is needed.

For $E$ the corresponding expression is $R^{2q}(1+h^2(s+q/R^2))$. In the unpinned problem take the coefficient of $h^2$ in both expressions. This is the squared volume times $((r-1)!)^2$, by subtracting one column from the others before taking the leading term. In each version the expression for $E$ increases continuously from zero to infinity with $R>0$. Thus one can match the two constants. The examples demonstrate sharpness of the sink count. The pattern of only these two edges does not cover pairs across the two private sets.

## Checks and source scope

Run `python3 check_exchange.py` in this directory. It checks the determinant, blocks and projections in explicit instances of the two constructions. The comparison and sharpness in all dimensions are proved above.

The [previous source audit](REVIEW.md) and the [continuation screen](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-7649285446) distinguish the [Erdős–Purdy asymptotic on p. 248](https://www.renyi.hu/~p_erdos/1971-20.pdf#page=3) from equal-area triangles in the plane and from congruent-simplices questions. This continuation uses the earlier ellipse and frame results. No claim of priority or of a general solution is made.
