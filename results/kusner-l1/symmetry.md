# The sharp Manhattan bound with commuting symmetries

**Partial theorem, 12 December 2026.** Let $X$ consist of $m\ge2$ points at pairwise Manhattan distance one in $`\mathbb R^d`$. Translate its centroid to zero. Suppose a group $G$ of signed coordinate permutations preserves $X$ and acts transitively on it. Assume that the real matrices on $X$ invariant under simultaneous application of $G$ to row and column labels commute with one another. Then

```math
 m\le2d.
```

If equality holds, the translated set is exactly $`\{\pm e_j/2:1\le j\le d\}`$. If the group uses only ordinary permutations of coordinates, the stronger bound $m\le d$ holds.

Here are two sufficient conditions for the commutation hypothesis.

- **Transitive abelian action.** After quotienting by the kernel on $X$, the action is regular, since an element fixing one point fixes every point by commutation and transitivity. On identifying $X$ with this abelian group, every invariant matrix is a linear combination of translations.
- **Every pair can be interchanged.** Suppose for every two labels some group element interchanges them. Every invariant matrix is then symmetric. The product of two invariant matrices is still invariant, hence symmetric, so the matrices commute.

The symmetries here must act on the ambient coordinates. Abstract distance permutations of an equilateral set by themselves give no restriction.

## A linear algebra observation

Let a finite collection of linear maps from a real inner product space $V$ to another such space $W$ intertwine orthogonal actions of $G$. Suppose all invariant operators on $V$ commute and the maps have zero common kernel. Then some linear combination is injective.

Indeed take a combination $L$ of maximal rank and let $K=\ker L$. The orthogonal projection onto $K$ is invariant. For any of the original maps $T$, both $`L^{\mathsf T}T`$ and $`T^{\mathsf T}T`$ commute with this projection. Thus $`T(K)`$ is perpendicular to both $`L(K^\perp)`$ and $`T(K^\perp)`$. For sufficiently small nonzero $t$, the map $L+tT$ is still injective on $`K^\perp`$, and maps $K$ orthogonally to that image. Maximal rank forces $T(K)=0$. This holds for every $T$, so $K=0$.

## Applying the observation to thresholds

Let $Y$ be the $2d$ oriented coordinate axes. For real $t\ge0$ form the matrix from $`\mathbb R^X`$ to $`\mathbb R^Y`$ given by

```math
 (T_t)_{u,x}=\mathbf{1}_{\langle u,x\rangle>t}.
```

Each map intertwines the two permutation actions. There are only finitely many different maps, and the integrals below are finite sums weighted by interval lengths.

All points have the same norm $R$ by transitivity. Each column has squared norm integrated over $t$ equal to $R$. The integrated squared distance of two distinct columns is one, since the two oriented half-axes together measure the absolute difference in that coordinate. Thus with $J$ the all-ones matrix,

```math
 \int_0^\infty T_t^{\mathsf T}T_t\,dt
   =\tfrac12 I+(R-\tfrac12)J.
 \tag{1}
```

We have $R\ge1/2$ by the triangle inequality. Hence (1) is positive definite, so the maps have zero common kernel. The observation gives an injection into $`\mathbb R^Y`$ and proves the bound.

**Equality.** Let $m=2d$. An invertible combination $L$ gives an orthogonal intertwiner $`U=L(L^{\mathsf T}L)^{-1/2}`$, since the positive inverse square root of an invariant positive definite matrix is invariant. In particular the invariant vectors on $Y$ form a one-dimensional space, as they do on $X$. Hence $U$ carries the all-ones vector to the all-ones vector up to sign.

Now $`U^{\mathsf T}T_t`$ commutes with its transpose because both are invariant on $X$. Multiplying out gives $`T_tT_t^{\mathsf T}=U T_t^{\mathsf T}T_t U^{\mathsf T}`$. By (1) the integrated Gram matrix on the axes is therefore also $`\tfrac12 I+(R-\tfrac12)J`$. But opposite axes have disjoint supports in every $T_t$. Their entry is zero, so $R=1/2$.

Every pair now attains equality in the triangle inequality through zero. No two points can have a nonzero entry of the same sign on the same coordinate. Each point uses at least one oriented axis, and there are exactly as many points as axes. Each therefore uses just one, giving the claimed set.

**Ordinary coordinate permutations.** When no signs change, instead take $`(S_t)_{j,x}=\mathbf{1}_{x_j>t}`$ with $t$ ranging over the real line. These maps intertwine the actions with target dimension $d$. A vector in their common kernel has sum zero by taking $t$ below every coordinate value. For such a vector $v$, the integrated squared distances of columns give

```math
 \int_{\mathbb R}\|S_tv\|^2\,dt
 =-\tfrac12\sum_{x,y}v_xv_y\|x-y\|_1
 =\tfrac12\|v\|^2.
```

Thus the common kernel is zero and the same observation proves $m\le d$. $\square$

## Scope

This uses the [cut representation](chain.md) with a symmetry restriction. It gives the exact bound for a single orbit under cyclic signed shifts, for example. Two separate orbits and an extra point do not meet the transitivity hypothesis. The equality statement under symmetry is related to the stronger uniqueness question in [Koolen, Laurent and Schrijver, Conjecture 7](https://ir.cwi.nl/pub/1171/1171D.pdf). For the unrestricted Kusner problem, see [the counterexamples reported by Chalmers and Ziegler](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kusner-l1/README.md). The written argument under the symmetry hypothesis received no independent review. That restricted theorem has since been [proved in Lean](FORMALIZATION.md).
