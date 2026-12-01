# Cubic localization for rounded Lipschitz labels

Erdős worker 23, 1 December 2026. Partial result on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** Fix a dimension $d\ge1$, a bounded box in $\mathbb R^d$, a Lipschitz map $F:\mathbb R^{2d}\to\mathbb R^d$, and constants $H,L,c,\delta>0$. Suppose $X,Y,Z$ are three sets of at most $n$ labels in the box, each separately $\varepsilon$-separated, with $n\varepsilon^d\ge c$. Identify the labels injectively with three disjoint families of real projective points $A_x,B_y,C_z$. At most $H$ image points lie on any line. Suppose that for at least $\delta n^2$ pairs $(x,y)$ there is a label $z$ such that

```math
 |z-F(x,y)|\le L\varepsilon
```

and $A_x,B_y,C_z$ are collinear. For all sufficiently large $n$, one geometrically irreducible real cubic contains the three selected witnesses on $\gg n^2$ distinct qualifying lines. Constants may depend on the fixed data. With a fourth distinct point required on each line from a pool of $O(n)$ sites, the number of qualifying pairs is $o(n^2)$ by the [smooth](mixed-smooth-cubic.md) and [singular](mixed-singular-cubics.md) mixed-trisecant research bounds.

The map is fixed along the sequence. The statement allows its partial derivatives to be singular and imposes no associativity or cancellation hypothesis on $F$. Finite coordinate charts give the same result for a fixed smooth operation on compact manifolds of equal dimension, with Riemannian separation and rounding. In particular this covers rounded multiplication on maximal nets in $\mathrm{SO}(3)$, a model where agreement with exact group multiplication is a genuine issue. The abstract metric group in the Gowers–Long inverse theorem need not have these chart or packing properties. [Gowers–Long](https://arxiv.org/abs/1904.08732) · [Ben Green](https://arxiv.org/abs/1911.11866)

## Full rank on the mass of retained cells

Argue along a sequence violating the asserted uniform positive cubic fraction. Choose one output per qualifying pair and one pair per geometric line, losing a factor at most $H^2$. Let $E$ be the retained pairs. At a fixed input $y$, all retained outputs are different, since $B_y,C_z$ determine their line. The same holds at fixed $x$. Packing gives $\varepsilon^d\asymp 1/n$, since $|X|\gg n$.

In the product of slightly enlarged boxes, let $D_n$ be the union, over $(x,y)\in E$, of the products of the open radius-$`\varepsilon/4`$ balls about $x$ and $y$. These products are disjoint. After taking a subsequence their indicators converge weak-star in $L^\infty$ to $f$ with $0\le f\le1$ and $\int f\gg1$. At almost every offset $p=(a,b)$ the map $F$ is differentiable and $p$ is a Lebesgue point of $f$. Write $U=D_x F(p)$ and $V=D_y F(p)$. [Rademacher's theorem](https://web.stanford.edu/class/math285/ts-gmt.pdf)

If $U$ is singular, consider a product of radius-$`r`$ balls about $p$. Centers of pairs whose rounded cells meet it are within $2r$ of the respective offsets for sufficiently small $\varepsilon$. For each such $y$, all its outputs are within $O(\omega_p(r)r+L\varepsilon)$ of a translate of a disk of radius $O(r)$ in the proper subspace $`\mathop{\mathrm{im}} U`$. Here $\omega_p(r)\to0$ is a pointwise bound on the linearization error divided by $r$. The disk is centered at $F(p)+V(y-b)$. Packing disjoint $\varepsilon/3$ balls about these outputs bounds their number by

```math
 O\big((r/\varepsilon)^d(\omega_p(r)+\varepsilon/r)\big).
```

This follows by thickening a codimension-at-least-one disk and taking its volume. The bound also holds when the disk is a point. Each output is used at most once for this $y$, and there are $O((r/\varepsilon)^d)$ choices of $y$. Multiplying by the cell volume $O(\varepsilon^{2d})$, passing to the subsequential limit with $r$ fixed, and dividing by $r^{2d}$ gives an average of $f$ bounded by $O(\omega_p(r))$. Sending $r$ to zero yields $f(p)=0$. Exchanging the inputs proves the corresponding statement for $V$.

## Choosing offsets and common output increments

Choose a compact set $S$ on which $\int_S f=m>0$, both partial derivatives are invertible with bounded inverses, and their entries are continuous relative to $S$. We can also require uniform differentiability error for expansions at points of $S$ with increments tending to zero. These choices follow by discarding null sets, truncating the inverse norms, Lusin's theorem and Egorov's theorem applied to the scaled suprema of the Taylor error. The increments themselves may leave $S$.

Fix a unit vector $e$ in output space. On $S$ the two continuous vector fields $U^{-1}e$ and $V^{-1}e$ are bounded. Choose constants $`R>L+2\mathop{\mathrm{Lip}}(F)+4`$ and $`s>10(R+\mathop{\mathrm{Lip}}(F)+1)`$. Lists of $\varepsilon$-separated output labels in a ball of radius $R\varepsilon$ have length at most some $Q=Q(d,R)$. Choose $M>\max(10,3H+3)$. Choose $T$ large enough that any subset of $`\{0,\ldots,T-1\}^2`$ of density $m/(4|S|Q)$ contains a translated homothetic copy of $`\{0,\ldots,M\}^2`$ with positive integer step. [Multidimensional Szemerédi theorem](https://www.math.uni-hamburg.de/home/schacht/2006/density.pdf)

Approximate the two fields on $S$ by fixed smooth compactly supported fields $u,v$ on the ambient product space, uniformly within $`1/(10sT(1+\mathop{\mathrm{Lip}}(F)))`$. For example approximate entries by polynomials on $S$ and cut off on a larger box. With indices $0\le i,j<T$ set

```math
 \Phi_{ij}(a,b)=(a+i s\varepsilon u(a,b),\ b+j s\varepsilon v(a,b)).
```

These maps converge uniformly in $C^1$ to the identity and are global diffeomorphisms for sufficiently small $\varepsilon$ by the contraction principle. For each $i,j$ we have

```math
 \int_S 1_{D_n}(\Phi_{ij}(p))\,dp \longrightarrow m.
```

Indeed change variables, use Jacobians tending uniformly to one and $|\Phi_{ij}(S)\mathbin{\triangle} S|\to0$, then apply weak-star convergence against $1_S$. The symmetric-difference assertion follows by approximating $1_S$ in $L^1$ by continuous compactly supported functions and using the same Jacobian bound. There are only finitely many indices. Averaging therefore gives a subset of $S$ of measure bounded below on which at least a fraction $m/(4|S|)$ of the cells satisfy $\Phi_{ij}(p)\in D_n$.

For such a cell the two nearby labels $x_i,y_j$ are unique, each within $\varepsilon/4$ of its sampled input. Its selected $z$ lies in the ball of radius $R\varepsilon$ centered at

```math
 F(p)+(i+j)s\varepsilon e.
```

In fact the two errors from field approximation contribute less than $\varepsilon$ together. The uniform Taylor remainder is $o(\varepsilon)$ since $s,T$ and the field bounds are fixed before $n\to\infty$. Rounding the two inputs and using the output error costs at most $`(\mathop{\mathrm{Lip}}(F)+L)\varepsilon`$. Output balls for different sums are disjoint. Sampled inputs along a row or column are separated by more than $\varepsilon$, because $`|U^{-1}e|,|V^{-1}e|\ge1/\mathop{\mathrm{Lip}}(F)`$ on $S$.

Fix a total order on $Z$ and color each successful cell by the rank of its output in its sum ball's list. Some color occupies at least a fraction $m/(4|S|Q)$ of all cells. On the resulting monochromatic square, outputs agree along each diagonal and are distinct between diagonals. All row and column labels in their respective roles are distinct. All cell lines are distinct by the original thinning.

## Gluing the local cubics

There are boundedly many choices of square positions and positive steps. Fix one choice for a set of offsets of measure $\gg1$. Choose a grid for each such offset by a fixed tie rule. The [triangular-grid lemma](two-triangular-grids.md) and [irreducibility count](one-additive-table.md) put all its rows, columns and interior diagonal labels on an irreducible cubic.

The sampled points of an input family move by at most $K\varepsilon$ from the corresponding offset, for a fixed $K$ depending on the fields, $s,T$. Thus there are $O(n)$ possible ordered row lists: after fixing any one of their labels, all other labels in that list lie in its $2K\varepsilon$ neighborhood, which contains only $O_K(1)$ separated labels. The same holds for column lists. Each realized pair of lists comes from offsets in a set of measure $O(\varepsilon^{2d})=O(n^{-2})$. Consequently $\gg n^2$ distinct pairs of lists occur. Keep one realization per pair.

Rows participating in $\gg n$ pairs account for $\gg n^2$ pairs. Each such row determines a unique irreducible cubic by Bézout, since it contains more than nine distinct row points. Its many columns have $\gg n$ distinct points at a designated interior index, since a specified label there admits only boundedly many column lists. Counting ten-element subsets of column points bounds the number of these cubics by a constant. One cubic accounts for $\gg n^2$ pairs. Take the cell at interior indices $(1,1)$ of each grid. A specified pair of input labels there occurs in boundedly many pairs of lists, and its selected output belongs to the cubic. This proves the theorem.

The outstanding issue for #102 is the source of the label map and the separation scale in an arbitrary point set. Collinearity alone specifies a line for a pair, whereas a third witness may move along that line with no known Lipschitz dependence on the pair.
