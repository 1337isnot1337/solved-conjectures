# Arbitrary edge choices on two affine supports

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the [coordinate-dependent deletion bound](affine-coordinate-masks.md) also works with arbitrary dense sets of affine vertices and arbitrary choices of individual edges. In particular it allows split cross edges. The best leading coefficient for the support specified below is still the partial duplication coefficient $L=0.5180287852\ldots$.

## Support and statement

Use growing odd prime fields $\mathbb F_q$. Take disjoint subsets $X,B$ of $\mathbb F_q^\times\times\mathbb F_q$, with $|X|+|B|\ge\delta q^2$ for fixed $0<\delta<1$. Use two nonadjacent copies of each vertex of $X$ and one copy of each vertex of $B$. An edge between distinct original vertices $(x,y),(x',y')$ is allowed wherever $y+y'=xx'$. Inside $X$ also allow $y+y'=cxx'$ for one fixed $c$ different from $0$ and $1$, which may vary with $q$. Each allowed edge between individual copies may be chosen or omitted separately.

Assume the chosen graph satisfies the [paired-vertex condition](paired-vertices.md#all-remaining-quadrilaterals-have-one-matched-pair) with respect to the indicated copies. Then its edge count is at most $(L+O_\delta(q^{-1/4}))n^{3/2}$. Taking just the unit rule with partial duplication as in the [full-fiber construction](affine-bilinear-templates.md#attainment-and-remaining-gap) attains $L$ in the corresponding asymptotic model.

We may first delete $O(n)$ edges so that the edges between any two paired groups form a matching. A paired group has at most one common neighbor among the paired vertices, since any second common neighbor would give a quadrilateral with a paired vertex in its other opposite pair. Remove an edge to each such common neighbor, losing at most one edge per paired group. The deletion leaves the paired condition intact.

## An affine mixing estimate

Put $\mathcal A=(\mathbb F_q^\times)^2\times\mathbb F_q$. Given distinct nonzero $\alpha,\beta\in\mathbb F_q$, consider the directed transitions on $\mathcal A$

```math
 (x,z,y)\longmapsto
 \left(tx,\frac{t-\alpha}{t-\beta}z,\ y+xz(t-\alpha)\right)
 \qquad(t\notin\{0,\alpha,\beta\}).
```

Each transition is a permutation, since $t$ gives invertible first- and second-coordinate multipliers and the last coordinate changes by a translation once the other two are fixed. Their sum as an operator on functions has constant eigenvalue $q-3$ and norm $O(q^{3/4})$ on the orthogonal complement of the constants, uniformly in the parameters. Thus for nonnegative bounded weights $f,g$ on $\mathcal A$, the weighted transition count is

```math
 \frac{1}{q^2}\left(\sum f\right)\left(\sum g\right)+O(q^{15/4}).
```

The error follows by Cauchy–Schwarz since $|\mathcal A|=O(q^3)$ and $(q-3)/|\mathcal A|=q^{-2}+O(q^{-3})$. The constants in the error depend on the weight bounds.

To show the norm estimate, parametrize $(x,z,y)$ by $(x,m,y)$ with $m=xz$. Decompose in multiplicative characters $\chi$ of $x$ and additive frequencies $\eta$ of $y$. Write $e_q(v)=\exp(2\pi i v/q)$ and $P(t)=t(t-\alpha)/(t-\beta)$. The block on functions of $m$ is

```math
 A_{\chi,\eta}h(m)=
 \sum_t\chi(t)e_q(\eta m(t-\alpha))h(mP(t)),
```

where $t$ always ranges over the permissible values. For $\eta=0$, use multiplicative characters of $m$ as well. The nonconstant blocks have eigenvalues $O(\sqrt q)$ by the [multiplicative Weil estimate](affine-bilinear-templates.md#construction-and-cycle-test) at the three distinct coordinates $0,\alpha,\beta$.

For $\eta\ne0$, the $(m,m')$ entry of $`A_{\chi,\eta}A_{\chi,\eta}^*`$ is

```math
 \sum_{mP(t)=m'P(u)}
 \chi(t/u)e_q\big(\eta[m(t-\alpha)-m'(u-\alpha)]\big).
```

If $m'/m$ is $1$ or $-1$, bound the entry by $2q$, since each value of $P$ has at most two preimages. For the other ratios $\rho=m'/m$, the curve $P(t)=\rho P(u)$ is geometrically irreducible. Indeed, over the common value $P(t)$ this is the fiber product of the degree-two covers $P$ and $\rho P$. The two branch values of $P$ are

```math
 2\beta-\alpha\ \pm\ 2\sqrt{\beta(\beta-\alpha)},
```

as is seen by writing $P(t)=(t-\beta)+(2\beta-\alpha)+\beta(\beta-\alpha)/(t-\beta)$. They are distinct and nonzero, since their product is $\alpha^2$. Multiplication by $\rho$ can preserve the pair only if $\rho^2=1$. Hence the two quadratic function fields are distinct over the algebraic closure and their compositum has degree four. The curve after clearing denominators has degree at most three, so its smooth projective model has genus at most one.

The additive argument has a simple pole at the point above the common value infinity with $t=\infty$ and $u=\beta$. Both covers are unramified there, each with two simple poles, so the four choices of poles give four points on the smooth model. At the stated choice $t$ has a simple pole and $u$ is finite. The simple pole excludes an Artin–Schreier degeneracy, and the multiplicative factor is tame because its order divides $q-1$. The polar degrees of the additive argument and the number of zeros and poles of $t/u$ are bounded since the projections to $t,u$ have degree two. The mixed Weil bound on curves gives $O(\sqrt q)$ for this entry. The excluded parameters and the passage to the smooth model change at most a bounded number of terms. The same bound for the trivial $\chi$ uses just the additive character. [Perel'muter, Estimation of a sum along an algebraic curve](https://doi.org/10.1007/BF01388632) · [Castro and Moreno, Mixed exponential sums over finite fields](https://doi.org/10.1090/S0002-9939-00-05441-1)

Each row of the Hermitian matrix has at most two exceptional entries, so the sum of the entry magnitudes in a row is $O(q^{3/2})$. This bounds its norm and gives $O(q^{3/4})$ for $A_{\chi,\eta}$.

## Counting witnesses in the lifted graph

Let $a=|X|/q^2$, $b=|B|/q^2$, and put $E=e(G)/q^3$. Let $g$ be the number of additional physical edges using coefficient $c$, divided by $q^3$. Let $h$ and $j$ be the number of missing physical unit-rule edges within $B$ and between the paired and singleton parts, respectively, divided by $q^3$. A cross edge missing at just one copy counts once. We will use

```math
 b^2g\le 2a^2h+abj+O(q^{-1/4}).
```

For an oriented extra physical edge with quotient endpoints $(x,y_x),(z,y_z)$, a witness consists of singleton vertices $(k,y_k),(l,y_l)$ that would complete a quadrilateral with the three unit rules. Its equations are

```math
 l=z\frac{t-c}{t-1},\qquad k=tx,\qquad
 y_k=y_x+(t-c)xz,\qquad y_l=kl-y_k.
```

They follow from the [coordinate closure](affine-coordinate-masks.md#model-and-witness-for-deletions) and $y_z=cxz-y_x$. We require all four first coordinates distinct. The discarded edges with $x=z$ number $O(q^2)$, because each $x,y_x$ gives at most one $y_z$. For each remaining extra edge there are $O(1)$ bad parameters $t$. The equalities $k=x$ and $l=z$ are excluded or impossible, $k=z$ fixes $t$, $l=x$ gives at most one $t$, and $k=l$ gives a quadratic. Removing these cases costs $O(q^3)$ witnesses. Each remaining witness has distinct physical vertices with no complete matched pair, so at least one of the three unit edges must be absent.

The potential unit-rule edges have uniform leading counts on arbitrary affine subsets. To see this for any nonzero coefficient $d$, include loops temporarily and use the adjacency matrix $M_d$ of $y+y'=dxx'$ on all of $\mathbb F_q^2$. Its row sum is $q$. Two distinct vertices with different first coordinate have exactly one common neighbor, whereas two with equal first coordinate have none. Consequently $M_d^2=qI+J-J_0$, with $J_0$ the block matrix that is one exactly for equal first coordinates. On the orthogonal complement of the constants, $J_0$ is positive semidefinite and $J$ vanishes. Thus the norm of $M_d$ on this complement is at most $\sqrt q$. For subsets $S,T$ of affine vertices the oriented potential edge count is $|S||T|/q+O(q^{5/2})$, uniformly in the subsets, also after excluding equal first coordinates at cost $O(q^2)$.

Apply the affine mixing estimate with $(\alpha,\beta)=(c,1)$ between triples $(x,z,y_x)$ for extra physical edges and triples $(k,l,y_k)$ for ordered potential edges inside $B$. The weight of a left triple is the number of extra physical edges on that oriented projected edge, at most two. The sum of these weights is $2gq^3+O(q^2)$. The right weight is an indicator with sum $b^2q^3+O(q^{5/2})$. The count gives $2gb^2q^4+O(q^{15/4})$ witnesses.

To bound the witnesses missing the $(k,l)$ edge, use the same transition with the right set of ordered missing singleton edges and all admissible left triples for $c$ within $X$, now with weight two. The right sum is $2hq^3$ and the left sum is $2a^2q^3+O(q^{5/2})$. This covers at most $4a^2hq^4+O(q^{15/4})$ witnesses.

For a missing cross edge on $(x,l)$, use the transition from $(x,l,y_x)$ to $(k,z,y_k)$. Its second multiplier is $(t-1)/(t-c)$ and its last coordinate is $y_x+xl(t-1)$, so this is the affine mixing estimate with $(\alpha,\beta)=(1,c)$. The left weight counts missing physical edges, with sum $jq^3$. The right set is the potential unit edges from $B$ to $X$, with sum $abq^3+O(q^{5/2})$. For each missing edge at a specific copy of $(x,y_x)$ and each transition, there is at most one participating extra edge, since the extra edges in the paired block form a matching. This covers at most $abjq^4+O(q^{15/4})$ witnesses. Reverse the cyclic order for the same bound on witnesses missing $(z,k)$. Dividing the sum of the three bounds by $2q^4$ proves the claimed inequality.

## Using the same density optimization

The mixing estimate for $M_d$ also gives the edge-count bounds

```math
 E\le a^2+2ab+b^2/2+g-h-j+O(q^{-1/2}),\qquad
 g\le a^2+O(q^{-1/2}).
```

Indeed each projected internal paired edge accounts for at most two physical edges, including on the unit support. The cleanup at the start contributes only $O(q^2)$. Now $n=(2a+b)q^2$, $a+b\ge\delta$ and $a+b\le1$.

For $b\ge\sqrt2 a$, the deletion inequality gives $g\le h+j+O_\delta(q^{-1/4})$, so the upper coefficient is $L+O_\delta(q^{-1/4})$. For $11/9\le w=b/a\le\sqrt2$, it gives $w^2g\le2(h+j)+O_\delta(q^{-1/4})$. Hence $E\le2a^2+2ab+O_\delta(q^{-1/4})$, the same bound as in the [coordinate optimization](affine-coordinate-masks.md#optimizing-with-the-deletion-bound). Below $w=11/9$ the paired moment argument and its Bernstein calculation in that optimization apply without change. This proves the stated bound. The theorem requires a positive density of selected affine vertices and the common unit-rule support on all singleton edges. The optimal construction over unrestricted paired graphs remains open.
