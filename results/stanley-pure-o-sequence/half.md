# A half-weight criterion for Stanley’s conjecture

[Problem and sources](cogirth-sources.md) · [ProofAtlas 486](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences) · [Checks](check_half.py)

**Theorem.** Let $M$ be a finite coloopless matroid of rank $`r\ge 2`$ with loops removed. Suppose there are nonnegative element weights $p_i$ of sum one such that

```math
 p_i\lt \tfrac12\quad\text{for every }i,\qquad
 p(Z)=\sum_{i\in Z}p_i\lt\tfrac12
     \quad\text{for every proper cyclic flat }Z.
```

A cyclic flat is a flat whose restriction has no coloops. Then the first differences of the independence $h$-vector through degree $r$ form an O-sequence. In particular $M$ satisfies [Stanley’s conjecture](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9), by [adjoining one variable](cogirth.md). This is a partial result.

**Consequences.** If any nonempty set $S$ meets every hyperplane in strictly fewer than half its members, use uniform weight on $S$. Every proper flat is contained in a hyperplane, and every singleton is in a hyperplane. These hypotheses also rule out a coloop, since its complementary hyperplane would contain all but at most one member of $S$. In particular either of the following spanning restrictions suffices, with arbitrary additional elements of the same rank.

* A uniform restriction with more than $`2(r-1)`$ elements.
* A projective geometry $`\mathrm{PG}(r-1,q)`$ over any finite field. The proportion in any hyperplane is at most $`(q^{r-1}-1)/(q^r-1)\lt 1/2`$, even for $`q=2`$. Here we use that the intersection is a proper flat of the restriction. The ambient matroid need not be representable.

A coloopless matroid with no proper cyclic flat of size at least half its ground set also qualifies. This can apply even when every choice of weights gives some hyperplane mass at least half. For example, in rank four on six elements with simplification $`U_{4,5}`$ and one parallel pair the largest proper cyclic flat has size two, but the three heaviest elements lie in a hyperplane.

## The estimate by closure

We use the [squarefree reduction and differential](cogirth.md#squarefree-reduction) in degree $s$ and its version for [a fixed number of forms](hyperplane.md#a-fixed-exponent). Let $`d=l+1-s`$ for a quotient by $l$ evaluation forms. Use distinct complex numbers $t_i$ and nonzero multipliers $w_i$. Choose an orthonormal basis $`u_0,\ldots,u_{d-1}`$ of the span of the rows $`(w_i t_i^j)_i`$ with $`0\le j\lt d`$. Write

```math
 \lambda_i=\sum_{j=0}^{d-1}|u_j(i)|^2,\qquad
 \lambda(T)=\sum_{i\in T}\lambda_i .
```

The evaluation forms have rows $`(w_i t_i^j)_i`$ through $`j=l-1`$. Changing the basis of the first $d$ rows preserves the wedge image in the squarefree reduction. The Vandermonde argument still applies since the extra factor $w_i$ occurs both in the exterior rows and in every evaluation form.

At polynomial degree $`a\ge1`$ the exterior degree is $`m=s-a`$. Let $`D_0`$ denote the full differential and $`D`$ its projection to independent coordinates. Split a vector $X$ supported on independent coordinates into orthogonal pieces $X_H$, grouping its exterior monomials by their closure $H$, a rank-$`m`$ flat. Write $Z_H$ for the union of the circuits in $H$. This is $H$ with the coloops of its restriction removed. It is a cyclic flat because its closure lies in $H$ and cannot contain any of these coloops.

Every basis of $H$ contains all the removed elements. Wedging by one of them gives zero. Wedging by an element outside $H$ keeps independence, and wedging by any element inside $H$ gives zero or a discarded coordinate. Thus the discarded vector from $X_H$ is exactly

```math
 Y_H=\sum_{j=0}^{d-1}
      ((u_j|_{Z_H})\wedge -)\,\partial_j X_H,
```

where restriction means zeroing all other coordinates. **Different flats give orthogonal discarded vectors.** Every discarded support contributing to $Y_H$ contains a basis of $H$ and lies in $H$, so its closure recovers $H$.

Wedging by $u$ has norm at most $`\|u\|`$, by making $u$ the first coordinate direction. The triangle and Cauchy–Schwarz inequalities and the factorial monomial norm therefore give

```math
 \|Y_H\|^2\le
 \left(\sum_j\|u_j|_{Z_H}\|^2\right)
 \left(\sum_j\|\partial_j X_H\|^2\right)
 =a\lambda(Z_H)\|X_H\|^2 .
```

Since $`D^*X=D_0^*X`$, subtraction from [the full Laplacian estimate (4)](cogirth.md#exactness-by-a-norm-estimate) gives

```math
 \|DX\|^2+\|D^*X\|^2
 \ \ge\ a\sum_H (1-\lambda(Z_H))\|X_H\|^2 .
```

It follows that the exterior complex is exact in all positive positions if $`\lambda(Z_H)\lt1`$ for all flats of rank less than $s$. In this estimate loops, if retained, are included in $Z_H$.

## Choosing the evaluation rows

For any $`k\lt n`$ and any desired diagonal $`0\lt z_i\lt1`$ with $`\sum_i z_i=k`$, we can arrange that the orthogonal projection onto the first $k$ weighted Vandermonde rows has diagonal $z$. Here $n$ is the number of columns. We give the argument to specify precisely the scaling needed.

Let $V$ be the first $k$ unweighted rows, with columns $v_i$. On the real subspace $`\sum_i x_i=0`$ minimize

```math
 \log\det(V\,\mathrm{diag}(e^{x_i})V^*)-\sum_i z_i x_i .
```

By Cauchy–Binet the determinant is a sum of $`|\det V_I|^2\exp(\sum_{i\in I}x_i)`$ over all $k$-sets $I$, with strictly positive coefficients. For a nonconstant $x$, the sum of its largest $k$ entries strictly exceeds $`\sum_i z_i x_i`$. Indeed one can move some weight from a smaller entry to a larger entry, and the maximum under the box and sum constraints is attained by the largest $k$ entries. On the unit sphere in the subspace the gap has a positive minimum. The objective thus tends to infinity with the norm and attains its minimum.

At a minimum all components of the gradient agree. Their sum is zero by invariance under constant shifts. Differentiating with $`G=V\,\mathrm{diag}(e^{x_i})V^*`$ yields

```math
 e^{x_i}v_i^* G^{-1} v_i=z_i .
```

The left side is the projection diagonal for $`w_i=e^{x_i/2}`$. For any shorter prefix the diagonal is bounded above by this one by subspace inclusion.

In the theorem perturb $p$ slightly towards uniform weights if necessary to make it positive. All inequalities are strict and finite in number. Set $`k=d=2`$, $`z_i=2p_i`$, $`l=r+1`$ and $`s=r`$. The projected complex is exact by the preceding estimate. By [equations (1), (3) and (5)](cogirth.md#the-local-algebraic-estimate), the degree-$`r`$ quotient dimension is precisely $`h_r-h_{r-1}`$. Multiplication by the last form after quotienting by the first $r$ is injective in degree $`r-1`$. As the matroid is coloopless, the [level socle argument](cogirth.md#exactness-by-a-norm-estimate) propagates injectivity to every earlier degree. This proves the theorem.

## Smaller bounds across a flat

In the [laminar contraction theorem](laminar.md) keep $`b=r-1`$, $`P=M|F`$ and the other structural assumptions. **Either** of the following weaker hypotheses on $P$ suffices.

1. A probability distribution $p$ on $F$ satisfies $`p(H)\lt 1/(b+1)`$ for every hyperplane of $P$.
2. The cogirth of $P$ is at least $`4b^4 T_b`$, where $`T_b=\max_{2\le u\le b}(b+2-u)^u`$.

The second bound also works for the whole matroid using $`b=r`$ in the [large-cogirth theorem](cogirth.md). In particular the flat theorem now applies to a uniform restriction of rank $`r-2\ge2`$ on more than $`r(r-3)`$ elements, since its closure has a rank-two contraction.

Only the [fixed-exponent lemma](hyperplane.md#a-fixed-exponent) needs updating. Use $b$ as its common upper bound, and take an instance $N$ of rank $q$ with actual exponent $`B+1`$, where $`1\le q\le B\le b`$. Rank zero needs no argument. As in the [flat proof](flat.md#1-splitting-the-independence-polynomial), the hypotheses pass to every required contraction since each of its proper flats on $F$ is contained in a hyperplane of $P$. Retain contracted elements of $F$ as loops in the weighted case.

In case 1 every individual weight is below $`1/(b+1)`$ since $P$ has rank at least two. After an arbitrarily small perturbation as above use $`k=b+1`$ and $`z_i=(b+1)p_i`$. For all $`q\lt l\le B+1`$ and $`1\le s\le q`$ the needed prefix length $`d=l+1-s`$ is at most $k$. Thus the sum of the projection diagonal over each proper flat of $N$ is less than one. All the complexes are exact for the same weighted evaluations. The induction on $l$ in the fixed-exponent lemma gives the required quotient dimensions and order ideal.

In case 2 delete loops and let $n$ count the remaining elements. Use the Fourier rows on these $n$ columns, so $`\lambda_i=d/n`$. For each $`s\le q`$ the estimate suffices for all relevant $l$ if every flat of rank below $s$ has size strictly below $`n/(b+2-s)`$. This holds for $`s=1`$. Up to the first failure the fixed-exponent proof gives the compressed layers, finishing if there is no failure. Let the first failure be $`s=u`$ and take a witnessing flat of rank at most $`u-1`$. For **each** remaining transition $`j\to j+1`$ with $`u\le j+1\le q`$, the first $u$ of $`j+1`$ independent uniform draws with replacement all land in this flat with probability at least

```math
 (b+2-u)^{-u}\ge 1/T_b .
```

That event already precludes matroid independence. Hence $`p_{j+1}\le 1-1/T_b`$ in the notation of [the compression argument](cogirth.md#large-flats-and-compression). Equation (7) there gives the saving $`\kappa=1/(b^2 T_b)`$, while (6) with the actual exponent has error at most $`\eta=b^2/c\le\kappa/4`$, with $c$ the cogirth of $N$. Equation (8) then gives the same colex inclusion at each transition. Thus the lemma holds in both cases. All subsequent nesting and purity arguments use only its conclusions.

## Scope and checks

The strict half cannot be replaced by a weak inequality for the **first-difference** conclusion. The direct sum of two parallel pairs has two maximal proper cyclic flats of mass one half for uniform weights. Its $h$-vector is $`(1,2,1)`$. The negative last difference does not obstruct purity of the original vector.

Run `python3 -B check_half.py` in this directory. The [finite checks](check_half.py) passed for the Fano plane, the parallel pair example, an eight-point rank-three matroid with a four-point line and nonuniform weights, two four-form tests including one with a loop, and the two-pair boundary case. They compute the quotient dimensions modulo 2521 and ranks of the projected exterior differentials in the degrees used by the argument. These examples test the formulas. The complex norm and scaling arguments are proved above and do not rely on any inference from modular equality.

See the [source audit](flat-audit.md) for the bounded search. An additional search for cyclic flats, hyperplane weights, Lefschetz elements and spanning projective geometries found no earlier resolution of this scope. The [dense projective geometry work](cogirth-sources.md#inputs-and-relation-to-earlier-results) concerns restrictions of geometries. Our spanning example allows arbitrary rank-preserving extensions. The closure estimate and scaling argument above are self-contained additions to the existing exterior method. See the [internal review](laminar-audit.md#publication-review-15-december-2026-utc). No formalization or external refereeing.
