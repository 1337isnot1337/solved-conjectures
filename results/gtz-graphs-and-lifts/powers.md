# A power inequality for blocking pairs and real GTZ lifts

**Partial result for [#1555](https://github.com/1337isnot1337/solved-conjectures/issues/1555).** The two-sided inequality in [the affine lift note](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/gtz-real-submatrices/affine.md) holds in all dimensions, strictly under that note's independence hypotheses. This proves the small-mass selection and its consequence for fixed lift templates without a dimension bound. It leaves the [general real GTZ question](README.md) open.

The main step applies to any finite blocking pair. We choose the costs in a linear program so that an optimal mixture has exactly the ratios of moments needed to control powers of its coordinates.

## Powers of a blocking pair

Let $U,V$ be finite nonempty sets of nonzero nonnegative vectors in $`\mathbb R^m`$. Suppose $`u^Tv\ge1`$ for all $`u\in U,v\in V`$ and that

```math
\{x\ge0:x^Tv\ge1\ \text{for all }v\in V\}
=\mathop{\mathrm{conv}}(U)+\mathbb R^m_{\ge0}.
```

For positive $q$ and real $`h\gt1`$ write $`B=\min_{v\in V}\sum_i q_i v_i^h`$.

**Theorem.** There is a probability distribution on $U$ such that $`B\,\mathbb E u_i^h\le q_i`$ for every $i$. In particular for every nonnegative $p$,

```math
\left(\min_{u\in U}\sum_i p_i u_i^h\right)
\left(\min_{v\in V}\sum_i q_i v_i^h\right)
\le p^Tq.
```

The exponent can even be chosen separately in each coordinate, using the same exponent on the two sides.

**Proof.** For a probability vector $`\lambda`$ on $U$ write $`s_i=\mathbb E_\lambda u_i`$ and $`f_i=\mathbb E_\lambda u_i^h`$. Choose a closed interval $`[a,b]\subset(0,\infty)`$ containing all the numbers $`u_i^{h-1}`$ for positive entries in $U$. We seek both a mixture and a vector $`r\in[a,b]^m`$.

Given $r$, put $`\ell_i=q_i/r_i`$ and $`c=\min_{v\in V}\ell^Tv\gt0`$. Let $`D(r)`$ consist of all probability vectors $`\lambda`$ satisfying $`c s_i\le\ell_i`$ for every $i$. This set is nonempty by applying the blocking identity to $`\ell/c`$. Given $`\lambda`$, let $`R(\lambda)`$ consist of all $`r\in[a,b]^m`$ satisfying $`r_i s_i=f_i`$ for every $i$. If $`s_i\gt0`$, the ratio $`f_i/s_i`$ is a weighted average of the positive-entry powers defining the interval. When $`s_i=0`$ the entire interval works.

On the product of the probability simplex and the box, the correspondence

```math
(\lambda,r)\longmapsto D(r)\times R(\lambda)
```

has nonempty compact convex values and closed graph, by the displayed constraints and continuity of the finite minimum. [Kakutani's fixed point theorem](https://www.math.ucdavis.edu/~deloera/TEACHING/READINGSEMINAR/PAPERS/kakutanioriginal.pdf) supplies a fixed point.

Choose any $v$ attaining $c$ there. Then $`1\le s^Tv\le\ell^Tv/c=1`$. Thus $`u^Tv=1`$ for every $u$ used with positive probability, and $`s_i=\ell_i/c\gt0`$ whenever $`v_i\gt0`$. On each such coordinate every used $u$ has $`u_i v_i\le1`$, so $`r_i v_i^{h-1}\le1`$. Consequently

```math
c=\sum_{i:v_i\gt0}q_i v_i/r_i
\ge\sum_i q_i v_i^h\ge B,\qquad
f_i=r_i s_i\le q_i/c\le q_i/B.
```

Taking a weighted sum proves the product inequality. ∎

## Application to complementary affine spaces

Let $`d,e\ge1`$ and $`m=d+e+1`$. For a real $`m\times d`$ matrix $C$ and a real column $a$, assume every $d$ rows of $C$ and every $`d+1`$ rows of $`G=[a\ C]`$ are independent. Set

```math
W=a+\mathop{\mathrm{im}} C,\qquad
Z=\{z:C^Tz=0,\ a^T z=1\}.
```

A vertex here means a point with $d$ zeros in $W$ or $e$ zeros in $Z$. These are the vertices of the arrangements cut out by the coordinate hyperplanes. Denote their sets by $`\mathcal W,\mathcal Z`$. We show for positive $p,q$ and $`h\gt1`$ that

```math
A B\lt p^T q,\qquad
A=\min_{w\in\mathcal W}\sum_i p_i |w_i|^h,\qquad
B=\min_{z\in\mathcal Z}\sum_i q_i |z_i|^h.
```

**Blocking identity.** Take $`U=\{|w|:w\in\mathcal W\}`$ and $`V=\{|z|:z\in\mathcal Z\}`$ with absolute values coordinatewise. We have $`w^Tz=1`$ on $`W\times Z`$. In each closed orthant the section of either affine space is a pointed polyhedron. At a vertex the active zero coordinates must fix the point, so these vertices are exactly the indicated arrangement vertices belonging to the orthant. Every point of the section is a convex combination of those vertices plus a recession vector in the same orthant.

Suppose $`x\ge0`$ satisfies $`x^Tv\ge1`$ for every $`v\in V`$. The orthant decomposition gives $`x^T|z|\ge1`$ throughout $Z$. Thus the box $`\{y:|y|\le x\}`$ meets $W$. Indeed strict separation otherwise gives a nonzero $z$ annihilating $`\mathop{\mathrm{im}} C`$ with $`a^Tz\gt x^T|z|`$, which contradicts the previous inequality upon normalization. Decompose a point of intersection in its orthant in $W$ to obtain a convex combination of $U$ below $x$. The reverse inclusion follows from $`w^Tz=1`$. This proves the hypothesis of the theorem.

## Why equality is impossible

Assume $`AB=p^Tq`$. Use the fixed point from the theorem and choose $`z\in\mathcal Z`$ with $`v=|z|`$ attaining $c$. Then $`B=c`$, $z$ minimizes the dual power cost, $`B f_i=q_i`$ for every $i$, and every used primal vertex has cost $A$. These follow from the chain of inequalities in the proof and positivity of $p,q$. Also $`r_i v_i^{h-1}=1`$ on $`T=\mathop{\mathrm{supp}} z`$. Equality of the weighted average defining $r_i$ with its upper bound forces $`u_i v_i\in\{0,1\}`$ on every used vertex. There is exactly one product equal to one.

Since $`|T|=d+1`$, the used primal vertices can only be the points $`w^{(i)}`$ vanishing on $`T\setminus\{i\}`$, one for each $`i\in T`$. At that point $`w_i^{(i)}=1/z_i`$. Each occurs with probability $`\lambda_i=q_i |z_i|^h/B\gt0`$ because $`B f_i=q_i`$.

Fix $`j\notin T`$ and put $`c_i=w_j^{(i)}`$ for $`i\in T`$. The $c_i$ are all nonzero, and are pairwise distinct. Indeed if two were equal, the difference of those two points of $W$ would vanish on $d$ coordinates, contrary to independence for $C$. The $c_i$ must have the same sign. Otherwise the open segment between two of the used vertices meets $`w_j=0`$ at a point having also the $`d-1`$ common zeros. This is a vertex of strictly smaller cost by strict convexity.

Reverse coordinate $j$ in both spaces if necessary so that all $`c_i\gt0`$. Put $`M=\max_{i\in T}c_i`$. Since $`G_T`$ is invertible, the coordinates $`y_i=z_i w_i`$ identify $W$ with $`\sum_{i\in T}y_i=1`$, and $`w_j=\sum_{i\in T}c_i y_i`$. It follows that the vector with entries

```math
z'_j=1/M,\qquad z'_i=z_i(1-c_i/M)\quad(i\in T)
```

and all other entries zero pairs to one with every $w$ in $W$. It is a vertex of $Z$ since exactly one old coefficient vanishes. Minimality at $z$ implies

```math
q_j\ge\sum_{i\in T} q_i |z_i|^h \big(M^h-(M-c_i)^h\big)
\gt\sum_{i\in T} q_i |z_i|^h c_i^h
=B f_j=q_j .
```

The strict step uses $`h\gt1`$ and at least one $`0\lt c_i\lt M`$. This contradiction proves strictness. ∎

## Scope for real GTZ

For $`h=2`$ this proves [Theorem 1 of the affine note](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/gtz-real-submatrices/affine.md#setting-and-result) with the restriction on $`\min(d,e)`$ removed. The subsequent Schur complement argument there uses only the strict product inequality and the independence assumptions. Thus for any fixed such $G$ and positive probabilities $p$, assigning masses $`\alpha p_i`$ to its rows and $`1-\alpha`$ to an appended $`\sqrt{s}\,e_1`$ gives strict weighted GTZ selection for all $`s\gt0`$ once $`\alpha\gt0`$ is sufficiently small. There is an interval where either choice about including the appended row works. The [fixed-template lifting consequence](application.md#consequence-for-lifts-of-arbitrary-size) also follows in all dimensions. No uniform threshold as the templates degenerate is asserted.

The real orthant decomposition is essential to this argument. In particular the proof does not transfer to the complex construction in [Holden's submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/238).

## Context and checks

This builds on the earlier repository [lift argument and source screen](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/gtz-real-submatrices/affine.md#scope-and-sources) for the [Goreinov–Tyrtyshnikov–Zamarashkin problem](https://doi.org/10.1016/S0024-3795(96)00301-1). The blocking-pair framework is classical, including [Fulkerson](https://doi.org/10.1007/BF01584085). [Chaiken](https://doi.org/10.1137/0608052) discusses quadratic minimization over the full blocking polyhedra. Here both minima use the finite generating sets, with the powers taken before mixing. A bounded search on width-length inequalities, powers of blocking pairs, circuit and cocircuit costs, and real GTZ lifts found no matching power theorem in the sources inspected. This is a written argument with author checks. No independent review or Lean verification was performed.
