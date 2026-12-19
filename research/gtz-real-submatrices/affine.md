# A two-sided circuit inequality for real GTZ lifts

**Partial result on [#1555](https://github.com/1337isnot1337/solved-conjectures/issues/1555).** Consider a group of real columns that meet the rest of the list in one direction. The [gluing argument](line-sums.md) uses a selection theorem for the group augmented by that direction. Here we obtain the two necessary selections directly for a group of small positive mass, even when the augmented theorem in its rank is open. They give a **strict** bound. We make no claim for arbitrary masses.

## Setting and result

Let $`d,e\ge1`$, $`m=d+e+1`$. Take a real column $`a`$ of height $`m`$ and a real $`m\times d`$ matrix $`C`$. Set $`G=[a\ C]`$ and denote the transposes of its rows by $`g_i`$. Assume every $`d`$ rows of $`C`$ are independent and every $`d+1`$ rows of $`G`$ are independent. Equivalently any $`d+1`$ of the $`g_i`$ and the first coordinate vector $`b`$ are independent.

The two affine spaces below have dimensions $`d,e`$, respectively.

```math
W=a+\mathop{\mathrm{im}} C,\qquad
Z=\{z\in\mathbb R^m:C^Tz=0,\ a^Tz=1\}.
```

Every $`w\in W`$ and $`z\in Z`$ satisfy $`w^Tz=1`$. We call the points of $`W`$ with $`d`$ zero coordinates its vertices, in the sense of the coordinate hyperplane arrangement. For each set $`S`$ of $`d`$ indices there is exactly one such point $`w(S)`$ with zeros there, and no additional zeros. The vertices of $`Z`$ have $`e`$ zeros. Each is the unique $`z(T)`$ supported on a specified set $`T`$ of $`d+1`$ indices. Here $`T`$ denotes a support.

For strictly positive vectors $`p,q`$ define

```math
A(p)=\min_{|S|=d}\sum_i p_i(w_i(S))^2,\qquad
B(q)=\min_{|T|=d+1}\sum_i q_i(z_i(T))^2 .
```

**Theorem 1.** If $`\min(d,e)\le2`$, then

```math
A(p) B(q) \lt \sum_i p_i q_i .
```

Thus the result includes $`d=e=2`$, with five original vectors and a sixth distinguished vector in dimension three. It also includes arbitrarily large $`d`$ with $`e=2`$.

**Theorem 2.** Under the same hypotheses fix positive probabilities $`p_i`$ summing to one. Give the original columns $`g_i`$ weights $`\alpha p_i`$, and append $`\sqrt{s}\,b`$ of weight $`1-\alpha`$. For all sufficiently small $`\alpha\gt0`$ this list satisfies the weighted GTZ inequality strictly for **every** $`s\gt0`$. Moreover there is a fixed nontrivial interval of scales where both modes, including and excluding the appended column, succeed strictly. The smallness threshold depends on $`G,p`$.

## The planar argument

It suffices to prove Theorem 1 for $`d\le2`$. Indeed $`W`$ is precisely the set of linear functionals taking value one throughout $`Z`$, under the Euclidean identification. Every $`e`$ coordinate functions on $`Z`$ have independent linear parts by the uniqueness of the associated vertex, and no $`e+1`$ vanish together. Thus parametrizing $`Z`$ gives the interchanged hypotheses.

Fix $`q\gt0`$ componentwise. Minimize $`q^T u`$ over the polyhedron

```math
\mathcal P=\{u\ge0:\ \sum_i u_i(w_i(S))^2\ge1\text{ for every }S\}.
```

The minimum exists and its face is bounded since $`q`$ is strictly positive. Write the minimum as $`L`$. We show $`L\ge B(q)`$ and that equality cannot be attained by a strictly positive $`u`$. Taking $`u=p/A(p)`$ then proves the theorem.

### A positive optimal vertex is strict

First assume an optimal vertex $`u`$ of $`\mathcal P`$ has all entries positive. The active squared-coordinate vectors span $`\mathbb R^m`$ by extremality, so there are at least $`m`$ distinct active points in $`W`$. They lie on

```math
\sum_i u_i w_i^2=1.
```

In dimension one this equation has at most two solutions, impossible as $`m\ge3`$. In dimension two it is an ellipse, since it contains at least four points and the quadratic part is positive definite. Restrictions of affine quadratic polynomials to this ellipse span a space of dimension at most five. There are six coefficients and at least the relation supplied by the ellipse equation. In particular the matrix of evaluations of the $`m`$ coordinate squares at active points has rank at most five. Thus $`m\le5`$.

Each of the $`m`$ zero lines meets the ellipse at most twice, and each active point is on two such lines. Hence there are exactly $`m`$ active points and each line joins two of them. These chords cannot cross in the open ellipse, as their intersection would be a vertex of $`W`$ violating feasibility. The resulting simple graph is 2-regular. Since $`m\le5`$ it is a single cycle. A noncrossing cycle through points in strictly convex position follows their cyclic order. Indeed a diagonal edge would separate the remaining points into two nonempty arcs and the path joining its endpoints through those points would have to cross it.

Orient each coordinate function by a sign $`\epsilon_i`$ so $`\epsilon_i w_i`$ is nonnegative throughout the polygon. Some strictly positive combination of the oriented functions is identically one. To see this, weight each inward unit normal by its side length. The sum is zero by rotating the boundary edge vectors through a right angle. After adjusting the coefficients by the gradient lengths the resulting affine sum is constant, and positive at an interior point. Normalize it to one.

Consequently $`Z`$ contains a point with $`\epsilon_i z_i\gt0`$ for all $`i`$. The portion with weak signs is bounded by testing on an interior point of the polygon. Its dimension is $`e=m-3\ge1`$, so it has at least two distinct vertices. Each has at least $`e`$ zero coordinates, hence is a vertex $`z(T)`$ in our notation.

Linear programming duality gives nonnegative $`\lambda_S`$ on the active points with

```math
q_i=\sum_S \lambda_S(w_i(S))^2,\qquad \sum_S\lambda_S=L.
```

Indeed the objective is in the cone of active constraint normals because the positivity constraints are inactive. The second equation follows by pairing with $`u`$.

For every active point and either of the two sign-compatible vertices, $`w_i^S z_i^T\ge0`$ and the products sum to one. Hence

```math
\sum_i (w_i^S z_i^T)^2 \le 1.
```

Equality requires exactly one nonzero product, or $`S\subseteq T`$. The two distinct supports $`T`$ each have size three, so there is at most one pair $`S`$ giving equality for both. The positive $`\lambda_S`$ cannot be concentrated on one pair because $`q`$ has no zeros. For at least one of these two vertices, summation against $`\lambda_S`$ now gives $`B(q)\lt L`$.

### Boundary supports and strictness

Proceed by induction on $`m`$ for each fixed $`d\in\{1,2\}`$, starting at $`m=d+2`$. An optimal vertex with support $`J`$ has $`|J|\ge d+1`$, since otherwise some $`S`$ contains $`J`$. If $`d+2\le |J|\lt m`$, restrict the data to $`J`$. Every vertex of the resulting first space lifts to a vertex of $`W`$ by imposing its same $`d`$ zeros. Every vertex of its dual extends by zeros to a vertex of $`Z`$. The inductive strict inequality applied to $`u_J,q_J`$ gives $`L\gt B(q)`$, since the restricted first minimum is at least one.

It remains to consider support $`T`$ of size $`d+1`$. Write $`z=z(T)`$. For each $`i\in T`$, the constraint with $`S=T\setminus\{i\}`$ gives $`u_i\ge z_i^2`$ since $`w_i^S z_i=1`$. Thus $`L\ge B(q)`$. In case of equality, $`u_i=z_i^2`$ on $`T`$ and $`z`$ minimizes the dual energy defining $`B(q)`$.

We claim that in this case $`T`$ is uniquely determined by $`G,q`$. Use affine coordinates $`y_i=z_i w_i`$ for $`i\in T`$, with $`\sum_{i\in T}y_i=1`$. They identify $`W`$ with this whole hyperplane by independence of the chosen rows of $`G`$. For $`j\notin T`$ write

```math
w_j=\sum_{i\in T} c_i y_i.
```

All $`c_i`$ are nonzero by evaluation at the coordinate vertices. They are pairwise distinct by independence of any $`d`$ rows of $`C`$ applied to row $`j`$ and the $`d-1`$ rows of $`T`$ outside a given pair. The coefficients must all have the same sign. Otherwise $`w_j=0`$ would cut an open edge of the coordinate simplex, yielding a vertex with $`\sum_i u_i w_i^2=\sum_{i\in T} y_i^2\lt1`$.

Change the sign of row $`j`$ if necessary to have $`c_i\gt0`$. Put $`M=\max_{i\in T}c_i`$. There is another dual vertex with entries $`z_i(1-c_i/M)`$ on $`T`$ and $`1/M`$ on $`j`$, all others zero. Indeed the represented affine functional is still one and exactly one old coefficient vanishes. Minimality of the energy at $`z`$ gives

```math
q_j\ge\sum_{i\in T}q_i z_i^2(2M c_i-c_i^2)
\gt\sum_{i\in T} q_i z_i^2 c_i^2 .
```

The strict step uses the distinct positive coefficients and $`d\ge1`$. Thus in the basis of columns $`g_i/\sqrt{q_i}`$ for $`i\in T`$ the coordinate vector of every other $`g_j/\sqrt{q_j}`$ has Euclidean norm strictly less than one. Hadamard's determinant inequality makes $`T`$ the unique basis of largest absolute determinant in this scaled list.

In particular if $`L=B(q)`$ all optimal vertices must use the same $`T`$ and equal the same vector of squared coefficients. Their bounded optimal face is a singleton, with at least one zero coordinate. No strictly positive point attains equality. This completes the induction and proves Theorem 1. ∎

## From the two energies to a strict selection

Write $`H=\sum_i p_i g_i g_i^T`$. For a set $`J`$ of original columns put $`K_J=\sum_{i\in J}g_i g_i^T`$. Use the coordinate split $`(x,y)\in\mathbb R\oplus\mathbb R^d`$ and define

```math
f_J(\alpha)=\min_{y\in\mathbb R^d}
(1,y)^T(K_J-\alpha H)(1,y).
```

For $`|J|\in\{d,d+1\}`$ and small $`\alpha`$ the private block on $`x=0`$ is positive definite by the minor assumption. Thus the minimum exists and depends smoothly on $`\alpha`$ by solving a nonsingular linear system. Strict positivity of the whole form, with any multiple of $`bb^T`$ added, is equivalent to strict positivity of this minimum plus that multiple.

Choose $`S`$ attaining $`A(p)`$. At zero the minimizing vector has $`a+Cy=w(S)`$, so $`f_S(0)=0`$. Differentiating at the minimizing point, the derivative through $`y`$ vanishes by stationarity and $`f'_S(0)=-A(p)`$. Choose $`T`$ attaining $`B(\mathbf 1)`$. The restriction of $`W`$ to $`T`$ is exactly the affine hyperplane with dot product one against $`z(T)`$ on these coordinates. Its squared distance from zero gives $`f_T(0)=1/B(\mathbf 1)`$.

Theorem 1 now gives

```math
\lim_{\alpha\downarrow0}\frac{-f_S(\alpha)}{\alpha}
=A(p)\lt \frac{1}{B(\mathbf 1)}
=\lim_{\alpha\downarrow0}\frac{f_T(\alpha)}{1-\alpha}.
```

Take any closed interval of positive length strictly between the limits. For all sufficiently small positive $`\alpha`$ each scale $`s`$ in that interval satisfies

```math
K_S-\alpha H+\alpha s bb^T\succ0,\qquad
K_T-\alpha H-(1-\alpha)s bb^T\succ0 .
```

The first inequality persists at every larger scale, the second at every smaller one. These are exactly the two choices in Theorem 2. ∎

## Consequence for lifts of arbitrary size

Take a spanning list of nonzero real columns $`v_j`$ of rank $`r`$ having the [universal property](line-sums.md#statement-and-context). Give it positive weights $`\alpha_j`$ of sum one. At each column choose one of finitely many fixed templates $`(G,p)`$ satisfying Theorem 2. Replace that column by its group of columns and give the new group a private coordinate block of dimension $`d_j`$. In terms of linear forms the new columns act by

```math
a_i v_j^T x+(Cy_j)_i
\quad\text{with weight }\alpha_j p_i,
```

using the data of its template. If $`\max_j\alpha_j`$ is sufficiently small depending only on the finite template list, the new list has a **strict** weighted GTZ selection.

Indeed choose the two successful modes at a common scale $`s_j`$ for each group. Select a parent basis from the columns $`\sqrt{s_j}v_j`$ at weights $`\alpha_j`$. Use mode $`T`$ on chosen columns and mode $`S`$ on the rest. This uses $`r+\sum_j d_j`$ columns. Summing the strict local gaps at $`(v_j^T x,y_j)`$ and the nonnegative parent gap gives the desired global gap. At any nonzero argument some local pair is nonzero by spanning, so the result is strict.

For instance the parent may consist entirely of parallel unit columns with equal weights. With one five-row template in dimension three and uniform local probabilities, $`N`$ copies give $`5N`$ columns in dimension $`2N+1`$. After whitening, the transpose has a square row submatrix of least singular value strictly greater than $`1/\sqrt{5N}`$ for all sufficiently large $`N`$. The template may have any allowed coefficients. One cannot conclude from a threshold for each fixed template that there is a uniform threshold over degenerating templates.

There is also a reason to investigate the inequality in higher dimensions. If strict **reverse** inequality holds in Theorem 1 for any $`d,e`$ with the same independence assumptions, then a weighted real GTZ counterexample follows. Divide each row of $`G`$ by $`\sqrt{q_i}`$ and take probabilities $`p_i q_i/(p^Tq)`$. This replaces $`A(p)`$ by $`A(p)/(p^Tq)`$ and $`B(q)`$ by the minimum squared norm of the new dual vertices. Use $`N`$ equal groups with a common scalar and private coordinates as above. Every basis has $`d`$ selections in each group except for one group with $`d+1`$ selections, by projecting onto each private block. Set the common scalar to one. In each ordinary group cancel the selected linear forms using its vertex. In the exceptional group minimize the sum of the selected squares as in the proof of Theorem 2. The total selected sum is at most $`1/B(q)`$, while the weighted sum is at least

```math
\frac{N-1}{N}\frac{A(p)}{p^Tq}.
```

For large $`N`$ this contradicts selection under the reverse inequality hypothesis. The equivalence in the [weighted formulation](README.md#the-weighted-question) passes a failure to the original real question.

## Scope and sources

This is a partial attack on the real [Goreinov–Tyrtyshnikov–Zamarashkin question](https://doi.org/10.1016/S0024-3795(96)00301-1). It is motivated by [Holden's complex construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/238) and the distinction between real and complex systems in [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-18). The two-dimensional contact argument uses the real order of the polygon. The usual two-column result of [Sun](https://arxiv.org/abs/2611.34506) already covers the augmented problem when $`d=1`$. Duality covers $`e=1`$. The new application concerns $`\min(d,e)=2`$.

In addition to the [source screen on the issue](https://github.com/1337isnot1337/solved-conjectures/issues/1555), I checked the weighted GTZ project, circuit and cocircuit products in represented matroids, squared-cost blocking inequalities and affine coordinate-section formulations. I found no matching statement in the accessible results. This is a bounded search. The [exact examples](check_affine.py) test vertex and energy formulas and both selection modes. The proof is written, without independent review or Lean verification.
