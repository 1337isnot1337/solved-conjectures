# Five sets on the three-sphere

**Theorem.** In every cover of the unit sphere in $`\mathbb R^4`$ by five arbitrary sets, some set has Euclidean diameter at least $`\sqrt{10/3}`$. This is sharp, both on the sphere and on the unit ball.

The regular simplex gives the upper bound by [the cell calculation](proof.md). This proves the four-dimensional case of the conjecture in [Kalai, Section 4.4](https://arxiv.org/pdf/1505.04952#page=9). Together with Hadwiger's two- and three-dimensional results and the [strict improvement in higher dimensions](proof.md), this decides in which dimensions the simplex is optimal. A [further argument](stability.md) shows that the ten critical points of the simplex persist in every optimal cover, with a linear stability estimate.

## Outline

Suppose a strictly better cover exists. The [path and matrix lemmas](selection.md) give ten paths indexed by the pairs of five indices and an obstruction to choosing one point on each path with certain positive linear dependences. We study the dependences after applying a linear map and adding a variable multiple of the regular configuration. For a small multiple the matrix obstruction still works. For a large multiple we can use topological degree. The main question is whether the coefficients of the dependences can reach zero in between. Sections 5–8 rule this out, including two cases where the signs alone would allow the vectors to lose rank.

## 1. Controlling the ends of the paths

Use the open cover $`E_i`$, index set $`I=\{1,\ldots,5\}`$, intersections $`X_A=\bigcap_{k\notin A}E_k`$ and $`Y_i=X_{\{i\}}`$ of the [path lemma](selection.md). For each pair $`A=ij`$ there is a path in $`X_A`$ from $`Y_i`$ to $`Y_j`$. For disjoint labels of sizes one or two, points of the corresponding intersections have inner product in $`(-2/3,-1/9)`$. This holds even for their convex hulls in $`\mathbb R^4`$ by bilinearity.

We need the following additional bound for two points in the **same** $`Y_i`$.

```math
 x,y\in Y_i\quad\Longrightarrow\quad x\cdot y>1/2. \tag{1}
```

Choose one unit vector from each of the four other $`Y_j`$. They are a basis by the negative inner product argument in [Section 2 of the path lemma](selection.md). Write $`G`$ for their Gram matrix. Let $`p,r`$ be the vectors of negative inner products of $`x,y`$, respectively, with this basis. All entries belong to $`(1/9,2/3)`$. Write

```math
 z=(p+r)/2,\qquad d=(p-r)/2,\qquad a=G^{-1}d,\qquad
 D=d^\top a=\|x-y\|^2/4.
```

Then $`z^\top a=0`$ and $`z^\top G^{-1}z=1-D`$ since both points have norm one. Let $`s_+,s_-`$ be the sums of the positive and negative parts of $`a`$, both taken nonnegative, and $`s=s_++s_-`$. Since $`|d_j|\le5/18`$ and $`z_j\ge1/9+|d_j|`$,

```math
 s\ge18D/5,\qquad z^\top |a|\ge D+s/9\ge7D/5.
```

Also $`D\le(2/3)s_+-(1/9)s_-`$. Indeed use $`d_j\le2/3-z_j`$ where $`a_j>0`$ and $`-d_j\le z_j-1/9`$ where $`a_j<0`$, then use $`z^\top a=0`$. Interchanging the points gives the reversed roles. Consequently $`s_\pm\ge(9D+s)/7\ge9D/5`$. Cauchy–Schwarz and the off-diagonal bound on $`G`$ give

```math
 (7D/5)^2\le (1-D)|a|^\top G|a|
 \le(1-D)(D-4s_+s_-/9)
 \le(1-D)(D-36D^2/25).
```

For $`D\ge1/4`$ this is impossible. After division by $`D`$ the left side is at least $`49/100`$ and the right side at most $`12/25`$. This proves (1).

## 2. A continuous family of configurations

For each $`i`$, average the four chosen path ends in $`Y_i`$ to obtain $`m_i`$. Choose one of these ends $`b_i`$. For $`0\le t\le\infty`$ let $`y_i=y_i(t)`$ be $`m_i`$ up to $`t_0=12/25`$, interpolate linearly from $`m_i`$ to $`b_i`$ on $`[t_0,1/2]`$, and use $`b_i`$ thereafter. Extend each original path by two straight segments so that it now runs from $`y_i`$ to $`y_j`$, with $`i\lt j`$. Use one third of the parameter interval for each of the three pieces including constant pieces. Denote its value by $`x_A=x_A(t,s_A)`$, $`0\le s_A\le1`$.

By (1), any convex combination of the four ends at $`i`$ has squared norm at least $`5/8`$, since the sum of the squared coefficients is at least $`1/4`$. Also $`m_i`$ has inner product at least $`5/8`$ with each such combination. In particular all $`y_i`$ are nonzero. The $`y_i`$ have pairwise inner products in $`(-2/3,-1/9)`$, and so do $`x_A,y_k`$ for $`k\notin A`$.

By the same negative inner product argument there are unique continuous positive coefficients $`c_i=c_i(t)`$ with $`\sum_i c_i y_i=0`$ and $`\sum_i c_i=5`$. Since $`c_i\ge c_i\|y_i\|^2>(5-c_i)/9`$, each $`c_i`$ belongs to $`(1/2,3)`$. Define

```math
 H=\mathbf1^\perp\subset\mathbb R^5,\qquad
 L:\mathbb R^4\to H,\quad (Lx)_i=c_i y_i\cdot x,\qquad
 v_A=\mathbf1_A-\tfrac25\mathbf1 .
```

The matrix $`LL^\top`$ is a Laplacian with edge weights greater than $`c_i c_j/9`$. For $`h\in H`$ and $`\bar h=\sum_i c_i h_i/5`$,

```math
 h^\top LL^\top h
 \ge \frac19\sum_{i\lt j}c_i c_j(h_i-h_j)^2
 =\frac59\sum_i c_i(h_i-\bar h)^2
 \ge \frac5{18}\|h\|^2. \tag{2}
```

In particular $`L^\top L\ge(5/18)I_4`$.

Put $`Z_A=Lx_A+t v_A`$ for finite $`t`$. For $`k\notin A`$ we have

```math
 l_k<-Z_A(k)\lt U_k,\qquad
 l_k=p+c_k/9,\qquad U_k=p+2c_k/3,\qquad p=2t/5. \tag{3}
```

In equations homogeneous in all ten vectors use $`Z_A/(1+t)`$, which extends to $`v_A`$ at infinity. The outside entries after this normalization stay uniformly strictly negative.

## 3. Dependences and the small parameter obstruction

Use the Petersen graph $`A\sim B`$ for disjoint pairs. We seek

```math
 Z_A+\sum_{B\sim A}q_{AB}Z_B=0\qquad\text{for every }A. \tag{4}
```

Whenever the coefficients are nonnegative, at least two per row are positive. With just one neighbour the coordinate missed by both pairs would be strictly negative on the left, and no row can vanish alone. Thus $`Z_A`$ is strictly positive on $`A`$, since all neighbours are strictly negative there. We call these the prescribed signs.

Here are rank consequences of the signs. No two of these vectors are collinear. Any nine span $`H`$. Indeed a nonconstant linear functional represented by five entries is strictly positive on the vector for its top two indices, and strictly negative on that for its bottom two, by the weighted average argument in [the matrix lemma](selection.md). Choose a fixed tie order, so the two pairs are distinct. Any six span at least three dimensions. A plane containing such vectors is cut by the five coordinate hyperplanes into at most ten sectors. Each vector and its negative need separate sectors because the sign patterns are all distinct.

**Endpoints.** At finite $`t`$ a nonnegative solution cannot have $`x_A=y_i`$ at an endpoint of the extended path for $`A=ij`$. For $`t\le t_0`$ it cannot even lie on the added segment at $`i`$. To see both assertions put $`s=\sum_{B\sim A}q_{AB}`$. In these cases $`y_j\cdot x_A<-1/9`$ and $`y_i\cdot x_A\ge5/8`$. The coordinates $`j,i`$ of (4) give

```math
 \frac{3t/5+c_i(y_i\cdot x_A)}{2t/5+2c_i/3}
 \le s <
 \frac{3t/5-c_j/9}{2t/5+c_j/9}.
```

For $`t\le9/20`$ the left side is at least $`15/16`$ and the right side at most $`193/212`$. For $`9/20\le t\le1/2`$ the left side is at least $`429/436`$ using $`c_i\le3`$, while the right side is at most $`22/23`$ using $`c_j\ge1/2`$. For $`t\ge1/2`$ at the endpoint we have $`y_i\cdot x_A=1`$ so the left side is $`3/2`$ and the right side smaller. The other end is identical.

**Energy.** For $`t\le t_0`$ each selected point at a nonnegative solution therefore lies on its original path and has norm one. In fact no strictly positive solution exists in this range. Otherwise, by [the matrix lemma, Section 3](selection.md), there is a positive diagonal matrix $`D`$ such that $`M=D(I+Q)`$ is symmetric positive semidefinite, where $`Q`$ has entries $`q_{AB}`$ on directed edges and zero elsewhere. We use the lemma up to its comparison step, which needs no unit lengths.

Let $`X,V`$ be the arrays of rows $`x_A^\top,v_A^\top`$. Then $`M(XL^\top+tV)=0`$, so (2) gives

```math
 t^2\mathop{\mathrm{tr}}(V^\top M V)
 =\mathop{\mathrm{tr}}(L X^\top M X L^\top)
 \ge \frac5{18}\mathop{\mathrm{tr}}(X^\top M X)
 >\frac5{18}\frac56\mathop{\mathrm{tr}}(V^\top M V).
```

The last inequality compares the entries on the diagonal and edges. The vectors $`\sqrt{5/6}\,v_A`$ are unit, with edge inner products $`-2/3`$, while the original path points have strictly larger edge inner products. The trace on the far right is nonnegative and $`t_0^2<25/108`$, a contradiction.

## 4. Why a coefficient must reach zero

We prove that at some finite $`t\ge t_0`$ a nonnegative solution with a zero coefficient is a limit of strictly positive solutions.

On the open set of prescribed signs, solve the three coordinates outside $`A`$ in (4) for the three $`q_{AB}`$. Use the normalized vectors, so this also works at infinity. The three neighbour columns restricted to these coordinates are independent. Each has positive sum since its omitted coordinates are strictly negative. Each has exactly one negative entry, at a different position for each column. A dependence would equate one positive multiple of a column to a nonzero nonnegative combination of the other two, impossible at that negative position. The coefficients thus depend continuously on the path parameters and $`t`$.

There remains just one equation per pair $`A=ij`$, $`i\lt j`$, since the coordinates sum to zero. Take

```math
 F_A=(e_i-e_j)^\top L\left(x_A+\sum_{B\sim A}q_{AB}x_B\right)=0. \tag{5}
```

Indeed the terms in $`t`$ cancel in the difference of the two coordinates, both for $`v_A`$ and for all three $`v_B`$. Formula (5) continues to infinity and retains information even there.

At infinity the signs hold throughout the parameter cube $`[0,1]^{10}`$, and the coefficients equal $`1/2`$ because $`v_A+\sum_{B\sim A}v_B/2=0`$. At $`s_A=0`$ we have $`x_A=y_i`$ of norm one. In (5) the inner product with $`y_i`$ of the parenthesized vector is strictly greater than $`1-3(2/3)/2=0`$, and that with $`y_j`$ is negative. Thus $`F_A>0`$ at $`s_A=0`$ and symmetrically $`F_A<0`$ at $`s_A=1`$. The degree of $`F`$ at zero in the open cube is nonzero, by straight-line homotopy to the map with entries $`1-2s_A`$.

Consider the zeros of (5) in the open cube with prescribed signs and all $`q_{AB}>0`$, over $`t_0\le t\le\infty`$ compactified by $`t/(1+t)`$. At any limit of such zeros the signs and the interior condition persist. Indeed, for finite values of $`t`$ in the sequence, the equations (4) in normalized form bound all coefficients, since on either coordinate in $`A`$ all the neighbour entries are uniformly strictly negative. Pass to limits in (4) along a subsequence. Nonnegative coefficients force the strict signs, and continuity now applies to (5). Section 3 excludes endpoints. At infinity the signs and exclusion hold directly.

If no coefficient reached zero at a limit, the indicated zero set would be compact in the open region where the equations were defined with positive coefficients. The [Brouwer degree](https://ww2.ii.uj.edu.pl/~zgliczyn/cap07/toptools.pdf#page=1) on the slices of this region would then be constant. In detail, near each fixed time take an open neighbourhood of its zero slice with closure inside that time's region. By compactness its closure stays inside the region at nearby times and all nearby zeros stay in the neighbourhood. Apply excision and homotopy invariance on that fixed neighbourhood. An empty slice stays empty locally by the same compactness. The degree is nonzero at infinity and zero at $`t_0`$ by Section 3, a contradiction. This proves the assertion.

## 5. Structure at a limiting zero

Fix such a limit and a sequence of strictly positive solutions converging to it. Keep (3) in force, with $`p\ge24/125`$. In the directed graph of strictly positive coefficients at the limit, take a strongly connected component $`W`$ with no edge directed out of it. Its edges are bidirectional. In fact at each preceding solution the [matrix lemma](selection.md) gives positive diagonal multipliers $`d_A`$ with $`d_Aq_{AB}=d_Bq_{BA}`$. Products of coefficients around a cycle and its reverse agree also in the limit. Every directed edge inside the component is on a directed cycle.

The resulting undirected graph on $`W`$ is connected with degrees two or three. It has a symmetric positive semidefinite matrix $`M_W`$ with positive diagonal, positive entries on exactly its edges off the diagonal and kernel containing the coordinate columns of the vectors $`Z_A`$ in $`W`$. Indeed normalize the multipliers at each preceding solution to be one at a fixed vertex in $`W`$. Their ratios along the edges in $`W`$ converge to finite positive numbers. Take limits of the principal matrices on $`W`$ and use (4), since the rows have no positive coefficients to the outside.

Write $`m=|W|`$ and $`b`$ for its number of degree-three vertices. The Petersen graph has girth five. There is no triangle of disjoint pairs and two distinct vertices have at most one common neighbour. Hence $`m\ge5`$. The number $`b`$ is even. We record three elementary consequences of (4).

* If $`b=0`$, the component is a cycle and its vectors span a plane. Two consecutive vectors determine a plane containing all others by recurrence at the degree-two vertices.
* A bridge is impossible. Deleting one would leave a cycle on each side, since the original minimum degree is two. This forces two disjoint pentagons on ten vertices joined by the bridge, since the girth excludes chords. Each pentagon spans a plane by recurrence at the four vertices away from the bridge. The equation at a bridge end forces the vector at the opposite end into this plane. Thus the two planes span at most three dimensions, impossible for ten vectors.
* If $`b>0`$, suppress paths of degree-two vertices to obtain a connected cubic multigraph on the $`b`$ vertices of degree three. There are no loops, since the third edge at the base of a loop would be a bridge before suppression. Each path lies in the span of its two endpoints, by recurrence and noncollinearity. Thus the rank is at most $`b`$. If $`b=4`$, some pair of vertices is joined by exactly one path, since otherwise all incidences would be in triple edges, contrary to connectedness. The equation at the first of that pair now yields a nontrivial relation on the four vectors. In the path expansions the vector at the other end occurs exactly once with nonzero coefficient by noncollinearity. Thus the rank is at most three.

## 6. Ruling out the larger components of full rank

For $`m=10`$ the absent edges form a nonempty matching. If at least three are absent, $`b\le4`$, contrary to rank four by Section 5. Suppose just one or two are absent. Choose a missing edge $`AB`$ and denote the other two neighbours of $`A`$ by $`C,D`$.

At each preceding solution take a unit linear functional on $`H`$ annihilating $`Z_C`$ and its three neighbours. By the sign argument of [the matrix lemma](selection.md), it has strictly alternating signs on the complementary six-cycle. Pass to a limit of the functionals along a subsequence. This gives a unit functional with weakly alternating signs on that cycle, vanishing on the other four vertices. It vanishes at $`D`$ as well, by (4) at $`A`$ since the coefficient to $`B`$ is now zero. Here $`D`$ is on the cycle, since $`C,D`$ are nonadjacent. At a zero on the cycle, (4) forces zero at each remaining cycle neighbour, because those neighbours have the same weak sign. The cycle stays connected since $`AB`$ is outside its edge set and at most one more edge is missing. Thus the functional vanishes everywhere, contradicting rank four.

For $`m=9`$ let $`ab`$ be the omitted pair and use $`k,l`$ for the other three indices. The three neighbours of $`ab`$ already have degree two. If any further edge within the nine is absent, then $`b\le4`$, again impossible. Otherwise suppressing those three degree-two vertices gives the complete bipartite graph between $`ak`$ and $`bl`$, with direct edges for $`k\ne l`$ and one two-edge path for each $`k=l`$. Eliminate the three mutually nonadjacent degree-two vertices in $`M_W`$ by a Schur complement on their positive diagonal block. We obtain a positive semidefinite matrix of size six and nullity at least four, since the elimination preserves nullity. Its off-diagonal entries are positive on the direct edges, strictly negative on the other cross pairs and zero within each side. Every diagonal entry is positive, since a zero would force a zero row. A Gram representation thus contains three mutually orthogonal nonzero vectors on one side, impossible in rank at most two.

For $`m=6,7`$, the induced graph has at most two vertices of degree three. To see this let $`r=10-m`$. The $`r`$ omitted vertices induce a forest with at most $`r-1`$ edges. At least $`3r-2(r-1)=r+2`$ edges therefore run to the component, each at a distinct vertex there by the minimum degree. Hence $`b\le m-r-2\le2`$. Section 5 then gives rank at most two, contrary to the six-vector bound.

## 7. Eight vertices

The omitted two vertices must be adjacent, say $`ab,cd`$. Otherwise their common neighbour would have degree at most one. Denote the remaining index by $`e`$. Each of the four vertices $`ie`$ for $`i\ne e`$ now has degree two. Thus $`b\le4`$ and by Section 5 the vectors in $`W`$ span at most three dimensions.

Let $`h`$ be a nonconstant vector orthogonal to all eight vectors, shifted by a constant to have $`h_e=0`$. Every choice of the top two entries and the bottom two entries must give the two omitted pairs, by the strict weighted average comparison in Section 3. After negation if necessary, $`h_a,h_b>0`$ and $`h_c,h_d<0`$. These inequalities are strict since a tie with the middle entry would permit a different pair.

Write $`u_i=|h_i|`$ for $`i\ne e`$. For such $`i`$ let $`j`$ be its partner in the omitted pair, and $`k,l`$ the opposite pair. Abbreviate $`\beta_r=-Z_{ie}(r)`$ for $`r=j,k,l`$. By (4), the positive entries at $`i,e`$ come from the same combination of negated neighbour vectors. By (3) their ratio satisfies $`Z_{ie}(e)/Z_{ie}(i)\le U_e/l_i`$. Since all entries sum to zero,

```math
 Z_{ie}(i)\ge \lambda_i(\beta_j+\beta_k+\beta_l),\qquad
 \lambda_i=\frac{l_i}{l_i+U_e}.
```

Orthogonality gives $`u_j\beta_j=u_i Z_{ie}(i)+u_k\beta_k+u_l\beta_l`$. In particular $`u_j-\lambda_i u_i>0`$, so we may bound $`\beta_j`$ above after moving its term to the left. Thus

```math
 u_j U_j\ge u_i\lambda_i(U_j+l_k+l_l)+u_k l_k+u_l l_l.
```

Multiply the four inequalities and use the geometric mean inequality for sums (Hölder). The assignments $`i\mapsto j,k,l`$ can each be taken as permutations, by pairing the two opposite pairs in the two possible ways for $`k,l`$. Cancelling the geometric means of the $`u_i U_i`$ gives

```math
 1\ge R\left(2+\left(\prod_{i\ne e}\frac{U_j+l_k+l_l}{l_i+U_e}\right)^{1/4}\right),
 \qquad R=\left(\prod_{i\ne e}\frac{l_i}{U_i}\right)^{1/4}. \tag{6}
```

Put $`c=c_e`$, $`d=(5-c)/4`$. The function $`x\mapsto\log((p+x/9)/(p+2x/3))`$ is convex for $`x>0`$ by differentiation. Thus $`R\ge(p+d/9)/(p+2d/3)`$. Each numerator inside the product in (6) is at least $`3p+4/9`$ since each $`c_i\ge1/2`$. The geometric mean of its denominators is at most $`2p+d/9+2c/3`$. Consequently

```math
 1\ge \frac{p+d/9}{p+2d/3}
 \left(2+\frac{3p+4/9}{2p+d/9+2c/3}\right).
```

Both fractions increase with $`p`$ because $`d>0`$ and $`3(d/9+2c/3)>8/9`$. Already at $`p=24/125`$ the right side exceeds one. Subtract one and clear the two denominators to get

```math
 \frac{23c^2}{324}-\frac{1367c}{6750}+\frac{149399}{1012500},
```

which has discriminant $`-90671/102515625`$ and positive leading coefficient. This rules out eight vertices.

## 8. Five vertices

The component is a pentagon, so the five vectors span a plane. Each index occurs in exactly two of their pair labels, since labels containing one index form an independent set of size at most two in a pentagon, and there are ten incidences.

List the vectors $`T_0,\ldots,T_4`$ in angular order in their plane, with indices read modulo five. Each coordinate is positive at exactly two vectors. They are consecutive in angular order because the strict positive half-plane cuts out an open semicircle. These five consecutive pairs of positions are all different, since different labels cannot share two indices. Therefore for each $`j`$ there is a distinct coordinate $`r(j)`$ which is negative precisely at $`T_{j-1},T_j,T_{j+1}`$. These three rays lie in angular order within an open semicircle. Indeed the negative half-plane contains them and excludes the two others.

Take oriented determinants in the plane, positive in the chosen angular direction. Put

```math
 P_j=\det(T_j,T_{j+1})>0,\qquad
 S_j=\det(T_{j-1},T_{j+1})>0.
```

The identity $`S_j T_j=P_j T_{j-1}+P_{j-1} T_{j+1}`$ and (3) in coordinate $`r=r(j)`$ give

```math
 S_j U_r \ge (P_j+P_{j-1})l_r\ge 2\sqrt{P_jP_{j-1}}\,l_r.
```

Write $`P,S`$ for the respective geometric means. The determinant identity for the four consecutive vectors starting at $`T_j`$ reads

```math
 P_j P_{j+2}=S_{j+1} S_{j+2}+S_{j-1} P_{j+1}.
```

Indeed $`\det(T_j,T_{j+3})=-S_{j-1}`$. Multiplying and using Hölder gives $`P^2\ge S^2+SP`$, whence $`2P/S\ge1+\sqrt5`$. Multiplying the coordinate inequalities and using the same log convexity as in Section 7 with all five indices gives

```math
 1+\sqrt5\le \frac{2P}{S}
 \le\left(\prod_{i\in I}\frac{U_i}{l_i}\right)^{1/5}
 \le\frac{p+2/3}{p+1/9}<3,
```

where $`p\ge24/125>1/6`$. This final contradiction exhausts the possible components, proving the theorem.

---

The proof is analytic. The [supplementary checks](verify.py) are not used to infer a degree, a rank or an inequality for a continuum of inputs. See the [source and verification notes](sources.md) for scope and review status.
