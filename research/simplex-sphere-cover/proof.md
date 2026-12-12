# The regular-simplex cover of the sphere is not optimal in dimensions five and higher

We work on the unit sphere $`S^{n-1}\subset\mathbb R^n`$ with chordal distance. Put

```math
 r=\lfloor n/2\rfloor,\quad s=\lceil n/2\rceil,\quad
 \lambda=\sqrt{\frac{rs}{(r+1)(s+1)}},\quad
 D_n=\sqrt{2+2\lambda}.
```

**Theorem.** For every $`n\ge5`$ there is a smooth diffeomorphism of the sphere, arbitrarily close to the identity, that takes the $`n+1`$ closed cells of the regular-simplex partition to sets of diameter strictly smaller than $`D_n`$.

Here $`D_n`$ is the diameter of each original cell. This disproves the optimality conjecture recorded by [Kalai, Section 4.4 after Problem 4.5](https://arxiv.org/abs/1505.04952). See the [source notes](sources.md) for the distinction from the asymptotic problem in that survey.

The difficult part of moving a diametral pair is that nearby points can take its place. We first find all the pairs, then choose the first derivatives of the deformation along their faces to control this loss. A circulation on a six-cycle provides a positive total gain at second order. A final correction shares that gain among all the pairs.

## 1. The undeformed cells

Write $`N=n+1`$, $`I=\{1,\ldots,N\}`$. Use the Euclidean subspace $`H=\mathbf1^\perp\subset\mathbb R^N`$ and its unit sphere. For a nonempty proper subset $`A`$ of $`I`$, write

```math
 v_A=\mathbf1_A-\frac{|A|}{N}\mathbf1,\qquad
 u_A=\frac{v_A}{\|v_A\|},\qquad
 T_A=\{p\in H:\mathop{\mathrm{supp}}p\subseteq A\}.
```

Write $`v_j=v_{\{j\}}`$. The cell $`C_i`$ consists of unit vectors in the positive span of $`v_j`$ for $`j\ne i`$. Equivalently $`x_i`$ is a minimum coordinate of $`x`$, since the coefficients of the expansion in this basis are $`x_j-x_i`$. Thus the cells are the radial projections of simplex facets and also the Voronoi regions of the opposite regular simplex.

**Diametral pairs.** The minimum inner product in $`C_i`$ is $`-\lambda`$. Its unordered minimizing pairs are precisely $`u_A,u_B`$ where $`A,B`$ partition $`I\setminus\{i\}`$ and their sizes are $`r,s`$ in some order.

Indeed, a minimum $`-\mu`$ has $`0<\mu<1`$ by testing two different rays and using that the cone contains no line. Let its unit vectors be $`x,y`$, with positive coefficient supports $`A,B`$ in the basis above. If $`j\in A\cap B`$, variations in either vector along $`v_j`$ followed by normalization are allowed in both signs. First derivatives give

```math
 v_j\cdot(y+\mu x)=v_j\cdot(x+\mu y)=0.
```

Thus $`v_j`$ is perpendicular to both vectors. Moving them by opposite multiples of $`v_j`$ and normalizing strictly decreases their inner product, a contradiction.

For disjoint supports write the positive coefficients of $`x,y`$ as $`\alpha_j,\beta_j`$, with sums $`P,Q`$. For $`a=|A|,\ b=|B|`$ we have

```math
 x\cdot y=-PQ/N,\qquad
 1=\sum_{j\in A}\alpha_j^2-P^2/N\ge P^2(1/a-1/N)
```

and the analogous inequality for $`Q`$. Hence $`\mu\le\sqrt{ab/((N-a)(N-b))}`$, with equality precisely at the normalized face centres. This bound increases in each size, so the largest possible value requires $`a+b=n`$. Then its square is $`ab/(ab+n+1)`$, maximized exactly at the balanced sizes. This proves the description.

**Persistence of the faces.** At such a minimum, adding a ray $`v_j`$ for $`j\in B`$ to $`u_A`$ and normalizing gives strictly positive first derivative of the inner product. In fact

```math
 v_j\cdot (u_B+\lambda u_A)
 =\frac{1}{N\|v_B\|}\left(a+1-\frac{ab}{b+1}\right)>0.
```

The other side is symmetric. Consequently, under any smooth deformation of the sphere tending to the identity in $`C^1`$, every minimizing pair in the deformed cell has preimages near an original minimizing pair and on the same two faces, for sufficiently small deformations. For clarity, compactness puts the preimages in any prescribed neighbourhoods of the original minima. The displayed derivatives stay strictly positive there. If a coefficient outside the original support were positive, decreasing it slightly and normalizing would reduce the deformed objective. The coefficients in the original support stay positive by continuity.

## 2. A graph of the pairs

Let $`G`$ have as vertices all sets of size $`r`$ or $`s`$ in $`I`$, using one copy when the sizes coincide. Its edges are the pairs $`AB`$ of disjoint sets with $`a+b=n`$. An edge has a unique missing index $`i`$. At $`A`$ its neighbours are

```math
 B_i=I\setminus(A\cup\{i\}),\qquad i\notin A .
```

In local formulas $`a=|A|`$ and $`b=n-a`$. This graph is connected. Any two $`r`$-sets differing by a single exchange have the complement of their union as a common neighbour. Exchanges connect all $`r`$-sets, and every $`s`$-set has a neighbour.

Choose vectors $`h_A\in T_{I\setminus A}`$ satisfying

```math
 h_A(i)+h_B(i)=0\qquad\text{on edge }AB\text{ missing }i.
```

These are the signed outgoing flows of a circulation. We will specify one in Section 4. Also choose $`k_A\in T_{I\setminus A}`$, with no edge constraint, for a second-order correction. Define a vector on $`A`$ by

```math
 Q_A=\sum_{i\notin A} h_{B_i}|_A .
```

Restrictions here are extended by zero. Its coordinate sum is $`-\sum_{i\notin A}h_{B_i}(i)=\sum_{i\notin A}h_A(i)=0`$. Define $`L_A:T_A\to T_{I\setminus A}`$ by

```math
 (L_Ap)(i)=p\cdot h_{B_i}-\frac{p\cdot Q_A}{b+1}
 \quad(i\notin A).
```

The subtraction makes the sum of these entries zero. This linear map controls the motion near the centre of the face.

## 3. Moving centres and controlling nearby points

Write $`[w]=w/\|w\|`$ for $`w\ne0`$. Near $`u_A`$ the chart $`p\mapsto[v_A+p]`$ with $`p\in T_A`$ parametrizes the relative interior of the face. Use the deformation

```math
 F_t([v_A+p])=
 [v_A+p+t h_A+t L_Ap+t^2 k_A].
```

All the choices are simultaneous. Indeed the full chart allows an additional summand $`w\in T_{I\setminus A}`$ in the argument, since these two tangent spaces are orthogonal and span the tangent hyperplane. In that chart leave $`p`$ unchanged and add $`t h_A+t L_Ap+t^2k_A`$ to $`w`$ with a smooth cutoff equal to one near zero and supported inside the chart. Take disjoint chart neighbourhoods of the finitely many distinct centres and use the identity elsewhere. For sufficiently small $`t`$ these are diffeomorphisms. In chart coordinates the compactly supported change has derivative of norm less than one, so the inverse exists by contraction and is smooth by the inverse function theorem.

Fix an edge $`AB`$ missing $`i`$. To expand the inner product on the two faces, multiply it by the positive constant

```math
 M=\|v_A\|\|v_B\|=\frac{\sqrt{ab(a+1)(b+1)}}{N},
```

the same on all edges. In the variables $`p\in T_A,q\in T_B`$ the scaled inner product of the two images is

```math
\begin{aligned}
 &-\frac{ab}{N}
 +\frac{b}{2(b+1)}\left(\|p\|^2+t^2\|h_A\|^2\right)
 +\frac{a}{2(a+1)}\left(\|q\|^2+t^2\|h_B\|^2\right)
 \\ &\quad+\frac{t}{b+1}p\cdot Q_A+\frac{t}{a+1}q\cdot Q_B
 -t^2\left(h_A(i)^2+k_A(i)+k_B(i)\right)
 +O\big((|t|+\|p\|+\|q\|)^3\big).
\end{aligned}
```

To see this, $`v_B\cdot z=-z(i)`$ for $`z\in T_{I\setminus A}`$. Thus the term linear in $`t`$ vanishes by the edge constraint. The supports give $`p\cdot q=0`$ and $`h_A\cdot h_B=-h_A(i)^2`$. The two terms involving $`tp`$ combine to $`t(p\cdot h_B-(L_Ap)(i))`$, giving the displayed average. Likewise for $`tq`$. The first normalization factor is

```math
 \frac{\|v_A\|}{\|v_A+p+t h_A+t L_Ap+t^2k_A\|}
 =1-\frac{\|p\|^2+t^2\|h_A\|^2}{2\|v_A\|^2}+O((|t|+\|p\|)^3).
```

Use $`\|v_A\|^2=a(b+1)/N`$ and the corresponding formula for $`B`$.

The Hessian in $`p,q`$ at zero is positive definite. The implicit function theorem applied to the two gradients gives a unique nearby stationary pair, with both variables $`O(t)`$. Section 1 puts every global minimizer on one of these branches. Completing squares gives the scaled value on the branch as

```math
 -ab/N+t^2(c_{AB}-k_A(i)-k_B(i))+O(|t|^3),
```

where

```math
 \begin{aligned}
 c_{AB}={}&\frac{b\|h_A\|^2}{2(b+1)}
 +\frac{a\|h_B\|^2}{2(a+1)}-h_A(i)^2
 \\ &-\frac{\|Q_A\|^2}{2b(b+1)}
 -\frac{\|Q_B\|^2}{2a(a+1)}.
 \end{aligned}
```

In detail, the gradients give $`p=-tQ_A/b+O(t^2)`$ and $`q=-tQ_B/a+O(t^2)`$. The two subtractions in the second line account for allowing the farthest points to move.

## 4. A positive sum from six edges

Sum over unordered edges. Each vertex $`A`$ occurs $`b+1`$ times. Charge half of $`h_A(i)^2=h_B(i)^2`$ to each endpoint. We get

```math
 2\sum_{AB\in E(G)}c_{AB}
 =\sum_{A\in V(G)}
 \left((b-1)\|h_A\|^2-\frac1b\|Q_A\|^2\right),
 \qquad b=n-|A|.
```

Split $`I`$ into disjoint cores $`U,V`$ of sizes $`r-1,s-1`$ and three remaining indices $`1,2,3`$, renumbering as needed. The six vertices

```math
 U_j=U\cup\{j\},\qquad V_j=V\cup\{j\},\qquad 1\le j\le3,
```

form a six-cycle using edges $`U_j V_k`$ for $`j\ne k`$. Orient it cyclically and send one unit of flow around it. Thus $`h_A(i)`$ on a cycle edge is $`+1`$ at its tail and $`-1`$ at its head. All other entries vanish. The sum of squared norms is six on each triple.

Here is a count including the $`Q_A`$ at vertices **off** the cycle. For a fixed allowable size $`a`$ and $`b=n-a`$ we have

```math
 \sum_{|A|=a}\|Q_A\|^2
 =(a-1)\sum_{|B|=b}\|h_B\|^2 .
```

First consider the diagonal terms in the squares. For a given $`B`$ and a nonzero entry $`h_B(j)`$, we can omit any one of the $`a`$ indices outside $`B\cup\{j\}`$ to obtain a complementary $`A`$ containing $`j`$. Thus the diagonal contribution is $`a\sum_{|B|=b}\|h_B\|^2`$.

For a cross term, two distinct supported $`b`$-sets must fit in the same complement of size $`b+1`$. They must intersect in $`b-1`$ indices. This happens precisely within a triple. Indeed the two triples can both have size $`b`$ only when $`r=s`$, in which case $`b\ge3`$ and sets from opposite triples meet in at most one index. Within a triple each pair determines a unique complementary $`A`$. The only common nonzero coordinate of the two flows is the third of the three special indices. Their values there are opposite by the cyclic orientation. This coordinate lies in $`A`$. The three pairs therefore contribute $`-6`$ per triple after doubling. This proves the count.

Each triple of $`b`$-sets now contributes

```math
 6\left(a-1-\frac{a-1}{b}\right)
```

to the sum for $`2\sum c_{AB}`$, combining its own squared norms with the losses it induces on the complementary size. Equivalently

```math
 \sum_{AB\in E(G)}c_{AB}
 =3(r-1)(s-1)\left(\frac1r+\frac1s\right)>0.
```

## 5. Sharing the gain

Let $`\bar c`$ be the mean of the $`c_{AB}`$ over edges. We need $`k_A\in T_{I\setminus A}`$ with

```math
 k_A(i)+k_B(i)=c_{AB}-\bar c
 \qquad(AB\text{ missing }i).
```

Every zero-sum function on the edges occurs on the left. Indeed at a single vertex we may put $`+1,-1`$ on any two incident edges, with zero elsewhere. This produces the difference of their unit edge vectors. Since the graph is connected, chaining such differences gives the difference for any two edges, and these span the zero-sum functions.

With this choice every branch of minima has scaled value $`-ab/N+\bar c t^2+O(|t|^3)`$. There are finitely many branches. For all sufficiently small nonzero $`t`$ the minimum inner product in every deformed cell exceeds $`-\lambda`$. The cells cover the sphere since $`F_t`$ is onto. This proves the theorem.

## 6. Consequences

* A partition is obtained by assigning boundary ties arbitrarily. Coning the closed cells to the origin gives a cover of the unit ball with the same strict improvement. For $`x,y`$ on the sphere, the maximum of $`\|\rho x-\sigma y\|`$ on $`[0,1]^2`$ is at a corner by convexity, hence is $`\max(1,\|x-y\|)`$.
* Write $`r_\Delta(n)=1/D_n`$. If the largest new diameter is $`D'<D_n`$, then for $`r_\Delta(n)<R<1/D'`$, scaling gives a cover of $`S^{n-1}(R)`$ by $`n+1`$ closed sets of diameter strictly below one. Assigning ties in index order gives a Borel proper unit-distance colouring. The lower bound of [Cherkashin and Voronov, Theorem 1.1](https://arxiv.org/abs/2611.38307) gives equality of the ordinary and measurable chromatic numbers with $`n+1`$ throughout this interval. This answers the existence questions in their Section 6 for every $`n\ge5`$.

In dimension four, where $`r=s=2`$, opposite triples can contribute extra cross terms. A [different argument](global.md) proves the simplex optimal in that case. The [volume bound](deficit.md) determines the order of the deficit from two. The exact optimum for $`n\ge5`$ and the sharp asymptotic constant are left open.
