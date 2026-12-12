# A path selection obstruction on the three-sphere

**Research status.** This is a reduction of the remaining global four-dimensional question in [Kalai, Section 4.4](https://arxiv.org/pdf/1505.04952#page=9). The [local result](four.md) has a different proof. We derive a necessary property of every hypothetical improvement. The existence of the simultaneous selection that would rule it out is open here.

## 1. Ten paths from a better cover

Suppose five sets cover the unit three-sphere and all diameters are strictly less than $`\sqrt{10/3}`$. Take open neighbourhoods $`E_i`$ retaining the strict bound. Use $`I=\{1,\ldots,5\}`$ and let

```math
 X_A=\bigcap_{k\notin A}E_k,\qquad Y_i=X_{\{i\}}.
```

For any disjoint $`A,B`$ of size one or two, and $`x\in X_A,y\in X_B`$, we have

```math
 -2/3\lt x\cdot y<-1/9.
```

They share a cell, giving the first inequality. Put $`\theta=\arccos(2/3)`$. At every point of the closed angular cap about $`-x`$ of radius $`\theta`$, the available indices are confined to $`A`$. Thus the caps around $`-x,-y`$ are disjoint. The angle exceeds $`2\theta`$ and $`\cos(2\theta)=-1/9`$.

**Path lemma.** Each $`Y_i`$ is nonempty. For each pair $`A=\{i,j\}`$, a path inside $`X_A`$ joins a point of $`Y_i`$ to a point of $`Y_j`$. The choices of endpoints for different paths need not agree.

Take a partition of unity $`f_i`$ subordinate to the five sets, so $`f_i(x)>0`$ implies $`x\in E_i`$. For example normalize the distances to the complements by their sum. The supports of the two probability vectors $`f(x)`$ and $`f(-x)`$ are disjoint. Thus $`f`$ maps into the boundary of the four-simplex, a three-sphere. Under radial projection about its centre $`b=\mathbf1/5`$, it has odd degree. Indeed

```math
 f(x)-((1-t)b+t f(-x)),\qquad 0\le t\le1,
```

has positive dot product with $`f(x)`$ throughout because $`\|f(x)\|^2\ge1/4`$. After normalization this is a homotopy to an odd map. Use the [odd-degree theorem](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/diecktop.pdf#page=276). In particular $`f`$ is onto. The centre of the facet missing $`i`$ gives a point of $`Y_i`$.

In the target, join the two facet centres by segments through the centre of their common triangular face. Along the entire path each component outside $`A`$ is positive, so the inverse image of the path lies in $`X_A`$. Let $`U`$ be the union of the components of this open set that meet the inverse image of the first endpoint. The components are open and path connected. The boundary of $`U`$ misses $`X_A`$. The local degree on $`U`$ is constant along the target path because no point of the path lies in $`f(\partial U)`$. At the first endpoint this degree is the global degree by excision. Hence some preimage of the second endpoint lies in $`U`$. This proves the lemma.

## 2. The simultaneous selection

Index the Petersen graph by the ten pairs $`A`$, joining disjoint pairs. Write $`B\sim A`$ for neighbours. Consider the following condition on points $`x_A`$, one on each of the ten paths. For every $`A`$ there should be **strictly positive** numbers $`q_{AB}`$ such that

```math
 x_A+\sum_{B\sim A}q_{AB}x_B=0. \tag{1}
```

No symmetry is imposed on these numbers. For the regular simplex take $`x_A=u_A`$ as in [the local proof](four.md) and all coefficients $`1/2`$. Each centre lies on the shortest arc between the two corresponding simplex vertices.

**Obstruction.** In a strictly better cover, no such selection is possible, even allowing arbitrary $`x_A\in X_A`$.

We first check that any selection satisfying (1) would span $`\mathbb R^4`$. Fix $`y_i\in Y_i`$. The five vectors have pairwise negative inner products, so they span and have a linear dependence with all coefficients positive. To see this, a dependence of mixed signs equates two nonempty positive sums with negative inner product, which is impossible. A one-sign dependence cannot miss an index by taking the dot product with that vector. Thus the dependence space is one-dimensional, since otherwise a nonzero dependence could be made to miss an index. Write $`\sum c_i y_i=0`$, with $`c_i>0`$.

For each $`A`$, the entries $`c_i y_i\cdot x_A`$ are negative outside $`A`$ by Section 1. They are positive on $`A`$ by (1), since those indices lie outside every neighbour. Their sum is zero. The ten resulting vectors span $`\mathbf1^\perp`$ in $`\mathbb R^5`$. In fact any nonconstant vector has strictly positive inner product with the column belonging to the pair of its two largest entries. This follows by comparing the weighted averages on the pair and its complement. The original $`x_A`$ must therefore span. The obstruction follows from the next lemma.

## 3. A matrix lemma for the Petersen graph

**Lemma.** Let ten unit vectors $`x_A`$ spanning $`\mathbb R^4`$ satisfy (1). Some edge has $`x_A\cdot x_B\le-2/3`$.

**Signs on six vertices.** Fix $`A=\{a,b\}`$. A nonzero linear functional $`\ell`$ annihilating $`x_A`$ and its three neighbours exists by (1). The other six vertices form a six-cycle. In fact, writing $`ak=\{a,k\}`$ and $`bk=\{b,k\}`$ for $`k\notin A`$, the edges are $`ak`$ joined to $`bl`$ for $`k\ne l`$. We claim that the three $`\ell(x_{ak})`$ have one strict sign, and the three $`\ell(x_{bk})`$ the other.

For each $`k`$, the vertex complementary to $`\{a,b,k\}`$ has neighbours $`A,ak,bk`$. Applying $`\ell`$ to (1) at that vertex gives $`\ell(x_{bk})=-d_k\ell(x_{ak})`$ for some $`d_k>0`$. Now apply $`\ell`$ at $`ak`$. It follows that each $`\ell(x_{ak})`$ is a strictly positive linear combination of the other two such numbers. They cannot all be zero by spanning. One zero would force the other two to be zero by these equations, and a sign occurring just once is impossible. This proves the claim.

**Making the weights symmetric.** The fifteen bivectors $`x_A\wedge x_B`$, one per edge in any chosen orientation, span the six-dimensional exterior square. Otherwise a nonzero alternating bilinear form $`\omega`$ vanishes on every adjacent pair. Choose $`A`$ for which $`\ell=\omega(x_A,\cdot)`$ is nonzero. The sign argument shows that $`\omega(x_A,x_B)`$ is nonzero for all $`B`$ sharing exactly one index with $`A`$. Take three distinct pair labels containing $`a`$, including $`A`$. The form at each of these vertices is nonzero, so within this triple the two values directed out of each vertex have the same strict sign. This is impossible by antisymmetry, since it would require opposite signs at the ends of all three edges of a triangle.

For any ten real scalars $`t_A`$, the edge array

```math
 t_A q_{AB}-t_B q_{BA}
```

is in the kernel of the map sending the oriented edge basis to these bivectors. Indeed the resulting sum is $`\sum_A t_A x_A\wedge\sum_{B\sim A} q_{AB}x_B=0`$. This kernel has dimension $`15-6=9`$. The map from ten scalars into it therefore has a nonzero kernel. Choose such a nonzero $`t`$. Connectedness and positivity force all entries to have the same strict sign, so take $`t_A>0`$. Write

```math
 w_{AB}=t_A q_{AB}=t_B q_{BA}=w_{BA}>0.
```

**Positivity of the matrix.** Let $`M`$ have diagonal $`t_A`$, entries $`w_{AB}`$ on the edges, and zeros elsewhere. By (1) the four coordinate columns of the configuration are in its kernel. Thus $`\mathop{\mathrm{rank}} M\le6`$.

On the six-cycle above the principal submatrix $`M_C`$ has a kernel vector $`z`$ given by the values of $`\ell`$, since the other four values vanish. Put $`Z=\mathop{\mathrm{diag}}z`$. The symmetric matrix $`Z M_C Z`$ has row sums zero and strictly negative off-diagonal entries on the cycle edges, since the signs alternate. It is a weighted graph Laplacian. Its quadratic form is a positive weighted sum of squared differences around the cycle. Thus $`M_C`$ is positive semidefinite of rank five. The vertex $`A`$ has no edge to the cycle and $`t_A>0`$, so adjoining it gives a positive semidefinite principal submatrix of rank six. By the rank bound, $`M`$ itself is positive semidefinite. Indeed it already has a six-dimensional subspace of strict positivity.

**Comparison.** For any ten unit vectors $`u_A`$ we consequently have

```math
 0\le\sum_A t_A + 2\sum_{AB}w_{AB}\,u_A\cdot u_B,
```

where each edge occurs once. This follows by summing the quadratic form over coordinate columns. For $`x_A`$ there is equality. Take $`u_A`$ to be the regular-simplex face centres, with edge inner products all $`-2/3`$. Since the edge weights are strictly positive, the weighted mean of the inner products for $`x_A`$ is at most $`-2/3`$. This proves the lemma.

## What remains

An affirmative selection theorem for the paths coming from the cover would prove global optimality. Section 1 gives paths and Section 3 rules out a positive selection in a better cover. Neither shows such a selection exists. In particular solving only the ten equations for zero determinants of the four vectors at each star would miss the coefficient signs. The proof of the matrix lemma uses strict positivity both for the alternating signs and for the dimension argument that makes the weights symmetric.

This is an author-checked intermediate argument for [issue 1590](https://github.com/1337isnot1337/solved-conjectures/issues/1590), without independent or formal verification. The [source notes](sources.md) describe the original question. Searches for Petersen graph stresses, vector colourings, minimum semidefinite rank and spherical rigidity concern related matrix techniques. No separate priority claim is made for the matrix lemma.
