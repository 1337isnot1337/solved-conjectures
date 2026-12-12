# A spectral gap from short cycles

We prove [Terwilliger’s finiteness conjecture](https://arxiv.org/pdf/2610.36620v2#page=6) for **amenable graphs at every scale $`s\ge3`$**. Here an infinite graph is amenable if there are finite nonempty vertex sets whose number of outgoing edges divided by their size tends to zero. We also prove a Hilbert space fixed-point result. The case of infinite graphs with positive expansion is open in general.

Let $`G`$ be a connected simple graph of maximum degree $`k`$ and girth $`2s-1`$ or $`2s`$. For pairs at distance $`s`$ there are $`c`$ choices of a step toward the other vertex, and at distance $`s-1`$ there are $`a`$ choices of a step staying at that distance. These conditions apply to ordered pairs.

**Theorem.** Take $`s\ge3`$ and $`c\gt1`$. At fixed parameters, simple random walk on these graphs has a uniform positive spectral gap. In particular every amenable graph in the class is finite. If $`a\gt c`$ and the diameter is at least $`s`$, a lower bound for the gap is

```math
 2\eta,\qquad
 \eta=\frac{a^2}{4096s(ck+a^2)}.                                  \qquad (1)
```

By gap we mean a lower bound on the spectrum of the normalized Laplacian off the constant functions in the degree-weighted square-summable space. On an infinite graph only the zero constant is in this space. For example, an infinite graph with $`(s,c)=(4,3)`$ would have $`(a-3)^2\gt8(k-1)`$ by [the degree bound](FOUR.md). Hence (1) forces a positive lower bound independent even of the degree there.

Terwilliger’s theorem gives finiteness for $`a\le c`$. For fixed parameters this gives bounded order too. Otherwise one could take a sequence of rooted graphs of unbounded order, pass to a diagonal subsequence on finite balls, and get an infinite graph with the same local conditions. The girth condition persists since $`a\gt0`$ or $`c\gt1`$ supplies a short cycle from any path of the requisite length. A fixed bound on diameter also bounds order. Thus we may take $`a\gt c`$ and diameter at least $`s`$. By [the regularity reduction](HARMONIC.md#1-a-limit-with-maximum-energy) the degree is $`k`$ throughout and $`k-1\gt a`$.

[Chen’s Theorem 1.10](https://arxiv.org/pdf/2610.36620v2#page=6) already gives finiteness at these scales for $`c\gt2`$ outside $`(4,3)`$. The new finiteness conclusions concern $`c=2`$ and that exception. The proof uses the incidence operators of Chen’s Sections 5.3–5.5. We sum over all roots and count cycles of the two shortest possible lengths. In particular we can rotate a cycle to compute the correlation of the opposite middle increments, which controls the extra layer at odd scale.

## 1. The stronger inequality

For each oriented edge $`xy`$ take an affine isometry

```math
 T_{xy}(u)=h_{xy}+\tau_{xy} u
```

of a real Hilbert space. Here $`\tau_{xy}`$ is an orthogonal operator. We require $`T_{yx}=T_{xy}^{-1}`$ and the product along each simple cycle of length at most $`2s`$ to be the identity. The product on a path $`x_0,\ldots,x_j`$ means $`T_{x_0x_1}\cdots T_{x_{j-1}x_j}`$, sending the last vertex’s coordinates into the first vertex’s coordinates. By removing reversals and splitting at repeated vertices, the same identity holds for all closed walks of length at most $`2s`$.

**Inequality.** Under the assumptions for (1), if the right-hand sum is finite, then

```math
 \sum_x\|b_x\|^2 \ \ge\ \eta\|h\|^2,\qquad
 b_x=\frac1k\sum_{y\sim x} h_{xy},\qquad
 \|h\|^2=\frac1k\sum_x\sum_{y\sim x}\|h_{xy}\|^2 .              \qquad (2)
```

The [path and cycle calculation](CYCLES.md) proves (2). It is local apart from summing over the roots. All its identities of quadratic forms are obtained from path reversal, counting each completion of a path, and the cycle condition. No invariance of the graph under automorphisms is assumed.

## 2. Expansion

Use translations by $`h_{xy}=f(y)-f(x)`$ for a square-summable scalar function $`f`$. With $`M`$ the simple walk operator and $`L=I-M`$, (2) gives

```math
 \langle f,L^2 f\rangle\ge2\eta\langle f,L f\rangle .
```

The bounded self-adjoint operator $`L`$ is nonnegative by the edge energy identity. By the spectral theorem there is no spectrum in $`(0,2\eta)`$. Indeed, a nonzero spectral projection onto a closed subinterval would violate this inequality on its range. The kernel consists of the square-summable constants by connectedness. This proves the gap.

For a finite nonempty set $`S`$ in an infinite graph, its indicator has $`\langle f,L f\rangle=|\partial S|/k`$, where $`\partial S`$ consists of the edges leaving $`S`$. Thus

```math
                  |\partial S|\ge 2k\eta |S| .
```

This proves the amenable case. The argument does not transform the spectral gap into a general diameter bound.

## 3. Short cycles and group actions

In fact, under the hypotheses of (2), there are vectors $`u_x`$ with $`\sum_x\|u_x\|^2\lt\infty`$ and $`T_{xy}(u_y)=u_x`$ at every edge. To see this, changing origins by vectors $`p_x`$ replaces $`h`$ by $`h+D p`$, where $`(D p)_{xy}=\tau_{xy}p_y-p_x`$. This conjugates products on closed walks, preserving the cycle condition. In the norm of (2),

```math
 \|D p\|^2\le4\sum_x\|p_x\|^2,\qquad
 \langle h,D p\rangle=-2\sum_x\langle b_x,p_x\rangle.
```

The second identity uses $`h_{yx}=-\tau_{xy}^{-1}h_{xy}`$. With $`p=b/2`$ we get

```math
 \|h+D p\|^2\le\|h\|^2-\sum_x\|b_x\|^2\le(1-\eta)\|h\|^2.
```

Repeat in the new coordinates. Since $`\sum_x\|b_x\|^2\le\|h\|^2`$ by Jensen’s inequality, the changes of origin are summable in the vertex Hilbert space. Their sum $`u`$ satisfies $`h+D u=0`$.

For a **finite** graph satisfying the hypotheses of (2), fill every simple cycle of length at most $`2s`$ by a disk. Then the fundamental group of the resulting complex has **Kazhdan’s property (T)**. Indeed, take any affine isometric action of this group on a real Hilbert space. Choose a base vertex and a path $`p_x`$ from it to each $`x`$, with the base path trivial. Let $`T_{xy}`$ be the action of the loop going along $`p_x`$, then $`xy`$, then back along $`p_y`$. Use the convention that the group product traverses the left factor first. Short cycle products are trivial by construction. The vectors above give a common fixed point at the base for all loop products. This is property (FH), which implies property (T) for a countable discrete group by the [Delorme–Guichardet theorem](https://ncatlab.org/nlab/files/BekkaHarpeValetteOnKashdanPropertyT.pdf#page=145). In particular every scalar assignment on the edges with zero sums on short cycles and opposite signs on reversed edges is a difference of vertex values.

The same property (T) conclusion holds in the remaining cases at $`s\ge3`$, by elementary reductions. If the diameter is less than $`s`$, the fundamental cycles of a breadth-first spanning tree have length at most $`2s-1`$, so the group is trivial. If $`a\le c`$ and the diameter is at least $`s`$, consider the one-skeleton of the universal cover of the filled complex. It is a connected graph covering $`G`$. Paths with common endpoints and lengths at most $`s`$ lift from the same point to the same endpoint, by the disk relations. Thus a lifted path of length at most $`s`$ is shortest exactly when its projection is shortest. The vertex degrees, the required counts and the girth condition persist. Indeed, shortest paths lift, and any shorter cycle upstairs would project to a nonbacktracking closed walk of the same length downstairs. Terwilliger’s theorem makes this covering graph finite. Consequently the fundamental group is finite, and every affine isometric action fixes the average of any orbit.

[Counting proof](CYCLES.md) · [Scope and author checks](REVIEW.md) · [Other partial results](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1666)
