# A local degree inequality for multicolour Ramsey numbers of odd cycles

**Research step for [Erdős 554](https://www.erdosproblems.com/554).** Suppose the edges of the complete graph on $`n`$ vertices are coloured in $`k`$ colours without a monochromatic five-cycle. Write $`d_i(x)`$ for one plus the degree of $`x`$ in colour $`i`$. Then

```math
 \boxed{\displaystyle
 \sum_x\left(\prod_{i=1}^k\frac{d_i(x)}n\right)^{1/3}\le 6^k .}
 \tag{1}
```

In particular, if each $`d_i(x)\ge \eta n/k`$ for some fixed $`\eta>0`$, then $`n\le(6(k/\eta)^{1/3})^k`$. This gives the desired comparison with the [triangle lower bound](triangle.md) under the degree hypothesis. Monochromatic triangles are allowed. The unrestricted ratio in the five-cycle case remains open.

The proof uses the ball colouring of Erdős, Faudree, Rousseau and Schelp and the orthonormal representation method of [Balla, Letzter and Sudakov, Theorem 3 and Lemma 12](https://shohamlet.github.io/papers/theta.pdf). Instead of taking the trace of a high power at individual vertices, compress a smaller odd power to a whole ball. A weighted sum of these compressions gives a diagonal bound that can be used separately for each colour.

## 1. The local form

All balls in this note are closed balls for graph distance, including their centre. Work first in one finite graph $`G`$. Assume that each radius-$`\ell`$ ball induces a graph colourable with $`q`$ colours. If $`G`$ has no $`C_{2\ell+1}`$, one can take $`q=4\ell-2`$. Indeed the layers at distances one through $`\ell`$ are each $`(2\ell-1)`$-colourable by the cited lemma. Alternate two palettes since edges change layer by at most one. See also [Axenovich et al., proof of Theorem 1.1](https://arxiv.org/pdf/2510.17981#page=4). For $`\ell=2`$, the direct argument is in [Section 1 of the five-cycle proof](five.md).

Choose an integer $`0\le a\le\ell`$ and strictly positive vertex weights $`w`$. Write $`w(S)=\sum_{x\in S}w_x`$. Put

```math
 r=\ell-a,\qquad m=2r+1,\qquad
 \gamma_y=\frac{w_y}{w(B_{2\ell+1}(y))},\qquad
 D_x=\sum_{y\in B_a(x)}\gamma_y.
```

Each $`D_x`$ lies in $`(0,1]`$ since all denominators in its sum are at least $`w(B_a(x))`$.

For the colour graphs $`G_i`$ of any edge-coloured complete graph, allow all the choices above to depend on $`i`$. We prove

```math
 \sum_x \prod_{i=1}^k \frac{D_{i,x}^{1/m_i}}{q_i}\le1.
 \tag{2}
```

Taking $`a=1`$, constant weights, and using $`|B_{2\ell+1}(y)|\le n`$, gives the analogue of (1) with exponent $`1/(2\ell-1)`$ and constant $`4\ell-2`$ for the exclusion of $`C_{2\ell+1}`$.

For $`\ell=2`$ we can keep the stronger local estimate

```math
 D_{i,x}=\sum_{y\in B_1^i(x)}\frac{1}{|B_5^i(y)|}
 \ \ge\ \frac{|B_1^i(x)|}{|B_6^i(x)|}.
```

The same five-cycle comparison therefore holds if $`|B_1^i(x)|\ge(\eta/k)|B_6^i(x)|`$ for all colours and vertices. This permits arbitrarily small components and isolated vertices. More generally the arithmetic-geometric mean inequality in (2) shows

```math
 n \le 6^k \left(\prod_{i,x} D_{i,x}\right)^{-1/(3n)}.
```

In a sequence of counterexamples to the zero limit with $`n`$ at least a fixed positive fraction of $`R_k(K_3)`$, the geometric mean of these local quantities would have to be $`O((\log k)^9/k^{3/2})`$. This follows by substituting the triangle lower bound into the last display.

## 2. The matrix estimate

Use $`D`$ for the diagonal matrix with entries $`D_x`$. Let $`M`$ be any real positive semidefinite matrix with diagonal one and $`M_{xz}=0`$ for distinct nonadjacent vertices in $`G`$. We claim in the positive semidefinite order that

```math
 M\preceq q D^{-1/m}.
 \tag{3}
```

Let $`P_y`$ project onto the coordinates in $`B_a(y)`$. The compression of $`M`$ to $`B_\ell(y)`$ has norm at most $`q`$. To see this, realize $`M`$ as the Gram matrix of unit vectors. Each of the $`q`$ independent parts gives an orthonormal family, so the sum of the rank-one projections is at most $`q I`$. It has the same nonzero spectrum as the compressed Gram matrix.

In the expansion of $`P_y M^m P_y`$ all nonzero walks have both ends in $`B_a(y)`$ and length $`2r+1`$, allowing stays. Each intermediate vertex is within $`r`$ steps of one of the ends. Thus we may replace $`M`$ throughout this product by its compression to $`B_\ell(y)`$ and obtain

```math
 \|P_y M^m P_y\|\le q^m.
```

The two-centre block $`P_y M^m P_z`$ has norm at most $`q^m`$ as well, by factoring it through $`M^{m/2}`$. It is zero unless $`z\in B_{2\ell+1}(y)`$ since $`2a+m=2\ell+1`$.

Define $`L`$ from the direct sum of the coordinate spaces to the original space by its blocks $`L_y=\sqrt{\gamma_y}M^{m/2}P_y`$. The norm of $`L^*L`$ is bounded by $`q^m`$ times the norm of the symmetric nonnegative matrix

```math
 K_{yz}=\sqrt{\gamma_y\gamma_z}\,\mathbf 1_{z\in B_{2\ell+1}(y)}.
```

Indeed, bound each block pairing using the two norms of the corresponding input vectors. The positive vector $`s_y=w_y/\sqrt{\gamma_y}`$ satisfies $`Ks=s`$ by the definition of $`\gamma_y`$. Diagonal similarity to a row-stochastic matrix gives $`\|K\|=1`$.

Since $`D=\sum_y\gamma_yP_y`$, this proves

```math
 M^{m/2} D M^{m/2}=LL^*\preceq q^m I.
```

Interchanging the two factors in the squared norm gives $`D^{1/2}M^mD^{1/2}\preceq q^m I`$, or $`M^m\preceq q^m D^{-1}`$. Taking the order-preserving $`m`$-th root proves (3). For completeness, for $`0<s<1`$ the scalar $`t^s`$ is a positive multiple of

```math
 \int_0^\infty u^{s-1}\frac{t}{u+t}\,du
```

by rescaling. The matrix integrand uses $`I-u(uI+T)^{-1}`$, increasing in the positive semidefinite order by order reversal of inversion. The spectral theorem gives the root assertion also for singular matrices. When $`m=1`$ no root argument is needed.

## 3. Simultaneous use of the colour graphs

Here is the short semidefinite duality argument. Write $`H=qD^{-1/m}`$ and let $`J`$ have all entries one. We show that there is a real matrix $`A`$ such that

```math
 A\succeq J,\qquad A_{xx}=H_{xx},\qquad
 A_{xz}=0\quad\text{for }xz\in E(G).
```

For any positive semidefinite $`Y`$ supported on the diagonal and edges, normalize its nonzero diagonal entries to one by a diagonal congruence. Zero diagonal entries already have zero rows and columns and may be filled in with independent unit vectors at the normalization stage. We obtain $`Y=RMR`$ with $`R_{xx}=\sqrt{Y_{xx}}`$. Thus (3) yields

```math
 \langle J,Y\rangle
 =\mathbf 1^{\mathsf T} R M R \mathbf 1
 \le\sum_x H_{xx} Y_{xx}=\langle H,Y\rangle .
```

The inner product here is the entrywise sum of products. Project the positive semidefinite cone onto the diagonal and edge coordinates, zeroing the other entries. Its image is closed because bounded diagonals give bounded entries in every positive semidefinite completion. If the projection of $`H-J`$ were outside this closed convex cone, separation would give a symmetric $`Y`$ supported on those coordinates, nonnegative against the whole positive semidefinite cone but negative against $`H-J`$. Testing on rank-one matrices makes $`Y`$ positive semidefinite, a contradiction. A positive semidefinite completion plus $`J`$ gives $`A`$.

Use this construction in each colour. The entrywise product of the $`A_i`$ dominates $`J`$ in the positive semidefinite order. Indeed, expand each factor as $`J+(A_i-J)`$ and use tensor products of Gram vectors for each term. The product is diagonal since every pair of distinct vertices has a colour. Its diagonal is $`h_x=\prod_i q_i D_{i,x}^{-1/m_i}`$. Testing the domination on the vector with entries $`1/h_x`$ gives $`\sum_x 1/h_x\le1`$, as required.

## 4. Reach and limits

The estimate using radii one and five can be much stronger than (1). In the colouring of the binary strings of length $`k`$ by their first differing coordinate, each colour graph is a union of balanced complete bipartite graphs. In its component each vertex sees at least half the vertices in one step. In contrast, the last colour has degree one out of $`2^k-1`$ possible neighbours.

There is a specific obstacle to an induction using this estimate. If we delete one colour and record the lost pairs by zeros of a Gram matrix, the remaining pairs need no longer form a complete graph. In Section 3 the product then need not be diagonal. The scalar degree estimates alone do not justify applying the complete-graph conclusion at the next step. I do not obtain the required lower bound on the geometric mean for general near-extremal colourings.

**Attribution and checks, 12 December 2026.** The matrix method uses the Lovász theta framework. The cited Theorem 3 of Balla, Letzter and Sudakov controls the theta number of the complement by order $`O_\ell(n^{1/(2\ell+1)})`$. The new step here uses two balls and the weights $`\gamma_y`$ to replace the dependence on the order by the local degree expression, with a smaller power of the matrix. The case $`a=0`$ with uniform global denominators recovers a bound of their order. The [five-cycle estimate without degree hypotheses](five.md) uses a different argument.

I checked the support radius, the diagonal similarity, the order of multiplication in taking the root, the cone closure and the treatment of zero diagonals. A bounded follow-up to the [earlier source search](audit.md) included minimum degree, vector chromatic number, Lovász theta, odd girth, balanced colourings, fractional domination and the Ramsey comparison. I checked the two branch catalogues, issue and PR histories, the cited papers, the problem pages, DataCite, Hexagon, Palomar, the OpenAI index, the Omega problem tree, Principia, Marshall, and related code searches. The OpenAlex and Semantic Scholar citing lists were rate-limited. I found no earlier proof of this local inequality. This is an author-checked research note, without independent review or formal verification.
