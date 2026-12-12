# A quadratic bound for a shortest monochromatic odd cycle

**Theorem.** For each integer $`k\ge1`$, every colouring of the edges of the complete graph on $`2^k+1`$ vertices in $`k`$ colours contains a monochromatic odd cycle of length at most $`16384 k^2`$.

This is an upper estimate in [Erdős and Graham's question (iii), p. 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12). The order of the extremal function remains open. All logarithms are natural.

## Outline

In each colour give each vertex a subspace of exactly half the ambient dimension. Take tensor products across colours. If the resulting subspaces are in direct sum, the number of vertices cannot exceed $`2^k`$.

A large odd girth allows us to make subspaces for adjacent vertices almost orthogonal. Bounding their individual overlaps would lose an exponential factor in passing to the norm of the whole Gram matrix. We instead factor the overlaps on the edges of each colour. Such a factorization can have large errors on some vertices in one colour. What matters is the **sum** of the costs at each vertex over all colours.

We first give the linear algebra argument independently of the graph construction. Throughout, real Hilbert spaces suffice, and all operator norms are Euclidean.

## 1. A dimension bound with nonuniform costs

Let $`V`$ be a nonempty finite set, with every distinct pair covered by at least one of $`k`$ simple graphs on $`V`$. For each graph $`i`$ let $`H_i`$ be a finite-dimensional space of positive even dimension. For each $`x\in V`$ let $`U_{ix}:D_{ix}\to H_i`$ be an isometry from a space of half that dimension.

Suppose there are maps $`A_{ix},B_{ix}:D_{ix}\to K_i`$ to an auxiliary space, with

```math
 A_{ix}^* B_{iy}=U_{ix}^*U_{iy}
 \quad\text{if }xy\text{ is an edge of graph }i,
 \qquad
 \max(\|A_{ix}\|^2,\|B_{ix}\|^2)\le r_{ix}.
```

Require the equality in both orientations. The maps need only obey the norm bounds on other pairs. We claim that

```math
 \max_{x\in V}\sum_{i=1}^k r_{ix}\le 1/8
 \quad\Longrightarrow\quad |V|\le 2^k.
```

**Proof.** For $`J\subseteq [k]`$, put $`U_{Jx}=\bigotimes_{i\in J} U_{ix}`$ and let $`F_J`$ sum these isometries on the direct sum of their domains over $`x`$. Thus the Gram matrix $`G_J=F_J^*F_J`$ has blocks $`U_{Jx}^* U_{Jy}`$. Empty tensor products are scalars. Write $`G=G_{[k]}`$. For $`S=[k]\setminus J`$ we have

```math
 \|G_J\|\le 2^{|S|}\|G\|.
```

Indeed, $`F_{[k]}F_{[k]}^*`$ is the sum over $`x`$ of the tensor products of the projections $`U_{ix}U_{ix}^*`$. The normalized partial trace over the factors in $`S`$ takes this sum to $`2^{-|S|} F_JF_J^*`$, since each removed projection has normalized trace one half. The partial trace in this convention averages compressions against the members of an orthonormal basis of the removed space. It cannot increase the norm. Finally $`\|F^*F\|=\|FF^*\|`$ for every such map.

Consider a block matrix on the same space as $`G`$ given by

```math
 L_{xy}=\bigotimes_{i=1}^k
 (U_{ix}^*U_{iy}-A_{ix}^* B_{iy}).
```

This is block diagonal by the edge condition. Each diagonal factor is the identity minus an operator of norm at most $`r_{ix}`$. By tensoring the upper and lower bounds on singular values, we have for every vector $`z`$

```math
 \tfrac78\|z\|\le\|Lz\|\le e^{1/8}\|z\|\le\tfrac87\|z\|.
```

Here $`\prod_i (1-r_{ix})\ge 1-\sum_i r_{ix}`$. Neither symmetry nor positive semidefiniteness of $`L`$ is needed.

In the expansion of $`L`$, the empty term is $`G`$. For nonempty $`S`$, take the second term in exactly those factors. Up to sign and tensor reorderings the resulting matrix is

```math
 A_S^*(I\otimes G_{[k]\setminus S})B_S,
 \qquad A_S=\bigoplus_x
 \left(\bigotimes_{i\in S}A_{ix}\right)\otimes I_{D_{[k]\setminus S,x}},
```

where $`D_{J,x}=\bigotimes_{i\in J}D_{ix}`$ and $`B_S`$ is defined in the same way. The middle identity acts on $`\bigotimes_{i\in S} K_i`$. To verify this formula, take its $`x,y`$ block.

For any $`z=(z_x)_x`$ we have

```math
 \begin{aligned}
 \sum_{S\ne\varnothing}2^{|S|}\|A_S z\|^2
 &\le \sum_x\|z_x\|^2\left(\prod_i(1+2r_{ix})-1\right)
 \\ &\le (e^{1/4}-1)\|z\|^2\le \tfrac13\|z\|^2.
 \end{aligned}
```

The same holds for $`B_S`$. Apply the partial trace bound term by term to the bilinear form of $`L-G`$ on arbitrary vectors $`y,z`$, then Cauchy–Schwarz to the sum of $`2^{|S|}\|A_S y\|\|B_S z\|`$. We get

```math
 \|L-G\|\le\tfrac13\|G\|,
 \qquad \|G\|\le\tfrac32\|L\|\le\tfrac{12}7.
```

In particular $`\|L-G\|\le4/7\lt7/8`$, so $`G`$ is invertible. Now $`F_{[k]}`$ is injective, and its domain has dimension $`|V|/2^k`$ times its target dimension. This proves the claim.

## 2. Mass concentrated on a few coordinates

For the construction we will use the following elementary probability estimate. Fix finitely many nonnegative $`b_z`$, at least one positive. Let the $`X_z`$ be independent, supported on $`[1,\infty)`$ with $`\Pr(X_z>t)=t^{-1/2}`$ for $`t\ge1`$. Put

```math
 M=\max_z b_z X_z,\qquad Y=\frac{\sum_z b_z X_z}{M}.
```

We claim that $`\Pr(Y>5u)\le 2e^{-u}`$ for every $`u>0`$, and hence $`\mathbb E e^{Y/10}\le3`$.

Let $`t=(\sum_z\sqrt{b_z}/u)^2`$. Then $`\Pr(M<t)\le e^{-u}`$. This is immediate if some $`b_z\ge t`$, and otherwise follows by multiplying $`1-\sqrt{b_z/t}\le e^{-\sqrt{b_z/t}}`$. On $`M\ge t`$,

```math
 Y\le\sum_z W_z,\qquad W_z=\min(1,b_z X_z/t).
```

The $`W_z`$ are independent and $`\mathbb E W_z\le 2\sqrt{b_z/t}`$ by integrating the tail over $`[0,1]`$. Since $`e^w\le1+(e-1)w`$ on this interval, the exponential moment of their sum is at most $`\exp(2(e-1)u)`$. Markov's inequality at $`5u`$ gives a probability at most $`e^{-u}`$. This proves the tail estimate. Integrating $`\Pr(e^{Y/10}>v)\le 2v^{-2}`$ from one to infinity and adding one gives the moment estimate.

## 3. Signed labels from a double cover

Let $`N=2^k+1`$, $`a=1/(512k)`$ and $`q=e^{-a}`$. Suppose a colouring on $`N`$ vertices has no monochromatic odd cycle of length at most $`16384 k^2`$. Write $`V`$ for the vertex set. In each colour use the bipartite double cover with vertices $`x^+,x^-`$ and edges $`x^+y^-,x^-y^+`$ above each original edge. Suppress the colour index for the moment. Define

```math
 d_\pm(x,z)=d(x^\pm,z^+),\qquad
 b_{xz}=q^{d_+(x,z)}+q^{d_-(x,z)}
```

using zero for $`q^\infty`$. A finite plus distance is even and a finite minus distance is odd. At least one of these two distances exceeds $`8192 k^2`$. Otherwise concatenating the paths and projecting would give an odd closed walk of length at most $`16384 k^2`$, which contains an odd cycle no longer than itself.

Choose weights $`X_{iz}`$ as in Section 2, independent over all colours and centres, using the same weights for every vertex within one colour. Apply Section 2 with coefficients $`b_{xz}`$ in each row to obtain $`M_{ix},Y_{ix}`$. There is a realization in which

```math
 X_{iz}\le N^8\quad\text{for all }i,z,\qquad
 \sum_i Y_{ix}\le 32k\quad\text{for all }x.
```

Indeed the first failure probability is at most $`kN\cdot N^{-4}\le 1/9`$. For the second use the exponential moment for a fixed vertex, independence across colours and a union bound over vertices. This gives $`N3^k e^{-3.2k}\le (9e^{-3.2})^k\lt1/2`$.

Fix such weights and again suppress the colour. Set

```math
 u_x(z)=X_z(q^{d_+(x,z)}-q^{d_-(x,z)}),\qquad
 n_x=\|u_x\|_2,\qquad
 R_x=\frac{\sum_z b_{xz}X_z}{n_x}.
```

At any centre, the smaller of the two weighted summands in $`b_{xz}X_z`$ is at most $`N^8e^{-16k}\lt 1/4`$, since $`N\le3^k`$. At a maximizing centre the absolute difference therefore exceeds $`M_x-1/2`$. As $`M_x\ge1`$ by the centre $`z=x`$, we have $`n_x\ge M_x/2`$. In particular the signed labels are nonzero and

```math
 R_{ix}\le2Y_{ix},\qquad \sum_i R_{ix}\le64k.
```

## 4. Exact factorization on the edges

Index $`V`$ by $`1,\ldots,N`$. On $`H=(\mathbb R^2)^{\otimes N}`$ let $`\Gamma_j`$ be the tensor product with $`Z=\mathrm{diag}(1,-1)`$ before position $`j`$, the two-by-two swap matrix at position $`j`$, and identities afterward. These are traceless symmetric involutions. Distinct ones anticommute since the swap anticommutes with $`Z`$. Therefore

```math
 \Gamma(u)=\sum_z u(z)\Gamma_z,\qquad
 \Gamma(u)^2=\|u\|_2^2 I.
```

For each vertex let $`U_x`$ be the inclusion of the positive eigenspace of $`\Gamma(u_x)`$ into $`H`$. Its dimension is half the dimension of $`H`$, because the two eigenvalues are $`\pm n_x`$ and the trace is zero. We have for all $`x,y`$

```math
 U_x^* \big(\Gamma(u_x)+\Gamma(u_y)\big) U_y
 =(n_x+n_y)U_x^*U_y.
```

Put $`\beta=(1-q)/\sqrt q`$ and $`s(d)=(-1)^{\lfloor d/2\rfloor}`$ for finite $`d`$. The key scalar identity for $`d`$ even and $`e=d\pm1\ge0`$ is

```math
 q^d-q^e=\beta\, s(d)s(e)q^{d/2}q^{e/2}.
```

For $`e=d+1`$ the signs agree and the product on the right is $`(1-q)q^d`$. For $`e=d-1`$ the signs disagree and the product is $`-(1-q)q^{d-1}`$. Define

```math
 f_\pm(x,z)=\sqrt{X_z}\,s(d_\pm(x,z))q^{d_\pm(x,z)/2},
```

setting the value to zero for infinite distance. When $`xy`$ is an edge, $`x^+`$ and $`y^-`$ are adjacent in the cover, so their distances to $`z^+`$ differ by one or are both infinite. The same applies to $`y^+`$ and $`x^-`$. Applying the identity twice gives

```math
 u_x(z)+u_y(z)=\beta\big(
 f_+(x,z) f_-(y,z)+f_-(x,z) f_+(y,z)\big).
```

Finally take $`K=L^2([0,\infty),\bigoplus_{z\in V}(H\oplus H))`$ with Lebesgue measure. For an input $`v`$ in the domain of $`U_x`$ define the two maps by their components at $`t,z`$,

```math
 \begin{aligned}
 (A_x v)(t,z)&=\sqrt{\beta}\,e^{-n_x t}
 (f_+(x,z)\Gamma_z U_xv,\ f_-(x,z)\Gamma_z U_xv),
 \\ (B_x v)(t,z)&=\sqrt{\beta}\,e^{-n_x t}
 (f_-(x,z)U_xv,\ f_+(x,z)U_xv).
 \end{aligned}
```

Only the finite-dimensional span of the images is needed. Since $`\int_0^\infty e^{-(n_x+n_y)t}\,dt=1/(n_x+n_y)`$, the two displayed identities for the labels and the eigenspaces give

```math
 A_x^*B_y=
 \frac{U_x^*(\Gamma(u_x)+\Gamma(u_y))U_y}{n_x+n_y}
 =U_x^*U_y\qquad (xy\text{ an edge}).
```

The norms follow from the isometries and the integral with $`y=x`$,

```math
 \|A_x\|^2=\|B_x\|^2
 =\frac{\beta}{2n_x}\sum_z b_{xz}X_z
 =\frac{\beta}{2}R_x.
```

Now $`\beta=2\sinh(a/2)\le2a`$ since $`0\lt a\le1`$. Restoring colour indices, the costs $`r_{ix}=\beta R_{ix}/2`$ sum to at most $`64ka=1/8`$ at each vertex. Section 1 implies $`N\le2^k`$, the required contradiction.

The proof controls a finite product at the exact binary threshold. It does not assert a bound of two for the limiting Shannon capacity of any fixed odd cycle complement.
