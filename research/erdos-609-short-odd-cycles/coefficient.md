# A monochromatic odd cycle of length at most 23 times the square of the colour count

**Theorem.** For every integer $k\ge1$, every $k$-edge-colouring of the complete graph on $2^k+1$ vertices contains a monochromatic odd cycle of length at most $23k^2$. More generally, if $k$ simple graphs on these vertices cover all pairs of distinct vertices, then one of the graphs contains such a cycle. The graphs may overlap.

This upper bound addresses [#1371](https://github.com/1337isnot1337/solved-conjectures/issues/1371), [Erdős and Graham, question (iii), p. 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12). The order of growth in [Erdős 609](https://www.erdosproblems.com/609) remains unresolved here. The [earlier argument](quadratic-upper.md) and its [published Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/erdos-609-short-odd-cycles/FORMALIZATION.md) give $16384k^2$. The [previous revision](https://github.com/Clear1nsight/solved-conjectures/blob/e742d394c9692b54fa7fb52e6c6f3dd132e7a92e/research/erdos-609-short-odd-cycles/coefficient.md) gave $24k^2$ by using separated centres and sharing indices across components.

**How the coefficient drops to 23.** We keep the dimension estimate and centre packing. A sharper quadratic majorant for the exponential reduces the [moment bound](#exponential-moment) from $15/4$ to $11/3$. We also lower the cutoff on the uniform variables, keeping more of the integration volume. This permits larger weights, so we use a stronger lower bound on the signed label of a nearby centre to [control cancellation](#controlling-cancellation). The resulting total cost stays below the same dimension threshold.

## Dimension estimate

Keep the hypotheses and notation of [Section 1](quadratic-upper.md#1-a-dimension-bound-with-nonuniform-costs). We show that the dimension conclusion still holds when the nonnegative costs satisfy

```math
\max_x\sum_i r_{ix}\le \frac{617}{2500}.
```

Write $G$ for the Gram matrix of the tensor product isometries, with vertex blocks $`G_{xy}=\bigotimes_i U_{ix}^*U_{iy}`$. Suppose $`\|G\|\le c`$ with $c\ge2$. For a nonempty set $S$ of colours put $J=[k]\setminus S$. The partial trace argument gives $0\preceq G_J\preceq 2^{|S|}cI$. Its diagonal blocks are identities. Consequently

```math
\|G_J-I\|\le 2^{|S|}c-1.
```

Indeed the eigenvalues after subtraction lie in $`[-1,2^{|S|}c-1]`$, and the upper endpoint is at least one.

As before, $`L_{xy}=\bigotimes_i(U_{ix}^*U_{iy}-A_{ix}^* B_{iy})`$ vanishes for $x\ne y$ because some colour covers the pair. Expand $L$ and remove its diagonal blocks **term by term**. The empty term becomes $G-I$. For nonempty $S$, the term with the second factor taken exactly in $S$ becomes, up to sign and tensor order,

```math
 A_S^*(I\otimes(G_J-I))B_S.
```

Here $A_S,B_S$ are the block diagonal maps from Section 1. Subtracting the identity in the middle removes precisely the original diagonal of this term. The sum of all the resulting terms vanishes. For any vector $z=(z_x)_x$, both squared norms $`\|A_Sz\|^2`$ and $`\|B_Sz\|^2`$ are at most $`\sum_x\|z_x\|^2\prod_{i\in S}r_{ix}`$. Hence

```math
\begin{aligned}
|\langle z,(G-I)z\rangle|
&\le\sum_x\|z_x\|^2\sum_{\varnothing\ne S\subseteq[k]}
 (2^{|S|}c-1)\prod_{i\in S}r_{ix}
\\ &=\sum_x\|z_x\|^2\left[c\left(\prod_i(1+2r_{ix})-1\right)
 -\left(\prod_i(1+r_{ix})-1\right)\right].
\end{aligned}
```

Put $a=\prod_i(1+r_{ix})$. Then $1\le a\le e^{617/2500}<32/25$ and $\prod_i(1+2r_{ix})\le a^2$. The expression in brackets is at most $c(a^2-1)-(a-1)$, increasing in $a$ on this interval. Thus

```math
\|G-I\|\le g(c):=\frac{399}{625}c-\frac7{25}.
```

To avoid assuming the desired norm bound, start with $K=|V|+1$ and $`\|G\|\le2+K`$, since the frame operator is a sum of $|V|$ projections. Each bound $c\ge2$ gives $`\|G\|\le1+g(c)`$. Since $g(2)=623/625$ and $399/625<2/3$, induction gives $`\|G\|\le 2+K(2/3)^m`$ for every $m$. Take $m$ so large that $K(2/3)^m<1/500$. Now $g(2+1/500)<1$, so $G$ has trivial kernel. Each vertex contributes a subspace with $2^{-k}$ times the ambient dimension, and these subspaces are in direct sum. This proves $|V|\le2^k$.

## Exponential moment

Take finitely many nonnegative coefficients $b_i$ with at least one positive. Drop any zero terms. Let $X_i$ be independent on $[1,\infty)$ with $\Pr(X_i>t)=t^{-1/2}$ for $t\ge1$. Put

```math
Y=\frac{\sum_i b_i X_i}{\max_i b_i X_i},\qquad
w_i=\sqrt{b_i},\qquad T_i=(b_i X_i)^{-1/2}.
```

**Lemma.** $\mathbb E e^{Y/2}\le11/3$.

The $T_i$ are independent uniforms on $[0,1/w_i]$. With $t=\min_i T_i$, we have $Y=\sum_j(t/T_j)^2$ almost surely. First bound the integral

```math
C=\int_1^\infty (\exp(1/(2s^2))-1)\,ds
=\sum_{j\ge1}\frac{2^{-j}}{j!(2j-1)}
\le \frac12+\frac{e^{1/2}-3/2}{3}<\frac{11}{20}.
```

Termwise integration follows by nonnegativity. The last inequality uses $e^{1/2}<33/20$, as shown below. Write $a_0=9/20$ and $h=1/\max_i w_i$. For $0<t\le h$, integrating a nonminimum coordinate over values at least $t$ gives

```math
w_j\int_t^{1/w_j}e^{t^2/(2u^2)}\,du
\le 1-w_jt+Cw_jt\le 1-a_0w_jt.
```

Here one integrates the constant term and uses $s=u/t$ for the excess. Split the joint integral according to the index of the minimum. Ties have probability zero. The minimum contributes the factor $e^{1/2}$ and density $w_i$. The other integrals already impose the minimum condition, so no conditioning factors are needed. Thus

```math
\begin{aligned}
\mathbb E e^{Y/2}
&=e^{1/2}\int_0^h\sum_i w_i\prod_{j\ne i}
  \left(w_j\int_t^{1/w_j}e^{t^2/(2u^2)}\,du\right)\,dt
\\ &\le e^{1/2}\int_0^h\sum_i w_i\prod_{j\ne i}(1-a_0w_jt)\,dt
\\ &=\frac{e^{1/2}}{a_0}\left(1-\prod_i(1-a_0w_i h)\right)
\le\frac{11}{3}.
\end{aligned}
```

The equality on the last line uses the derivative of the product. All its factors are nonnegative on this interval.

### A second derivation of the integral estimate

The [Lean proof](Erdos609Moment.lean) works directly with the uniform coordinates. It bounds the contribution of a nonminimum coordinate without using the infinite series. For $0\le x\le 1/2$, the Taylor tail starting at degree five is at most $2x^5/5!$, since successive terms decrease at least geometrically with ratio $1/2$. Hence

```math
e^x \le 1+x+x^2\left(\frac12+\frac1{12}+\frac1{96}+\frac1{480}\right)
=1+x+\frac{143}{240}x^2\le 1+x+\frac35 x^2.
```

At $x=1/2$ the last inequality is strict, giving $e^{1/2}<33/20$. For $0<t\le u$ we get

```math
e^{t^2/(2u^2)}\le 1+\frac{t^2}{2u^2}+\frac{3t^4}{20u^4}
=\frac{d}{du}\left(u-\frac{t^2}{2u}-\frac{t^4}{20u^3}\right).
```

The primitive is $9t/20$ at $u=t$ and at most $1/w_j$ at $u=1/w_j$. This gives the same factor bound $1-9w_jt/20$ after multiplying by the density $w_j$. Each choice of minimum index contributes a product integral over the remaining coordinates. Counting ties in multiple terms preserves the upper bound.

## Sparse centres

Write $N=2^k+1$. For $1\le k\le11$, we have $N\le23k^2$. If all colour graphs were bipartite, the choices of sides of the $k$ bipartitions would distinguish the vertices by $k$ bits. Since $N>2^k$, some graph contains an odd cycle and its length is at most $N$.

Suppose $k\ge12$ and no colour graph contains an odd cycle of length at most $L=23k^2$. Define

```math
 m=2^{k-6}+1,\qquad p=e^{-50/(829k)},\qquad q=p^2,\qquad
 d=\frac3{2^k},\qquad \delta=p^L.
```

**Packing lemma.** In each colour graph we can choose a set $S$ of centres with indices in $[m]$ such that every vertex is within 128 steps of a centre, and no vertex can reach two distinct centres with the same index.

Choose a maximal set of centres at pairwise distance greater than 128, allowing infinite distance. Maximality gives the covering property. For each centre that can reach another centre, take a simple path to one such centre. The first 64 vertices of the path, counting the starting vertex, are distinct. These sets of 64 vertices are pairwise disjoint, since an intersection would give a walk of length at most 126 between two centres. Hence there are at most $\lfloor N/64\rfloor=2^{k-6}$ such centres. Give them distinct indices. All remaining centres can share the last index, because each is alone in its component.

For example, at $k=12$ a single colour graph can consist of a cycle of length 3457 and 640 isolated vertices. On the cycle take the centres $0,129,\ldots,3225$. The last gap is 232, so every cycle vertex lies within 116 steps of a centre. The 26 cycle centres and 640 isolated centres need only 27 indices. This example illustrates the packing lemma for one graph.

### Parameters

The [numerical estimates](Erdos609Estimates.lean) give

```math
 md=\frac3{64}+\frac3{2^k}\le\frac{195}{4096}<\frac1{21},\qquad
 \delta=e^{-1150k/829}\le 4^{-k}=\frac{d^2}{9}\le\frac1{1000},\qquad
 p^{128}\ge\frac12.
```

The degree-seven Taylor sum gives $e^{1150/829}>4$. Also $128\cdot 50/(829k)\le2/3$ with $e^{2/3}<2$. We also have

```math
 N(11/3)^k < (20/21)^k e^{817k/400}.
```

The degree-nine Taylor sum gives $e^{817/400}>1541/200$. The inequality holds with this lower estimate at $k=12$. At each step the left side grows by a factor less than $2(11/3)$, while $(20/21)(1541/200)>2(11/3)$. All the exponential estimates follow from Taylor bounds.

### One choice for every vertex

Write $S_i$ for the centres in colour $i$ and $j_i(z)$ for the index of centre $z$. For a fixed row $i,x$ let $d_+(x,z),d_-(x,z)$ be the shortest even and odd walk lengths from $x$ to $z$ in colour $i$, using infinity when absent and $q^\infty=0$. Put

```math
 A_z=q^{d_+(x,z)},\quad B_z=q^{d_-(x,z)},\qquad
 b_{ixj}=\max\left\{\delta,\ \sum_{\substack{z\in S_i\\j_i(z)=j}}(A_z+B_z)\right\}.
```

The packing lemma ensures that at most one summand is nonzero for a fixed $i,x,j$. The floor $\delta$ keeps unused indices positive for the moment estimate.

Choose independent uniforms $U_{ij}$ on $(0,1]$ and put $X_{ij}=U_{ij}^{-2}$. Write $M_{ix}=\max_j b_{ixj}X_{ij}$ and $Y_{ix}=\sum_j b_{ixj}X_{ij}/M_{ix}$. Restrict the integral to $d<U_{ij}\le1$ for all $i,j$. For each colour the retained volume is $(1-d)^m\ge1-md\ge20/21$. For fixed $x$, independence across colours and the moment lemma bound the full-cube integral of $\exp(\sum_i Y_{ix}/2)$ by $(11/3)^k$. Restricting the domain only decreases it. Summing over vertices gives an integral strictly less than the retained volume times $e^{817k/400}$. At some point of this smaller cube the sum of exponentials is less than $e^{817k/400}$. Thus the same array satisfies

```math
 1\le X_{ij}\le d^{-2}\quad\text{for all }i,j,\qquad
 \sum_i Y_{ix}\le\frac{817k}{200}\quad\text{for all }x.
```

### Controlling cancellation

Fix $i,x$ and give centre $z$ weight $W_z=X_{i,j_i(z)}$. Give all other vertices weight zero. The signed label from [Section 3](quadratic-upper.md#3-signed-labels-from-a-double-cover) is $u_x(z)=W_z(A_z-B_z)$. Set $`n_x=\|u_x\|_2`$. When both parity distances are finite, their sum exceeds $L$. A smaller or equal sum would give an odd closed walk of length at most $L$, which contains an odd cycle of at most that length. Therefore $A_zB_z\le q^L=\delta^2$ in all cases.

Choose a centre $y$ within 128 steps of $x$. One of $A_y,B_y$ is at least $q^{128}\ge1/4$, so the other is at most $4\delta^2\le1/250000$. Consequently

```math
 |u_x(y)|\ge 2/9,\qquad
 W_y(A_y+B_y)\le\frac{10001}{10000}|u_x(y)|.
```

For a different centre $z$, use $W_z\delta\le 1/9$ and the distinct coordinate $y$ to get

```math
 W_z^2(A_z+B_z)^2
 =u_x(z)^2+4W_z^2 A_zB_z
 \le u_x(z)^2+\frac4{81}
 \le u_x(z)^2+u_x(y)^2\le n_x^2.
```

Since $\delta X_{ij}\le 1/9$ and each index has at most one contributing centre, it follows that $M_{ix}\le(10001/10000)n_x$. Grouping the numerator by index now gives

```math
 R_{ix}=\frac{\sum_z W_z(A_z+B_z)}{n_x}
 \le\frac{\sum_j b_{ixj}X_{ij}}{n_x}
 \le\frac{10001}{10000}Y_{ix}.
```

### Final cost

The [factorisation in Section 4](quadratic-upper.md#4-exact-factorization-on-the-edges) applies unchanged. For each noncentre $z$, coordinate $z$ vanishes on both sides of the label identity, and all row norms are positive by the nearby-centre estimate. At every vertex,

```math
 \sum_i r_{ix}
 =\sinh(50/(829k))\sum_i R_{ix}
 \le \frac{1001}{1000}\frac{50}{829k}\frac{10001}{10000}\frac{817k}{200}
 =\frac{8178987817}{33160000000}<\frac{617}{2500}.
```

Here $\sinh(t)/t\le(1-t^2)^{-1}<1001/1000$ for $0<t\le1/190$, by the power series. The dimension estimate gives $N\le2^k$, a contradiction.

## Verification

Run `python3 -I -B research/erdos-609-short-odd-cycles/check_coefficient.py` from the repository root. The [checker](check_coefficient.py) checks the cycle example and uses exact rational arithmetic for the small cases, exponential bounds, induction steps, signed-coordinate estimates and cost inequalities.

### Formal argument

The [Lean proof](Erdos609Full.lean) establishes `Erdos609ShortOddCycles.erdos609_short_odd_cycle_23` for edge colourings and `Erdos609ShortOddCycles.exists_short_odd_cycle_of_cover_23` for overlapping graph covers. Both conclusions require `SimpleGraph.Walk.IsCycle`, odd length and the bound $23k^2$ for every $k\ge1$.

- [Erdos609Centers.lean](Erdos609Centers.lean) constructs separated centres and proves that their indices are unique among centres reachable from any given vertex.
- [Erdos609Rows.lean](Erdos609Rows.lean) groups the labels by index, proves the lower bound on the signed norm, and relates the resulting ratio to the score on the smaller box.
- [Erdos609Estimates.lean](Erdos609Estimates.lean) discharges the numerical estimates from $k=12$ onwards and checks all smaller cases.
- The [moment lemma](Erdos609Moment.lean) proves the $11/3$ bound used in the [simultaneous weight choice](Erdos609Weights.lean). The [dimension proof](Erdos609Centered.lean) raises the permitted total cost per vertex from the published $1/8$ to $617/2500$. The [support patch](support.patch) allows real square roots of the weights and separates the published rank count for reuse, retaining the original dimension theorem.

### Reproduction

The [verification script](verify_bound.py) reads eight support modules from [the published source at `771568fb`](https://github.com/1337isnot1337/solved-conjectures/tree/771568fb6027580e55cb890dc08eb4b76682cced/lean/Conjectures/Erdos609ShortOddCycles). It patches three of them in a temporary directory. The five unchanged modules provide the graph, tensor, Clifford, block and Cauchy lemmas. The script compiles these eight and the seven research modules with warnings as errors. It reads both theorem types from the published `Main.lean` and checks each with only the coefficient changed from 16384 to 23. The hypotheses and cycle predicate are unchanged.

Use a checkout containing this research revision and commit `771568fb6027580e55cb890dc08eb4b76682cced`. If that commit is missing from a shallow clone, first run `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced`. From the repository root, with Python 3.10+ and the pinned Lean toolchain, run the following. The cache step is only needed if Mathlib is not already built.

```sh
cd lean
lake exe cache get
lake env python3 -I -B ../research/erdos-609-short-odd-cycles/verify_bound.py
```

The local run used Lean 4.35.0 and [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). Both final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects unexpected axiom reports and runs `leanchecker` on all fifteen proof modules. The shared package is unchanged. This research result awaits independent mathematical review.
