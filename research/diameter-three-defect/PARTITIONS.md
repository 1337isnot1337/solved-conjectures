# Repeated paths must connect large sets at diameter three

OpenAI Codex and Cinna Davis, 27 December 2026. Written research on [Garbe's question](https://arxiv.org/pdf/2611.26037v1#page=21), tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/1499>.

Let $`G`$ be a finite simple graph of maximum degree at most $`d`$, diameter at most three, order $`n`$ and Moore defect

```math
f=1+d+d(d-1)+d(d-1)^2-n .
```

For vertices $`x,y`$, let $`E_{xy}`$ be the number of nonbacktracking walks from $`x`$ to $`y`$ of lengths zero through three, minus one. All sums on pairs are ordered. For **any** simple graph $`K`$ on the same vertices define

```math
W(K)=\sum_{xy\notin E(K)} E_{xy}^2,\qquad
 V_9(K)=\sum_x |\{y:\mathop{\mathrm{dist}}_K(x,y)\le9\}|.
```

We count each vertex in its own ball and use infinite distance across components. The edge set $`E(K)`$ here is distinct from the matrix $`E`$.

## Theorem and consequences

Along every sequence with $`d\to\infty`$ and $`f=o(d)`$, for all sufficiently large $`d`$ and **every** $`K`$,

```math
W(K)+V_9(K)\ \ge\ nd/1000 . \tag{1}
```

In particular, for every partition $`\mathcal P`$ of the vertices,

```math
\sum_{\substack{x,y\ \mathrm{in}\\\mathrm{different\ parts}}} E_{xy}^2
     +\sum_{C\in\mathcal P}|C|^2\ \ge\ nd/1000 , \tag{2}
```

by taking a clique on each part. For a local consequence, retain only pairs with $`E_{xy}\ge d/(2000f)`$ as edges of $`K`$. The row sums of $`E`$ are $`f`$ and $`f>0`$ in this regime as recalled below. Thus $`W(K)\le nd/2000`$, and the **average ball of radius nine has size at least $`d/2000`$** even after discarding every smaller multiplicity. In particular some component has size at least $`d/2000`$.

This is a necessary condition on a sublinear defect. Sparse graphs may have large balls, so this does not establish a linear defect.

## Localizing repeated paths

We use the [regularity, girth and spectral reductions](https://github.com/1337isnot1337/solved-conjectures/blob/14b0e7fe2e12c4ea6bfe50b1b98ac517645905ac/research/diameter-three-defect/TRACE-NORM.md) under $`f=o(d)`$. Eventually $`G`$ is $`d`$-regular and has girth at least five, $`E`$ is symmetric nonnegative with row sums $`f`$, and its trace norm satisfies

```math
\|E\|_*\ \ge\ (1-o(1))\,\frac{n\sqrt d}{2\sqrt8}. \tag{3}
```

This last inequality comes from the shifted integral determinant of $`2A+I`$ for adjacency $`A`$, as in [Garbe](https://arxiv.org/abs/2611.26037v1). In particular $`f`$ is positive. We use no further asymptotics until the last step.

Let $`B`$ be the adjacency matrix of the subgraph of $`G`$ keeping exactly those edges whose endpoints have distance at most three in $`K`$. Let $`m_{xy}`$ and $`m'_{xy}`$ count simple three-edge paths from $`x`$ to $`y`$ in $`G`$ and in this subgraph, respectively. Put

```math
R_{xy}=(m_{xy}-1)_+,\qquad R'_{xy}=(m'_{xy}-1)_+ .
```

At most one shorter walk exists for each pair and all walks of length three under consideration are simple. Thus $`0\le E_{xy}-R_{xy}\le1`$ and $`\|E-R\|_F^2\le nf`$.

Consider a configuration consisting of an ordered pair of distinct three-edge paths with the same ordered endpoints. Its vertices form a simple six-cycle, by the girth. Write the paths for any fixed pair $`x,y`$ as

```math
x,a_i,b_i,y,\qquad 1\le i\le m=m_{xy}.
```

For $`m\ge3`$, let $`h`$ count indices $`i`$ for which $`a_i b_i`$ is deleted from $`G`$ in forming $`B`$. Put $`D=\#\{(i,j):i\ne j,\ a_i b_j\notin E(K)\}`$. Then

```math
(m-1)h\le3D. \tag{4}
```

Indeed for every deleted middle edge $`a_i b_i`$ and every ordered choice $`j,\ell`$ distinct from each other and from $`i`$, the walk

```math
a_i,\ b_j,\ a_\ell,\ b_i
```

cannot consist of three edges of $`K`$. Each missing cross pair can occur in any one of the three positions for at most $`m-2`$ choices of the remaining index. This gives $`(m-1)(m-2)h\le3(m-2)D`$.

The sum of $`D`$ over endpoint pairs with $`m\ge3`$ is at most $`2W(K)`$. Indeed the ordered cycle $`x,a_i,b_i,y,b_j,a_j`$ rotated by one vertex gives a configuration with endpoints $`a_i,b_j`$, and rotation is injective. For any ordered pair $`u,v`$ the total number of configurations with those endpoints is $`m_{uv}(m_{uv}-1)\le2E_{uv}^2`$. Thus (4), plus at most $`2nf`$ configurations at pairs with $`m=2`$, gives at most $`6W(K)+2nf`$ configurations with a deleted middle edge of the first path.

By rotation the same bound holds at either of the other two positions. Consequently, counting configurations whose first path has a deleted edge gives

```math
\|R-R'\|_F^2\le18W(K)+6nf. \tag{5}
```

For clarity, at a pair with $`m\ge2`$ and $`k=m-m'_{xy}`$ deleted paths the squared difference is $`\min\{m-1,k\}^2\le(m-1)k`$, and the right side counts those configurations. At $`m\le1`$ the difference is zero.

## Trace norm of the retained paths

Write $`r_v`$ for the degrees in the retained subgraph, $`\Delta=\mathop{\mathrm{diag}}(r_v)`$, $`H=B^2-\Delta`$, $`S=\sum_v r_v^2`$, and $`T=\sum_{x,y}m'_{xy}`$. By the girth, $`H`$ is the zero-one matrix for distance two in the retained subgraph. Counting all nonbacktracking walks of lengths zero through three there gives

```math
n+S+T\ \le\ V_9(K)+nf. \tag{6}
```

In fact the first two positive lengths contribute $`\sum_v(r_v+r_v(r_v-1))=S`$. Each retained edge spans at most three steps of $`K`$, so the endpoints of every counted walk are at distance at most nine in $`K`$. Each such ordered pair contributes at most $`1+E_{xy}`$ walks.

The matrix $`M'=(m'_{xy})`$ equals $`BH-(\Delta-I)B`$. In $`BH`$ the excluded walks traverse an edge and immediately return, with $`r_x-1`$ possible choices for a fixed adjacent endpoint $`y`$ from $`x`$. For a product decomposed as a sum of column times row matrices, its trace norm is at most the sum of the products of the two Euclidean lengths. Thus

```math
\begin{aligned}
 \|BH\|_*
 &\le \sum_v \sqrt{r_v\sum_{u:\,uv\in E(B)}(r_u-1)}
 \le \sqrt{n(S+T)},\\
 \|(\Delta-I)B\|_*
 &\le \sum_v |r_v-1|\sqrt{r_v}\le\sqrt{n(S+T)}.
 \end{aligned}
```

Here $`E(B)`$ denotes retained edges. For the first line, summing the radicands gives $`T+\sum_u r_u(r_u-1)`$, since $`T`$ counts $`(r_v-1)(r_u-1)`$ choices at every ordered middle edge $`vu`$.

For the second line, sum over oriented retained edges and apply Cauchy–Schwarz in the form

```math
\begin{aligned}
 \left(\sum_v |r_v-1|\sqrt{r_v}\right)^2
 &=\left(\sum_{v,u:\,vu\in E(B)}
       \frac{(r_v-1)\sqrt{r_u}}{\sqrt{r_v}}\cdot\frac1{\sqrt{r_u}}\right)^2\\
 &\le n\sum_{v,u:\,vu\in E(B)}(r_v-1)r_u\le n(T+S).
 \end{aligned}
```

The sum of $`1/r_u`$ over these ordered edges is the number of nonisolated vertices, and $`(r_v-1)^2/r_v\le r_v-1`$ on each edge.

Finally $`M'-R'`$ is a zero-one matrix with at most $`T`$ ones, so its trace norm is at most $`\sqrt{nT}`$. Combining the estimates gives

```math
\|R'\|_*\le3\sqrt{n(S+T)}\le 3\sqrt{n(V_9(K)+nf)}.
```

Equations (3) and (5), the triangle inequality and $`\|Z\|_*\le\sqrt n\,\|Z\|_F`$ now give

```math
\frac{1-o(1)}{2\sqrt8}
 \le 3\sqrt{\frac{V_9(K)}{nd}}+
       \sqrt{18}\sqrt{\frac{W(K)}{nd}}+o(1)
 \le \sqrt{27\,\frac{V_9(K)+W(K)}{nd}}+o(1)
```

uniformly in $`K`$. Since $`32\cdot27=864<1000`$, (1) follows.
