# A spectral restriction on counterexamples to Erdős 567(iii)

Let $`F_q`$ be $`K_{2,q}`$ with an edge added inside the part of size $q$, where $q\ge3$ is fixed. Thus $`F_3=H_5`$ is $`K_4`$ with one edge subdivided once. The [original question](https://doi.org/10.1017/S096354830000078X) asks for a linear bound against every opponent without isolated vertices. Here the opponent is unrestricted but we impose a condition on the red graph. All copies are ordinary subgraphs.

Write $`L(x)=\log(2+x)`$. In an $n$-vertex graph $G$ let $d_u$ be the degree of $u$ and $`c_{uv}=|N(u)\cap N(v)|`$. Define a centered Gram matrix by

```math
 R_{uv}=\frac{c_{uv}-d_ud_v/n}{\sqrt{d_ud_v}}.
```

Put zero rows and columns at isolated vertices. The vectors are the centered adjacency rows divided by the square root of their original degrees.

## Theorem

Fix $K\ge1$. Suppose $G$ is $`F_q`$-free. For a real $`2\le B\le n`$, suppose there is a positive semidefinite matrix $P$ such that

```math
 \mathop{\mathrm{tr}} P\le K\sqrt n\,B^{3/2},
 \qquad
 \sum_{u\ne v}\bigl((P_{uv}-R_{uv})_+\bigr)^2
 \le K\sqrt n\, B^{7/2}.
 \tag{1}
```

Here $`x_+=\max(x,0)`$. Then

```math
 \alpha(G)\gg_{q,K}\sqrt{n/B}\,L(B).
 \tag{2}
```

Moreover, if the complement omits a graph $H$ with $h$ vertices and $m$ edges, then

```math
 n\ll_{q,K} h+\frac{B}{L(B)}W(H),
 \qquad W(H)=\max_{\emptyset\ne U\subseteq V(H)}|U|\,\delta(H[U])\le2m .
 \tag{3}
```

Take $W=0$ for an edgeless opponent. In particular bounded $B$ gives the linear conclusion under (1). The estimates hold for irregular red graphs. Only the **original** matrix needs to satisfy (1).

### Fourth moment example

If $`\mathop{\mathrm{tr}}(R^2)\le Kn`$, take $P=0$ and $`B=\max(2,n^{1/7})`$ for $n\ge2$. The same choice of $B$ works if we first remove nonnegative eigenmodes of $R$ of total eigenvalue at most $`Kn^{5/7}`$ and the remaining squared eigenvalues sum to at most $Kn$. Take the removed part as $P$.

In the regular case of positive degree $d$, write $`d,\lambda_2,\ldots,\lambda_n`$ for the adjacency eigenvalues with one copy of the principal eigenvalue listed first. Then $`\mathop{\mathrm{tr}}(R^2)=d^{-2}\sum_{j=2}^n\lambda_j^4`$. In particular the hypothesis holds for nonprincipal eigenvalues of order at most $`\sqrt d`$. A bounded number of much larger eigenvalues may be removed under the preceding trace budget.

For this choice of $B$, if the complement has no $`K_t`$ with $t\ge2$, or no $m$-edge $H$ with $m\ge1$ and no isolates, respectively, we obtain

```math
 n\ll_{q,K}\left(\frac{t}{L(t)}\right)^{7/3},
 \qquad
 n\ll_{q,K}\left(\frac{m}{L(m)}\right)^{7/6}.
 \tag{4}
```

Indeed (2) gives $`t\gg n^{3/7}L(n)`$ and (3) gives $`m\gg n^{6/7}L(n)`$ since $h\le2m$. Inverting uses monotonicity of $`x^a L(x)`$ for fixed $a>0$. Compare the [unconditional exponents](common-pages.md) of $5/2$ and $5/4$.

## Proof

We use the [local independence estimate](common-pages.md#1-the-local-independence-estimate). Any induced subgraph of $G$ on $s$ vertices with average degree at most $a$ has an independent set of size $`\gg_q sL(a)/(1+a)`$. The same statement holds for a graph of maximum degree at most $a$.

Set $`D=C_q\sqrt{nB}`$ with $`C_q=\sqrt{2q}`$. We will find a graph $A$ induced on at least $n/4$ vertices with maximum degree $d$ such that

```math
 \alpha(A)\gg_{q,K} \sqrt{n/B}\,L(B),
 \qquad
 \frac{\alpha(A)}{1+d}\gg_{q,K} \frac{L(B)}{B}.
 \tag{5}
```

It suffices to consider $n\ge20$. A graph $A$ of this order with $d\le4D$ already works by the local estimate, since $D\ge B$. Delete vertices of current degree below $D$ until none remain. If at least $n/2$ vertices were deleted, the graph they induce has average degree at most $2D$, by counting each edge when its earlier endpoint was deleted. Retain the half with smallest degrees, rounding up, to get the desired graph.

Otherwise start with the remaining graph and delete a vertex $v$ of current **maximum** degree at each of $`\lfloor n/4\rfloor`$ steps. At every step the current graph has at least $n/4$ vertices and all its vertices have original degrees at least $D$. We can stop at once if the current maximum degree $d$ falls below $D$.

### Selecting pages with a load bound

Put $`b=\lceil 200Kq^2 B\rceil`$. At the step for $v$, work in its current neighbourhood $S$ of size $d$. Take any inclusion-maximal subgraph $J_v$ of $G[S]$ on $S$ with maximum degree at most $b$.

If at least half of $S$ has degree below $b$ in $J_v$, those vertices induce the same edges in $G$ and $J_v$. Indeed a missing edge could be added. The local estimate supplies an independent set of size $`\gg_q d L(b)/(1+b)`$. The current graph is then a suitable $A$ in (5) since $d\ge D$ and $`b\asymp_{q,K} B`$.

Suppose instead that at each step at least half of $S$ has degree $b$ in $J_v$. For each $w$ of $S$, the set $`T_{vw}=N_{J_v}(w)`$ consists of common neighbours of $v$ and $w$, called pages of this edge. Let $M$ be the incidence matrix with these sets as columns, padding with zeros on all unused vertices. Define $C$ by setting the diagonal of $`MM^{\mathsf T}`$ equal to zero. Thus $`C_{xy}`$ counts selected page sets containing distinct $x,y$. With $`Z=\sum_{x,y} C_{xy}`$ we have

```math
 Z\ge n D b^2/20,\quad
 C_{xy}\le Q:=\binom{q-1}{2},\quad
 (MM^{\mathsf T})_{xx}\le b d_x.
 \tag{6}
```

For the first bound each step contributes at least $`d b(b-1)/2`$ ordered pairs. For the second, if $`C_{xy}>0`$, two of the common neighbours of $x,y$ are adjacent, so $`c_{xy}\le q-1`$ by exclusion of $`F_q`$. Each charged edge among those common neighbours occurs at most once since its first endpoint is deleted. For the last bound, at the step for $v$ the page $x$ participates in at most $b$ sets, by the degree cap in $J_v$. Only original neighbours of $x$ can contribute such a step. This last bound is the reason for selecting a subgraph of each neighbourhood.

### Using the sign of the Gram matrix

Let $`U_{xy}=C_{xy}/\sqrt{d_xd_y}`$, again zero at isolates. The diagonal bound in (6) implies $`U+bI\succeq0`$ by normalizing $`MM^{\mathsf T}`$ and adding a nonnegative diagonal. Also $`\sum U_{xy}^2\le QZ/D^2`$ since every charged point has original degree at least $D$.

Whenever $`C_{xy}>0`$ we have $`d_xd_y\ge D^2\ge 2n(q-1)`$ and $`c_{xy}\le q-1`$. Hence $`R_{xy}\le-\sqrt{d_xd_y}/(2n)`$. Pair matrices by summing products of corresponding entries. We obtain

```math
 \begin{aligned}
 Z/(2n)&\le-\langle U,R\rangle
 \\ &=-\langle U,P\rangle+\langle U,P-R\rangle
 \\ &\le b\,\mathop{\mathrm{tr}} P+
   \frac{\sqrt{QZ}}{D}
   \left(\sum_{x\ne y}((P_{xy}-R_{xy})_+)^2\right)^{1/2}.
 \end{aligned}
```

The first term uses nonnegativity of the trace of a product of two positive semidefinite matrices. The second uses entrywise nonnegativity and the zero diagonal of $U$, then Cauchy–Schwarz.

At least one summand on the right is at least $Z/(4n)$. Thus (1) yields

```math
 Z\le4K n^{3/2} b B^{3/2}
 \qquad\text{or}\qquad
 Z\le16K Q n^{5/2}B^{7/2}/D^2.
```

Both contradict $`Z\ge n D b^2/20`$. Indeed the first would require $`b\le80KB/C_q`$ and the second would require $`b^2\le320KQ B^2/C_q^3`$. This proves (5) and hence (2).

### Embedding the opponent

Assume $h\le n/8$, the other case of (3) being immediate. Remove vertices of $H$ of current degree at most $`r=n/(16(1+d))`$ until this is no longer possible. If the remaining graph has at most $`\alpha(A)`$ vertices, embed it on an independent set in $A$ and reinsert deleted vertices in reverse order. Each has at most $r$ already embedded neighbours. At most $`rd\le n/16`$ positions are forbidden by adjacency in $A$, and at most $n/8$ are occupied. This gives a copy in the complement because $A$ has at least $n/4$ vertices. Otherwise $`W(H)>r\alpha(A)`$, giving (3) by (5).

## Scope

The proof uses the [earlier common-page count and local estimate](common-pages.md) and adds the bounded-degree selection and the matrix inequality. It is a written partial result for [issue 1390](https://github.com/1337isnot1337/solved-conjectures/issues/1390). No independent review or formal verification. The missing case includes graphs with many small codegrees in which (1) cannot be achieved at bounded $B$.
