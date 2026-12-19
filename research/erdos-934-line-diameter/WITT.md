# The sharp edge bound above the truncated Witt graph

[Diameter-three question](https://arxiv.org/pdf/2607.02698v1#page=4) · [Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7646851385) · [Exact constructions](EXACT.md) · [Source screen](SOURCES.md) · [Checks](check_witt.py)

**Partial theorem, 12 December 2026.** A graph homomorphism is *locally surjective* if the neighbors of each vertex map onto all neighbors of its image. Write $`W`$ for the truncated Witt graph. It has 506 vertices, degree 15 and 3,795 edges. By [Kumar, Mohar and Pragada, Lemma 3.2](https://arxiv.org/pdf/2607.02698v1#page=10), its line graph has diameter at most three.

**Theorem.** Let $`G`$ be a nonempty finite simple graph admitting a locally surjective homomorphism to $`W`$. Suppose $`G`$ has maximum degree at most $`D`$ and its line graph has diameter at most three. Then

```math
|E(G)|\le \frac{253}{225}D^3.
```

Equality holds for $`G=W`$ with $`D=15`$. In every equality case, $`a=D/15`$ is an integer, all 506 fibers have size $`a^2`$, and every vertex has exactly $`a`$ neighbors in each neighboring fiber. Every two-edge path in $`W`$ with distinct ends lifts uniquely for each prescribed pair of endpoints in the corresponding fibers. Moreover, either $`a=1`$, or $`a=14`$ and an affine plane of order 14 exists, or $`a\ge18`$.

The hypotheses permit unequal fibers and unequal degrees. This settles the edge-count bound in this class, including the products of the truncated Witt graph with arbitrary symmetric relations with no empty row. It does not establish the proposed upper bound for $`h_3`$. That threshold is one above an extremal edge count, so even equality here at unbounded degrees would disprove [Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4). We have neither proved nor excluded that possibility. Graphs without the stated homomorphism also remain outside the theorem.

## Which paths must lift

We use the [intersection array of the truncated Witt graph](https://aeb.win.tue.nl/drg/graphs/M24.html) in the following form. For any root, the numbers of vertices at distances zero through three are $`1,15,210,280`$. Each vertex at the indicated distance has the following neighbor counts.

| Distance | One level closer | Same level | One level farther |
| --- | ---: | ---: | ---: |
| 0 | 0 | 0 | 15 |
| 1 | 1 | 0 | 14 |
| 2 | 1 | 2 | 12 |
| 3 | 9 | 6 | 0 |

In particular $`W`$ has neither triangles nor four-cycles. The image of the homomorphism contains every vertex by connectedness and local surjectivity. Denote the fiber above $`i`$ by $`X_i`$.

**Lemma 1.** If $`j,k`$ are at distance two in $`W`$ with common neighbor $`i`$, then each $`x\in X_j`$ and $`y\in X_k`$ have a common neighbor in $`X_i`$.

Choose $`u`$ adjacent to $`j`$ at distance three from $`k`$. There are twelve choices. Six neighbors of $`k`$ lie at distance three from $`u`$. At most three neighbors of $`k`$ are within distance two of $`j`$. Hence we can choose $`v`$ adjacent to $`k`$ at distance three from both $`u`$ and $`j`$.

By local surjectivity choose edges from $`x`$ into $`X_u`$ and from $`y`$ into $`X_v`$. Some endpoints have distance at most two in $`G`$. Every walk projects to a walk, and of the four cross pairs only $`j,k`$ are within distance two downstairs. Thus the close endpoints are $`x,y`$, and any middle vertex projects to $`i`$. This proves Lemma 1.

## No large fiber in a putative extremizer

Assume from now on that $`|E(G)|\ge(253/225)D^3`$. Put $`a=D/15`$ and $`s_i=|X_i|/a^2`$. We first prove $`s_i\lt9`$ for every $`i`$. This step will allow a local inequality with no hypothesis on how the degrees are distributed.

Choose any root. Write $`M`$ for its normalized size, and $`b,c,e`$ for the mean normalized sizes at distances one, two and three. Let $`\theta D`$ be the mean degree in the root fiber. Counting degrees and bounding them away from the root by $`D`$ gives

```math
506\le \theta M+15b+210c+280e .
```

By Lemma 1, from any single vertex all fibers at base distance two are covered in two steps. Their total normalized size is at most $`D^2/a^2=225`$. Average this over the fifteen base neighbors of the root. A vertex at level one is at distance two from fourteen of those neighbors. For levels two and three the corresponding numbers are two and nine, respectively, by the table with that vertex as root. Thus

```math
14b+28c+168e\le225.
```

Eliminating $`e`$ gives

```math
393\le (3\theta M/b-25)b+490c,\qquad b\le225/14.
\tag{1}
```

For a vertex $`w`$ in the first level let $`d_0(w)`$ count its neighbors over the root. The number of walks from the root fiber to level two is at most $`\sum_w d_0(w)(D-d_0(w))`$. On the other hand every pair of endpoints must occur. There are $`15ba^2`$ possible middle vertices and $`\sum_w d_0(w)=\theta DMa^2`$. Cauchy–Schwarz gives

```math
210cMa^4\le D(\theta DMa^2)-\frac{(\theta DMa^2)^2}{15ba^2}.
```

Write $`r=M/b`$ and $`z=r\theta`$. Equivalently,

```math
14c\le15\theta-r\theta^2=\frac{z(15-z)}{r}.
\tag{2}
```

Suppose $`M\ge9`$. For $`r\le15/2`$, (2) is maximized at $`\theta=1`$. In (1) use $`z\le r`$, the negativity of $`3r-25`$ and $`b\ge9/r`$. We obtain

```math
393\le 552-225/r-35r\le552-2\sqrt{225\cdot35}\lt393 .
```

For $`r\gt15/2`$, (2) gives $`0\le z\le15`$ and $`490c\le5z(15-z)`$. When $`3z\le25`$ the right side of (1) is at most $`5\cdot225/4`$. Otherwise $`b\lt17`$ gives

```math
393\le 17(3z-25)+5z(15-z)\le126^2/20-425\lt393.
```

Both cases are impossible.

## An inequality for fifteen nonnegative numbers

**Lemma 2.** Let $`0\le x_j\lt3`$ for $`1\le j\le15`$. Use $`m,b`$ for the means of $`x_j,x_j^2`$, respectively. Then

```math
T=\frac{1}{210}\sum_{j\ne k} x_j^2 x_k^2,\qquad
2\sqrt T\ge b+2m-1 .
\tag{3}
```

Equality requires all fifteen numbers to be one.

Use population variance, so $`T=b^2-\mathop{\mathrm{Var}}(x^2)/14`$. Put $`A=\max_j x_j`$. If the maximum is zero, (3) is strict. Assume a positive maximum. First suppose $`A\le3m`$. We have

```math
\mathop{\mathrm{Var}}(x^2)
\le \mathbb E (x^2-m^2)^2
\le(A+m)^2(b-m^2),
\qquad
b-m^2\ge(A-m)^2/14,
```

where the last inequality follows by Cauchy–Schwarz on the fourteen deviations other than the maximum. With $`u=A/m\in[1,3]`$ this yields

```math
3b+m^2-\tfrac27(A+m)^2
\ge \frac{m^2}{14}(55-14u-u^2)\gt0.
```

It follows that

```math
4T-(b+m^2)^2
=(b-m^2)(3b+m^2)-\tfrac27\mathop{\mathrm{Var}}(x^2)\ge0,
```

strictly unless the entries are constant. Now use $`m^2\ge 2m-1`$.

Suppose instead $`A\gt3m`$. Divide all entries by $`A`$, put the maximum one first, and denote the mean and second moment of the remaining fourteen by $`p,w`$. Write $`U`$ for the value of $`T`$ on the normalized vector and $`\mu=m/A\lt1/3`$. Dividing the desired inequality by $`A^2`$ reduces it to

```math
2\sqrt U\ge (1+14w)/15+2\mu/A-1/A^2.
```

The right side strictly increases with $`A`$ up to three, with the normalized vector fixed. At three it equals $`(14/15)(w+2p/3)`$. On the fourteen entries the same variance estimate as above bounds the fourth moment by $`w^2+(1+p)^2(w-p^2)`$. Therefore

```math
15U\ge 2w+13w^2-(1+p)^2(w-p^2).
```

For $`v=w-p^2\ge0`$, direct expansion gives

```math
\begin{aligned}
&60\big(2w+13w^2-(1+p)^2(w-p^2)\big)-196(w+2p/3)^2\\[2pt]
&=584v^2+(60-1144p/3+1108p^2)v\\[2pt]
&\qquad+p^2(296/9-784p/3+584p^2)\ge0.
\end{aligned}
```

Both quadratics in parentheses on the right have positive leading coefficient and negative discriminant. This gives $`900U\ge196(w+2p/3)^2`$ as required. The strict increase up to three excludes equality in this second case.

## Global rigidity

At $`y\in X_i`$, let $`d_j(y)`$ count the neighbors over $`j\in N_W(i)`$. By Lemma 1 and Cauchy–Schwarz,

```math
a^4\sum_{j\ne k\in N_W(i)}s_j s_k
\le\sum_{y\in X_i}\left(\deg(y)^2-\sum_j d_j(y)^2\right)
\le |X_i|\frac{14}{15}D^2=210a^4 s_i.
\tag{4}
```

Apply (3) to $`x_j=\sqrt{s_j}`$ over those fifteen neighbors. We have proved that

```math
2\sqrt{s_i}\ge 2\sqrt T
\ge\ \frac1{15}\sum_{j\in N_W(i)}(s_j+2\sqrt{s_j})-1 .
```

Summing over $`W`$ cancels the square roots by regularity, giving $`\sum_i s_i\le506`$. The degree sum already requires at least 506. All inequalities are equalities, hence all normalized sizes are one by Lemma 2. Equality at both ends of (4) forces the constant degrees and unique two-step lifts claimed in the theorem. In particular $`a`$ is integral.

## Small multipliers

Fix an equality case with $`a\gt1`$. For a point $`x\in X_i`$ and a neighbor $`j`$ of $`i`$, let $`S_j(x)`$ consist of the other points of $`X_i`$ with a common neighbor with $`x`$ in $`X_j`$. These fifteen sets are disjoint. Indeed, common neighbors in two fibers would give two different lifts between them. Each set has at least $`a-1`$ elements, so $`15(a-1)\le a^2-1`$ and $`a\ge14`$.

Call the bipartite graph between two neighboring fibers *split* if its components are all $`K_{a,a}`$. When $`a=14`$, every $`S_j(x)`$ has size exactly $`a-1`$, so all such graphs are split. In a single fiber the resulting fifteen partitions into classes of size fourteen put every pair together exactly once. They form an affine plane. Conversely an affine plane of order fourteen would give this equality case by assigning its parallel classes to the incidences at every vertex, matching the classes across each edge by any bijection and joining matched lines completely. The [two local conditions](EXACT.md) hold by the affine plane axioms.

Suppose $`a\gt14`$. All the bipartite graphs cannot be split. Otherwise choose $`x,x'`$ in one fiber outside each other's classes in all fifteen partitions, possible since $`15(a-1)\lt a^2-1`$. Across one edge choose any neighbor $`y`$ of $`x`$. The class of neighbors of $`x'`$ in that opposite fiber is disjoint from the class of $`y`$ for this edge. Each of the fourteen other classes through $`y`$ meets this class of neighbors of $`x'`$ in exactly one point, by unique two-step lifting. Thus there is a neighbor $`y'`$ of $`x'`$ having no common neighbor with $`y`$. The two cross pairs $`x,y'`$ and $`x',y`$ are nonadjacent and have no common neighbor by triangle-freeness downstairs. This contradicts the line diameter condition on $`xy,x'y'`$.

Take a component other than $`K_{a,a}`$ between $`X_i,X_j`$. Put $`k=a-14`$. For any two points $`x,x'`$ on the same side with distinct neighborhoods in this bipartite graph, their common neighborhood has size at most $`k`$. Indeed take $`y`$ adjacent to $`x`$ but not $`x'`$. For each of the fourteen other fibers adjacent to the fiber of $`y`$, take a neighbor of $`y`$ there. It has a unique common neighbor with $`x'`$ in the fiber of $`y`$. These fourteen points are distinct by disjointness of the sets $`S`$ at $`y`$, and none is adjacent to $`x`$ by the same disjointness.

For $`x\in X_i`$ in this component, at most $`k`$ points including $`x`$ have its neighborhood in $`X_j`$. Otherwise all its neighbors have identical neighborhoods by the bound just proved on the opposite side. That would give a complete component. Write $`t\le k`$ for the number of such points. Counting the $`a(a-1)`$ two-step returns from $`x`$ through $`X_j`$ that avoid ending at $`x`$, we find

```math
|S_j(x)|\ge t-1+\frac{a(a-t)}k
\ge a-1+\frac{(a-k)^2}{k}.
```

The other fourteen sets each use at least $`a-1`$ points. Consequently $`196\le k^2(a-1)`$, impossible for $`1\le k\le3`$. This finishes the proof.

## Scope and checks

This is a written proof by OpenAI Codex for Cinna Davis's collection, without independent review, external refereeing or Lean verification. The [finite cross-check](check_witt.py) reuses the [existing graph](check.py), reconstructs the intersection counts and path witnesses, and checks the polynomial identities and signs over the rationals. The theorem uses the cited intersection array and the argument above. It does not depend on a search for equality examples.
