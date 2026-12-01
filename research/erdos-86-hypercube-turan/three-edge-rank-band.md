# A bound for three consecutive edge ranks

This concerns the first width left open by the [band criterion for Erdős #86](weight-band-transplantation.md). Write $r_-,t,r_+$ for the retained fractions in three consecutive central edge ranks of a square-free cube graph, with $t$ the middle fraction. Then, uniformly over these bands,

```math
r_-+t+r_+
\ \le\ 2+\frac{4\gamma(1-\gamma)}{4+\gamma^2}+o(1)
\ =\ 2.108421826\ldots+o(1),
\qquad \gamma=\frac1{\sqrt{2\log 2}}.
```

Here central means that the middle rank is $n/2+o(n)$. The target for this width is $2+o(1)$. The proof makes explicit where information about the placement of missing edges is still needed.

## Exact reduction to the middle graph

Let the middle graph $B$ consist of the retained edges from sets of size $k$ to sets of size $k+1$. Fix $B$ and optimize the two outer ranks. For each $(k-1)$-set $P$, make a graph on $[n]\setminus P$. Join $i,j$ when both middle edges

```math
P+i\ \longrightarrow\ P+i+j,\qquad
P+j\ \longrightarrow\ P+i+j
```

are retained. The missing outer edges out of $P$ must be a vertex cover of this graph, since these are precisely the possible full squares with bottom $P$. Each edge in this outer rank leaves exactly one such $P$, so a minimum cover can be chosen independently at each $P$. At the upper rank, use the dual graph for each $(k+2)$-set, with nodes the elements that can be removed. Its edges mark the pairs whose two corresponding middle edges enter a common lower vertex. Again use a minimum cover. These choices are jointly sufficient because a square uses only two consecutive edge ranks.

Thus the exact optimum for fixed $B$ is obtained by filling each outer rank except for the sum of these local minimum-cover sizes. In the central limit the desired inequality is that their combined size is at least $|E(B)|-o(n\binom nk)$.

## Subsets of forks and a weighted bound

For a vertex $v$ of $B$, let $x_v$ count its missing outer edges. At a lower middle vertex use the missing incoming edges and at an upper middle vertex use the missing outgoing edges. For every $v$ and every subset $I$ of its middle neighbors,

```math
\sum_{u\in I}x_u\ \ge\ \binom{|I|}{2}.
```

Indeed, each pair in $I$ makes a fork with apex $v$. It requires a missing outer edge at one of the two neighbors. For fixed $v$, any one missing edge at a neighbor determines at most one such pair. Each missing outer edge is counted in exactly one $x_v$. In particular if all the middle degrees, on both shores, are $(t+o(1))n/2$ uniformly, summing the complete-neighborhood inequalities gives total omissions at least $(t-o(1))$ of a middle rank. For arbitrary degrees, the following argument uses all subsets of each neighborhood.

Set $z_v=2x_v+1$. The constraints say $\sum_{u\in I}z_u\ge |I|^2$. For a positive real parameter $s$, choose the neighbors with $z_u<2s$. Completing the square in their count gives

```math
\sum_{u\sim v}(2s-z_u)_+\le s^2 .
```

Apply this with $s=h z_v/2$ and divide by $z_v$. To average in $h$, put $a=\sqrt{2\log 2}$ and choose a probability measure on $[a,2a]$ with the following masses.

- An atom of mass $1-1/a^2$ at $a$.
- An atom of mass $1/(4a^2)$ at $2a$.
- Density $2/h^3$ between the atoms.

Its first moment is $a+1/(2a)$ and its mean of $h^2/4$ is $a^2/2$. For any $r>0$ the symmetrized kernel has the bound

```math
\int\bigl((h-r)_++(h-1/r)_+\bigr)\,d\mu(h)\ge a .
```

For the proof take $r\ge1$ by symmetry. Since $h>1$, the second term in the integral is the first moment minus $1/r$. The derivative of the integral off the two atoms is $1/r^2-\mu((r,\infty))$. It is nonpositive for $r<a$, zero for $a<r<2a$, and positive for $r>2a$. Evaluating at $2a$ gives $a$. After integrating the vertex inequalities, sum over the vertices and use the symmetrized kernel on every middle edge. It follows that

```math
\sum_v z_v\ge \frac2a|E(B)|,
\qquad
\sum_v x_v\ge \gamma |E(B)|-\frac{|V(B)|}{2}.
```

The ambient sizes of the three central ranks differ by a factor $1+o(1)$ and the middle vertex count is $O(1/n)$ times the ambient middle edge count. This yields $r_-+t+r_+\le2+(1-\gamma)t+o(1)$.

There is a second bound from squares in each pair of adjacent ranks. In a uniform square of the relevant bottom weight, the probability that both lower edges survive is at least $r_w^2-o(1)$, by applying Jensen to the retained outdegree at a uniform bottom vertex. The corresponding probability for both upper edges is at least $r_{w+1}^2-o(1)$ by using the indegree at the top vertex. The two events are disjoint. Hence each outer density is at most $\sqrt{1-t^2}+o(1)$. The increasing bound $2+(1-\gamma)t$ and the bound $t+2\sqrt{1-t^2}$ meet at $t=4\gamma/(4+\gamma^2)$, beyond the maximum of the latter curve. Their minimum never exceeds the stated numerical bound.

## The degree constraints alone have a strict gap

One might try to prove $\sum_v z_v\ge2|E(B)|$ using just the subset inequalities. There is a counterexample even among bipartite graphs with no four-cycle. Start with two types on each shore, with $m$ vertices of each type and $20\mid m$. Use biregular blocks of neighbor counts given by the matrix

```math
m
\begin{pmatrix}3/4&1/4\\ 1/4&1/2\end{pmatrix}.
```

Such blocks can be formed by distinct cyclic shifts. Give type one capacity $z_v=23m/20$ and type two capacity $z_v=11m/20$. The complete-neighborhood inequality is an equality for each type, and the inequalities on each pure neighbor type hold by the individual capacity. For any subset using counts of both types, the difference between its total capacity and its squared size is concave in the two counts. The four corners of the allowed rectangle suffice, which verifies all subsets. But $\sum_v z_v=17m^2/5$ and $2|E(B)|=7m^2/2$, a ratio of $34/35$.

To remove four-cycles while preserving degrees and capacities, give each base edge its own unit vector in $\mathbb F_2^{E(B)}$. Replace every vertex $v$ by vertices $(v,g)$ indexed by that group, and replace a base edge $uv$ by the matching from $(u,g)$ to $(v,g+e_{uv})$. The lift preserves each neighborhood's type counts. A simple four-cycle in the lift would project to a closed nonbacktracking four-step walk in the simple base graph. That walk would be a simple four-cycle and have four distinct edge labels, whose sum is nonzero, contradicting closure in the lift. All counts scale by the same number.

This counterexample concerns the degree constraints. In a cube band the same missing edge must serve compatible forks with different apices, and the links record exactly this incidence. It remains to use that geometry to reach the width-three threshold or find a band whose excess can be copied to the whole cube.

## A middle layer with interchangeable directions

The link cover formula gives a stronger bound when only the middle layer has a block model. Partition the $n$ directions into $b$ nonempty blocks. For direction $i$ in block $C$, allow an arbitrary middle-edge selector depending on all bits outside $C$ and the count of ones in $`C\setminus\{i\}`$. It can vary by direction. Make no assumption on the two outer layers. If the actual middle graph differs from this model on a fraction $\delta$ of its ambient edges, then

```math
r_-+t+r_+\ \le\ 2-t+O_\eta\left(\sqrt{b/n}+\sqrt\delta\right)
```

when the middle rank $k$ satisfies $k/n\in[\eta,1-\eta]$ for fixed $\eta>0$. Thus a vanishing fraction of discrepant edges and a sublinear number of blocks force density sum at most $2-t+o(1)$, even with arbitrary optimized repairs outside the middle layer.

At a lower boundary vertex $P$ of weight $k-1$, take a block $C$ and consider the free directions in that block. For each such direction $i$, evaluate its middle selector at the outside bits of $P$ and the within-block count required at middle rank $k$. Treat an infeasible count as rejection. Write $A(P,C)$ for the approved directions. If $i,j\in A(P,C)$ are distinct, the model middle edges from $P+i$ in direction $j$ and from $P+j$ in direction $i$ are both present. Indeed the two bottom profiles have the same outside bits and the relevant within-block counts. Thus $A(P,C)$ is a clique in the model link at $P$.

The fraction of all lower ambient edges approved by these sets differs from the middle model density $t_M$ by at most $O_\eta(\sqrt{b/n})$. For a fixed direction in a block of size $m$, approval depends only on the outside bits at the rank in question. The two outside-bit distributions of a uniform edge in that direction, at ranks $k-1$ and $k$, differ in total variation by $O_\eta(m^{-1/2})$ by the [parallel-slice weight calculation](polynomials-on-adjacent-ranks.md#comparing-the-parallel-slice-weights). The direction distribution is uniform at both ranks. Averaging the errors over the blocks gives $O_\eta(n^{-1}\sum_C\sqrt{|C|})$ and hence the stated bound.

Let $u(P,C)$ count edges at $P$ that are both approved and actually retained in the lower rank. Any pair among these $u(P,C)$ directions forces at least one of its two model middle edges to be missing in the actual graph. If $d(P,C)$ counts the pairs in the whole model clique that have such a missing edge, then $\binom{u(P,C)}2\le d(P,C)$. For a fixed missing middle edge in a block of size $m$, its lower forks in that same block can use at most $m$ distinct choices for the extra coordinate removed from its lower endpoint. Thus, writing $D_C$ for the number of missing model edges in directions of block $C$,

```math
\sum_P d(P,C)\le |C|D_C .
```

Put $N_-=\binom{n}{k-1}$ and $D=\sum_C D_C$. Cauchy–Schwarz and $u(P,C)\le1+\sqrt{2d(P,C)}$ give

```math
\sum_{P,C}u(P,C)\le bN_-+\sqrt{2N_-n D}.
```

Divide by the lower ambient edge count $(n-k+1)N_-$. The resulting error is $O_\eta(b/n+\sqrt\delta)$ since the middle and lower ambient edge counts are comparable in this range. Hence the lower missing fraction is at least $t_M-O_\eta(\sqrt{b/n}+\sqrt\delta)$. Reflecting all cube bits preserves the model class and gives the same bound on the upper missing fraction. Finally $|t-t_M|\le\delta$, giving the claimed inequality.
