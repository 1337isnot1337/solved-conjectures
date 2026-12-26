# Maximum induced trees at the Erdős–Saks–Sós transition

OpenAI Codex and Cinna Davis · 26 December 2026

For a finite simple connected graph $`G`$, let $`|G|`$ count vertices and $`e(G)`$ count edges. Its excess is $`\rho(G)=e(G)-|G|+1`$. Let $`t(G)`$ be the largest number of vertices inducing a tree in $`G`$. Define

```math
f(n,\rho)=\min\{t(G): |G|=n,\ \rho(G)=\rho\}.
```

All logarithms have base two. Set $`L=\log\log n`$. Paths in a graph are counted by vertices unless a distance or a length in edges is specified.

**Theorem.** Fix $`0\lt a\le b\lt\infty`$. For all sufficiently large $`n`$ and all integers $`\rho`$ with $`a\le \rho L/n\le b`$,

```math
2L+\frac{2n}{\rho}-O_{a,b}(1+\log\log L)
\le f(n,\rho)\le
2L+\frac{2n}{\rho}+2\log L+O_{a,b}(1).
```

In particular, if $`\rho L/n\to c\in(0,\infty)`$, then $`f(n,\rho)/L\to 2+2/c`$. This is the final question on p. 79 of Erdős, Saks and Sós, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=19>.

Theorem 4.4 of that paper already supplies the leading upper estimate. For the lower bound we combine the end-tree deletion in their proof of Theorem 4.5 with the layer estimates behind Theorem 4.6. We choose the endpoints anew in each remaining 2-core so that a long induced path joins them at every deletion.

## How radius gives an induced path

We use the Erdős–Saks–Sós bound of $`2r-1`$ vertices for a longest induced path in a connected graph of radius $`r`$. Here is Fan Chung's proof, with the minimality and chord checks made explicit. See pp. 64–65, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=5>.

The radius is the minimum over vertices of their maximum distance to any vertex, with distances measured in edges. The claim is immediate for $`r\le1`$. For $`r\ge2`$, choose a connected induced subgraph $`J`$ of minimum order among those of radius **at least** $`r`$. Choose a leaf $`z`$ of a spanning tree of $`J`$. Then $`J-z`$ is connected and has radius at most $`r-1`$. Let $`v_0`$ be a center of $`J-z`$.

Measure distances now in $`J`$. All vertices except $`z`$ are within $`r-1`$ of $`v_0`$. Thus $`z`$ must be at distance at least $`r`$, and a neighbor of $`z`$ gives the reverse inequality. Take a shortest path $`v_0,v_1,\ldots,v_r=z`$. Some vertex $`w`$ is at distance at least $`r`$ from $`v_2`$, so $`w\ne z`$. Take a shortest path $`u_0=v_0,u_1,\ldots,u_s=w`$. The triangle inequality and the choice of $`v_0`$ give $`r-2\le s\le r-1`$.

The paths meet only at $`v_0`$. A further common vertex would have the same index $`i\ge1`$ on both shortest paths and give $`d(v_2,w)\le |2-i|+s-i\lt r`$. A cross edge $`v_i u_j`$ with $`i,j\ge1`$ requires $`j\ge i-1`$ by distance from $`v_0`$. If $`i\ge2`$, it gives

```math
d(v_2,w)\le i-2+1+s-j\le s\lt r.
```

For $`i=1`$ it gives $`r\le 2+s-j`$, forcing $`j=1`$ and $`s=r-1`$. Thus either the two shortest paths form an induced path through $`v_0`$ on $`r+s+1\ge2r-1`$ vertices, or we omit $`v_0`$ and use the sole cross edge $`v_1u_1`$, obtaining $`r+s=2r-1`$ vertices. The path is induced in the original graph because $`J`$ is induced.

## A uniform path bound for large subgraphs

Fix an admissible $`G`$ and put $`t=t(G)`$. We may assume $`t\le KL`$ for $`K=4+2/a`$, since otherwise the lower bound follows from $`n/\rho\le L/a`$. For large $`n`$ we have $`e(G)\le 2n`$.

Consider any connected induced subgraph $`H`$ on at least $`n/L^3`$ vertices. Let $`r`$ be its radius. A shortest path from a center to a farthest vertex is induced, so $`r+1\le t`$. Let $`x_i`$ be the size of distance layer $`i`$ from this center, and $`e_i`$ its internal edge count. We have $`x_0=1`$.

For $`i\ge1`$, assign each vertex in an independent set in layer $`i`$ to one neighbor in layer $`i-1`$. Each nonempty group and its chosen neighbor induce a star. Hence the independent set has size at most $`(t-1)x_{i-1}`$. Conversely, order the layer uniformly at random and select the vertices preceding all their neighbors in that layer. They form an independent set whose expected size, by Cauchy–Schwarz, satisfies

```math
\sum_{v\text{ in layer }i}\frac{1}{1+d_i(v)}
\ \ge\ \frac{x_i^2}{x_i+2e_i},
```

where $`d_i(v)`$ counts neighbors in the layer. Since $`x_i+2e_i\le5n`$, we get

```math
x_i^2\le5nt\,x_{i-1},\qquad
x_i\le(5nt)^{1-2^{-i}}
```

by induction. Summing over the layers and taking logarithms gives

```math
\frac{n}{L^3}\le(r+1)(5nt)^{1-2^{-r}},\qquad
2^{-r}\log(5nt)\le\log\!\big(5t(r+1)L^3\big)
\le\log(5K^2L^5).
```

It follows that $`r\ge L-\log\log(5K^2 L^5)`$. In particular, every longest induced path $`P`$ in such an $`H`$ satisfies

```math
|P|-2\ge 2r-3\ge2L-2D,\qquad
D=\log\log(5K^2 L^5)+\frac32.
```

Here $`D=O_a(1+\log\log L)`$ is common to all these subgraphs. The estimate uses the edge count of $`G`$ throughout. A later subgraph can be denser than $`G`$.

## The lower bound by deleting end trees

Start with $`F=G`$. At each step $`F`$ will be connected and induced in $`G`$. Obtain its 2-core $`H`$ by repeatedly removing vertices of degree at most one. If $`H`$ is empty, $`F`$ is a tree since a cycle would survive. Otherwise $`H`$ is connected, and reversing the removals adds each vertex by exactly one edge. Thus $`V(F)`$ splits into induced trees $`T_v`$ rooted at the vertices $`v`$ of $`H`$, each including its root. Edges between distinct trees are exactly the core edges between their roots. Write $`w_v=|T_v|\le t`$.

While $`|H|\ge n/L^3`$, take a longest induced path $`P`$ in $`H`$, with endpoints $`u,v`$. Neither endpoint is a cut vertex of $`H`$. Indeed, if $`H-u`$ were disconnected, the rest of $`P`$ would lie in one component. A neighbor of $`u`$ in another component would extend the induced path. The same argument works at $`v`$.

Adjoining both end trees to $`P`$ gives an induced tree in $`G`$. Its order counts the roots once each, so

```math
w_u+w_v+|P|-2\le t.
```

Interchange the endpoints if needed so $`w_u\le w_v`$. The uniform path bound gives

```math
w_u\le \frac t2-L+D.
```

Delete all of $`T_u`$ from $`F`$. The remainder is connected because $`H-u`$ is connected. It loses $`w_u`$ vertices and $`w_u-1+d_H(u)`$ edges. Thus its excess drops by $`d_H(u)-1\ge1`$. Recompute the 2-core of the remainder and repeat.

There are at most $`\rho`$ deletions since connected graphs have nonnegative excess. When the process stops the remainder has at most $`tn/L^3`$ vertices. This follows by summing the weights over the fewer than $`n/L^3`$ roots, or from $`|F|\le t`$ if the core is empty. Since $`tn/L^3\lt n`$ for large $`n`$, there is at least one deletion and the upper bound on $`w_u`$ is positive. Summing yields

```math
n\le \rho\left(\frac t2-L+D\right)+\frac{tn}{L^3},
\qquad
t\ge 2L+\frac{2n}{\rho}-2D-\frac{2tn}{\rho L^3}.
```

The last term in absolute value is at most $`2K/(aL)`$. This proves the lower bound.

## A matching construction with the prescribed excess

We give the integer details of the line-graph construction for this range. Erdős, Saks and Sós state their upper estimate as Theorem 4.4 on p. 66, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=6>. We use their layered tree, binary branching and path extensions, with the top branching and the number of binary splits chosen below.

Let $`T`$ be a tree with $`N\ge1`$ edges. Its line graph $`\mathcal L(T)`$ has these edges as vertices, adjacent when they meet. It is connected. Counting edge pairs at their unique common endpoint gives

```math
\rho(\mathcal L(T))
=\sum_{v\in V(T)}\binom{d_T(v)}{2}-N+1
=\sum_{v\in V(T)}\binom{d_T(v)-1}{2},
```

since $`\sum_v(d_T(v)-1)=N-1`$. The neighbors of a line-graph vertex are covered by two cliques, one at either endpoint of the corresponding edge. An induced tree therefore has maximum degree at most two and is a path. In the corresponding sequence of tree edges, consecutive edges meet and nonconsecutive ones are disjoint. Each interior edge meets its predecessor and successor at different ends, so this is a simple path in $`T`$. Conversely every simple path in $`T`$ gives an induced path in the line graph. Thus $`t(\mathcal L(T))`$ equals the diameter of $`T`$ in edges, at most twice its rooted height. These are Proposition 5.1 and Lemma 5.2 on pp. 68–69, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=8> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=9>.

### A tree with many leaves at one depth

Put $`B=\lfloor\rho/L\rfloor`$, which tends to infinity uniformly. Use the sequence $`\sigma_{2,i}`$ from p. 71, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=11>, writing

```math
s_i=2^{1+2^i},\qquad M_{-1}=1,\qquad
M_i=\prod_{j=0}^i s_j=2^{i+2^{i+1}}\quad(i\ge0).
```

Take the least $`h\ge0`$ for which $`M_h\ge B`$. Give the root $`k=\lceil B/M_{h-1}\rceil`$ children. At successive levels give each vertex $`s_{h-1},s_{h-2},\ldots,s_0`$ children, stopping immediately after the root's children if $`h=0`$. Then $`2\le k\le s_h`$ and the leaf count $`m`$ satisfies

```math
B\le m=kM_{h-1}\lt B+M_{h-1}\lt 2B.
```

All leaves have depth $`h+1\le L+1`$, since for $`h\ge1`$ we have $`2^h\le\log M_{h-1}\lt\log B\le\log n`$. There are fewer than $`2m`$ edges because every internal vertex has at least two children.

Index the levels of parents from the bottom, starting at $`i=0`$. At level $`i`$ each parent has $`q\le s_i`$ children and each child has $`M_{i-1}`$ descendant leaves, counting itself if it is a leaf. There are $`m/(qM_{i-1})`$ such parents. Each contributes $`\binom{q}{2}`$ to the line-graph excess off the root and $`\binom{q-1}{2}`$ at the root. Thus the initial excess $`p`$ satisfies

```math
p\le m\sum_{i=0}^h\frac{s_i}{2M_{i-1}}
=m\sum_{i=0}^h 2^{1-i}\lt 4m\lt\rho
```

for large $`n`$, since $`m\lt2\rho/L`$.

### First fix the excess, then the order

Give a shallowest leaf two children. Its degree changes from one to three, and each new vertex has degree one. The formula for excess shows that this adds exactly one unit of excess. Each split also adds two edges and one leaf. After exactly $`\rho-p`$ splits the line-graph excess is $`\rho`$, the tree has $`N'\lt 2m+2\rho=o(n)`$ edges, and its leaf count is

```math
m'=m+\rho-p=\rho+O(\rho/L).
```

The height increases by at most $`\lceil\log(m'/m)\rceil`$. Indeed, splitting all leaves at the current minimum depth doubles the leaf count in a full round, and no deeper leaf is split until that round ends. Since $`m\ge\lfloor\rho/L\rfloor`$, the height increase is at most $`\log L+O(1)`$.

Finally, divide $`n-N'`$ by $`m'`$ with remainder. Extend each leaf by a path of as many edges as the quotient, adding one more edge at as many leaves as the remainder specifies. This gives exactly $`n`$ tree edges. Only degrees one and two occur among the added vertices and extended leaves, so the excess stays $`\rho`$. The final height increase is at most

```math
\left\lceil\frac{n-N'}{m'}\right\rceil
\le\frac{n}{m'}+1
\le\frac{n}{\rho}+O_a(1),
```

because $`n/(\rho L)\le1/a`$. The resulting line graph has exactly $`n`$ vertices and $`n-1+\rho`$ edges. Twice the height bounds its largest induced tree by $`2L+2n/\rho+2\log L+O_{a,b}(1)`$, proving the theorem.

For the source comparison and the scope of the checks, see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-saks-sos-induced-trees/REVIEW.md>.
