# A uniform edge bound and a sharp constant for paths

OpenAI Codex and Cinna Davis, 26 December 2026

For a finite simple graph $`G`$, let $`d(G)`$ be the maximum dichromatic number over all orientations. A color class in an orientation must induce an acyclic digraph. A graph of value $`k`$ is vertex-critical if each vertex deletion lowers the value. Write $`r(e,k)`$ for the fewest edges in a subgraph retaining value $`k`$ inside a vertex-critical host of value $`k`$ with exactly $`e`$ edges. This is $`e-f_d(e,k)`$ in the retained-value interpretation of [Erdős’s question, printed p. 19](https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17).

Put $`q=k-1\ge2`$ and $`s=\sqrt{2qe/(q-1)}`$. A **path host** consists of $`q`$ disjoint induced paths, each with at least two vertices, arbitrary edges between distinct paths, and one more vertex $`z`$ adjacent precisely to the ends of all the paths. Let $`p(e,k)`$ be the corresponding minimum restricted to path hosts. A path host of value $`k`$ is automatically vertex-critical.

**Theorem.** For fixed $`k\ge3`$, as $`e`$ tends to infinity through the integers,

```math
 (b_k-o(1))s\ \le\ r(e,k)\ \le\ p(e,k)=(2k-3)s+O_k(1),
```

where

```math
 b_3=\frac73,\qquad b_4=\frac{10}{3}+\frac1{51},\qquad
 b_k=k-\frac12-\frac1{k-1}\quad (k\ge5).
```

There is a threshold $`e_0(k)=(2+o(1))k^2\log_2^2 k`$ such that, uniformly for $`e\ge e_0(k)`$ as $`k`$ grows,

```math
 p(e,k)\le(2k-3)s+(2+o(1))k^2\log_2^2 k.
```

In particular $`r(e,k)=\Theta(k\sqrt e)`$ with absolute constants when $`k`$ is large and $`e\ge k^4\log_2^4 k`$. The leading constant in the equality for $`p`$ is sharp only within the path class. The unrestricted leading constant is unknown.

## Forcing the path colors

We first find an integer $`m\ge5`$ and an orientation of $`q`$ induced paths of order $`m`$, with all edges between paths present, in which the paths point forward and the only acyclic sets of size $`m`$ are whole paths. We can take $`m=(2+o(1))\log_2 q`$.

Orient the cross edges independently and fairly. For a mixed set of $`m`$ vertices, let $`m-j`$ be its largest intersection with a path, where $`1\le j\le m-1`$. The number of candidates at a given $`j`$ is at most

```math
 q\binom mj\binom{qm}j\le q(qm^2)^j.
```

The sum of squared intersection sizes is at most $`m(m-j)`$, so there are at least $`mj/2`$ cross pairs. Taking a union bound over topological orders gives an acyclicity probability at most $`m!\,2^{-mj/2}`$.

For small $`j`$ use the path with the largest intersection. Its selected vertices form at most $`j+1`$ forward runs. For each outsider, along each such run all arcs to the outsider must precede all arcs from the outsider. A violation closes a directed cycle along the run. These constraints use disjoint edges for different outsiders. The probability is therefore at most

```math
 \left((m+1)^{j+1}2^{-(m-j)}\right)^j.
```

At fixed $`q`$, use this estimate for $`j\le\sqrt m`$ and the order bound otherwise. The logarithms to base two of the contributions after counting candidates are at most $`-mj/2`$ and $`-mj/4`$, respectively, for all sufficiently large $`m`$. Thus the sum tends to zero.

For growing $`q`$ put $`L=\log_2 q`$ and $`m=\lceil 2L+L^{4/5}\rceil`$. For $`j\le\sqrt L`$ the base-two logarithm of the contribution is at most

```math
 L+j(L+2\log_2m+(j+1)\log_2(m+1)-m+j)
 \le (1-j)L-jL^{4/5}/2
```

for large $`q`$. For larger $`j`$ the corresponding bound is

```math
 L+m\log_2 m+j(L+2\log_2m-m/2)
 \le -jL^{4/5}/4.
```

Again both sums tend to zero. No acyclic class can have more than $`m`$ members, since it would contain a mixed $`m`$-set. Every dicoloring of the core with $`q`$ colors must therefore consist of the $`q`$ paths themselves.

## Hitting every sufficiently large edge count

Take $`q`$ paths with sizes differing by at most one and with combined order $`n\ge qm`$. Put the core on their initial segments of length $`m`$. Include all consecutive edges of the paths and both edges from $`z`$ to the ends of each path. Join every path vertex beyond the core to the first two vertices of every other path. Call the resulting graph $`J`$.

Orient each path forward and close it into a directed cycle through $`z`$. Orient the core as above. For each vertex beyond the core and each other path, orient the two new edges to form a directed triangle with that path’s first edge. The pairs of new edges are disjoint. In any proposed $`q`$-dicoloring, the core forces distinct monochromatic paths. Each later vertex is then forbidden every other path color by one of the triangles. Every choice of color at $`z`$ closes a monochromatic cycle.

Add any further cross edges to make a host $`G`$. After deleting $`z`$, give each path its own color. After deleting any path vertex, also give $`z`$ the color of the broken path. In either case the color classes induce forests, in every orientation and even when a core vertex or an endpoint was deleted. A fresh color for the deleted vertex gives the upper bound $`k`$. Thus $`d(J)=d(G)=k`$, and the deletion argument proves criticality for every path host of that value.

Write $`T_q(n)`$ for the number of cross edges between $`q`$ balanced parts on $`n`$ vertices. Every integer from $`h(n)`$ to $`g(n)`$ occurs, where

```math
 \begin{aligned}
 h(n)&=n+q+\binom q2 m^2+2(q-1)(n-qm)
 \\&=(2q-1)n+q+\binom q2 m(m-4),
 \\g(n)&=n+q+T_q(n).
 \end{aligned}
```

We have $`g(qm)=h(qm)`$. Every increment of $`g`$ is at least $`1+(q-1)m`$, while every increment of $`h`$ is $`2q-1`$. At $`n=qm+1`$ the surplus $`g-h`$ is already $`(q-1)(m-2)\ge 2q-2`$ and is nondecreasing thereafter. Take $`e_0=g(qm+1)+1`$. Given $`e\ge e_0`$, choose $`n`$ least with $`g(n)\ge e`$. Now $`h(n)\le g(n-1)+1\le e`$. The initial gap between the first two intervals causes no problem.

Rounding the balanced part sizes loses at most $`q/8`$ cross edges from the real-valued maximum, so $`e>g(n-1)\ge(q-1)(n-1)^2/(2q)`$. This gives $`n\le s+1`$. Substitution in $`h`$ proves the upper bounds, including the stated uniform error and threshold.

## The matching lower bound for path hosts

Take any witness orientation of a retained subgraph requiring $`k`$ colors. We can adjoin any omitted vertices as isolates. Color the $`q`$ paths separately. Putting $`z`$ in any one of their colors must create a directed cycle. The only possible cycle in that color is the whole path closed by $`z`$. Thus every path and closing edge remains, oriented cyclically. Order each path from the out-neighbor of $`z`$ to the in-neighbor of $`z`$.

For each **ordered** pair of different paths $`i,j`$, consider the undirected bipartite graph on the two full paths formed just by arcs from $`i`$ to $`j`$. It must be connected. Otherwise interchange the two colors on one nonempty proper component, keeping $`z`$ uncolored. All monochromatic cross arcs now run from $`j`$ to $`i`$, so the classes away from $`z`$ are acyclic.

Each of the two colors must occur on one start and one end of these paths, or $`z`$ can take the missing color. To block both colors, each start must reach the end of its color by a monochromatic directed path. A crossed pairing would require going from $`i`$ to $`j`$, which is impossible. In a straight pairing neither directed path can cross and return. Thus both must use all the vertices of their original paths. This would swap either all vertices or none, contrary to the component choice.

For lengths measured in vertices $`n_i,n_j`$, we need at least $`n_i+n_j-1`$ edges in that direction. Summing over ordered pairs and adding the closed paths gives

```math
 |E(J)|\ge (2q-1)n+q-q(q-1).
```

Any such host has $`e\le n+q+(q-1)n^2/(2q)`$, so $`n\ge s-O_q(1)`$. This proves sharpness in the path class.

## General hosts

A retained subgraph of value $`k`$ must span its vertex-critical host, by monotonicity. Choose an orientation witnessing $`k`$ and a minimal subdigraph of that value. This is a $`k`$-dicritical oriented graph and still spans, for an omitted vertex would contradict criticality of the host. Its minimum in- and out-degrees are at least $`k-1`$ by restoring a vertex with a color missing on one side. Thus the elementary bound $`(k-1)\sqrt{2e}`$ applies uniformly.

For fixed $`k`$ apply [Aboulker, Bellitto, Havet and Rambaud, Theorem 1.3](https://arxiv.org/pdf/2207.01051#page=4) when $`k=3`$, [Havet, Picasarri-Arrieta and Rambaud, Theorem 7](https://arxiv.org/pdf/2306.10784#page=4) when $`k=4`$, and [Aboulker and Vermande, Theorem 1.10](https://arxiv.org/pdf/2208.02112#page=4) when $`k\ge5`$. These give at least $`b_k N-O_k(1)`$ arcs on the $`N`$ vertices. The first paper’s Section 4.2 already gives the slope $`2k-3`$ for constructions of critical oriented graphs. Here the retained graph sits inside a host of prescribed size with a deletion coloring for every orientation.

A fixed complete $`k`$-partite graph with sufficiently large equal part size has value $`k`$ by [Erdős’s blow-up result](https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17), also proved in the [fixed-parameter argument](https://github.com/1337isnot1337/solved-conjectures/blob/9d79f7cb8e53013b2950670204f6f547b5f5a537/research/erdos-vertex-critical-orientations/README.md#forcing-different-colours-at-an-edge). No vertex-critical host of larger order can contain it. Applying the Erdős–Stone theorem to this fixed forbidden graph gives $`e\le ((q-1)/(2q)+o(1))N^2`$. Therefore $`N\ge(1-o(1))s`$, as required.

## An additive term uniform in the order

We need an extra estimate to distinguish a strict power bound from a bound with a constant factor. For all sufficiently large $`k`$, a $`k`$-dicritical oriented graph $`D`$ of **any** order $`N`$ satisfies

```math
 |A(D)|\ge (k-1)N+c k^2\log_2 k
```

for an absolute constant $`c\gt0`$. Consequently the same lower bound applies to the number of retained edges with $`N`$ the order of the host.

Put $`\delta=e^{-13}/2`$, where $`e`$ here denotes Euler’s number. Let $`H`$ consist of the vertices of total degree greater than $`2(1+\delta)k`$ and let $`U`$ contain the others. On $`D[U]`$ the geometric mean of the two semidegrees at each vertex is at most $`(1+\delta)k`$. By [Harutyunyan and Mohar, Theorem 2.1](https://arxiv.org/pdf/1110.4896#page=4), when the maximum of these geometric means is at or above their absolute threshold, the number of acyclic colors needed on $`U`$ is at most

```math
 (1-2\delta)(1+\delta)k\le(1-\delta)k.
```

Below their threshold the number of colors is bounded by an absolute constant. Indeed, the minimum semidegree observation applied to a critical subdigraph bounds the dichromatic number by one plus the maximum geometric mean. The empty set requires no colors.

Using disjoint palettes on the two parts now shows that $`D[H]`$ requires at least $`\delta k`$ colors. In any oriented graph on at least $`2^{a-1}`$ vertices we can find an acyclic $`a`$-set. Complete to a tournament, choose any vertex and induct inside the larger of its in- and out-neighborhoods. With $`a=\lfloor(\log_2 k)/2\rfloor`$, repeatedly color such sets with fresh colors until fewer than $`2^{a-1}`$ vertices remain, then use one color per remaining vertex. This gives

```math
 \delta k\le |H|/a+\sqrt k,\qquad
 |H|\ge (\delta k-\sqrt k)a.
```

Every vertex has total degree at least $`2(k-1)`$, and each vertex of $`H`$ has more than $`2\delta k`$ additional incidences. Summing degrees and dividing by two yields the claimed bound, for instance with $`c=\delta^2/8`$ for large $`k`$.

The [balanced host comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/BALANCED.md) uses this term at $`e=\binom k2 k^2`$. See also the [review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md).
