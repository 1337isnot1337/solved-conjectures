# Regular graphs of girth at least six and line diameter at most three

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Earlier layer method](RADIAL.md) · [Source screen](SOURCES.md) · [Checks](check_girth_six.py)

**Theorem.** Let $`G`$ be a finite connected simple $`d`$-regular graph of degree $`d\ge3`$. Suppose $`G`$ has girth at least six and the diameter of its line graph is at most three. Then $`G`$ is the incidence graph of a projective plane of order $`d-1`$ or the odd graph $`O_4`$. Conversely both kinds of graphs qualify.

In particular the projective-plane count $`d(d^2-d+1)`$ is exact in this class with the sole exception of $`O_4`$, which has 70 edges in place of 52. This is a partial result toward [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4). There is no assumption of distance-regularity. The truncated Witt graph, for which the proposed coefficient is attained, has 5-cycles.

## The layers at a vertex

The first observations specialize the [layer argument](RADIAL.md) to diameter three. Write $`N(x)`$ for the neighborhood of $`x`$. For any two edges, some pair of endpoints has distance at most two. Hence the diameter is at most four. If $`x,y`$ have distance four, fix $`v\in N(y)`$. For every $`u\in N(x)`$ we need a two-step path from $`u`$ to $`v`$. The middle vertices must be distinct since two paths using the same one would yield a 4-cycle through $`x`$. None is $`y`$. This exceeds the degree of $`v`$, proving diameter at most three.

In the bipartite case each two vertices on a side have a unique common neighbor by the diameter and girth. These are the point and line axioms, with the required nondegeneracy since $`d\ge3`$. Indeed, there are $`d^2-d+1`$ vertices per side and, given three noncollinear points, the three joining lines cover only $`3d-3`$ points. Conversely the incidence graph of such a plane has the required properties.

Assume henceforth that $`G`$ is nonbipartite. Let $`S_x`$ consist of $`x`$ and its second layer. This is an independent set of size $`w=1+d(d-1)`$ by girth. For a vertex $`y`$ at distance three from $`x`$ let $`c(x,y)`$ count shortest paths between them. It counts the neighbors of either end closer to the other, by uniqueness at distance two.

If $`yz`$ is an edge within the third layer at $`x`$, then

```math
c(x,y)+c(x,z)=d.
```

In fact the neighbors of $`x`$ must be within distance two of $`y`$ or $`z`$ by the line diameter, and none can be within two of both by girth. Joining shortest paths to $`y,z`$ across their edge gives a 7-cycle. The odd closed walk cannot fold since there is no shorter odd cycle. Every such 7-cycle is isometric, since shortcutting an arc of length at most three would give a cycle of length at most five. For a cyclic labeling $`v_i`$ of this cycle put $`c_i=c(v_i,v_{i+3})`$. The preceding identity gives $`c_i+c_{i+4}=d`$ for every $`i`$ modulo seven. Thus both summands are $`d/2`$.

Write $`T_x`$ for the nonisolated vertices of the graph induced outside $`S_x`$, and $`F_x`$ for its isolated vertices, including $`N(x)`$. There are no edges from the first to the third layer. Thus $`T_x`$ is nonempty by nonbipartiteness, $`d=2m`$ is even and $`T_x`$ induces an $`m`$-regular graph. We have

```math
|N(y)\cap S_x|=
\begin{cases}
0 & y\in S_x,
\\ d & y\in F_x,
\\ m & y\in T_x .
\end{cases}
\tag{1}
```

For $`u\in N(x)`$ the set $`S_u`$ is disjoint from $`S_x`$ and contains $`F_x`$. Indeed every third-layer vertex in $`F_x`$ has all $`d`$ paths to $`x`$. Each edge in $`T_x`$ has exactly one end in $`S_u`$ by the line diameter and independence. Hence each connected component of $`T_x`$ is bipartite with equally large sides, and $`S_u`$ selects one whole side of each. In addition, each vertex of $`T_x`$ lies in exactly $`m`$ of those $`S_u`$ by counting its paths to $`x`$.

Set $`n=|V(G)|`$. Since $`w=|F_x|+|T_x|/2`$ we have

```math
M:=|T_x|/2=n-2w,\qquad f:=|F_x|=w-M,\qquad
M\le w-d=(2m-1)^2.
\tag{2}
```

## The size of one component

Let $`A,B`$ be the sides of a component of $`T_x`$, of common size $`a`$. Exactly $`m`$ neighbors $`u`$ of $`x`$ have $`A\subseteq S_u`$. For each such $`u`$ every vertex of $`A`$ is adjacent to exactly one of the $`2m-1`$ vertices in $`N(u)\setminus\{x\}`$. Thus the latter vertices partition $`A`$ by adjacency, allowing empty parts.

Count unordered pairs from $`A`$ sharing a neighbor. Each vertex of $`B`$ contributes $`\binom m2`$ pairs. Each of the $`m`$ partitions contributes at least $`a(a/(2m-1)-1)/2`$ by Cauchy–Schwarz. The centers of all these counts are distinct since the second-layer branches are disjoint. No pair is counted twice by girth. Consequently

```math
a-1\ge m(m-1)+m\left(\frac a{2m-1}-1\right),
\qquad a\ge (m-1)(2m-1).
\tag{3}
```

In particular for $`m\ge3`$ there are at most two components by (2).

## Counting equal rows

Partition the vertex set into classes of equal sets $`S_y`$. If a class has three distinct members, their neighborhoods have union of size at least $`3d-3`$ since two vertices share at most one neighbor. This union lies inside their common set $`F_y`$, which is determined by $`S_y`$. It follows that for $`f\le 2d-1`$ every class has at most two members.

A pair in a class is at distance two, and therefore appears in exactly one neighborhood. Thus when $`f\le 2d-1`$ there are at most $`n/2`$ occurrences of such pairs in neighborhoods in the entire graph. Some vertex $`x`$ must have all its neighbors in distinct classes.

If $`m\ge3`$, at each vertex the neighbors lie in at most four classes by the two-component bound and the description of $`S_u`$ by choices of sides. Since $`d\ge6`$ this excludes $`f\le2d-1`$. By (3) two components at any vertex would give

```math
f\le w-2(m-1)(2m-1)=2d-1 .
```

Hence every $`T_x`$ is connected. For $`m=2`$ and $`f\gt2d-1`$ the same connectedness follows directly from (3).

## Why connected last-layer graphs are impossible here

Suppose every $`T_x`$ is connected. Form a graph on the classes of equal rows, with edges induced by adjacency in $`G`$. No class has an internal edge since $`S_x`$ is independent. For all representatives of a class, the two possible neighboring rows are exactly $`F_x`$ together with one side of $`T_x`$. Each occurs $`m`$ times at **each** representative. The class graph is therefore connected and 2-regular, so it is a cycle. Its length is odd, since an even cycle would make $`G`$ bipartite.

Every two classes two steps apart on the cycle have representatives at distance two, by taking neighbors of a vertex in the intervening class on both sides. By symmetry and equality of rows, every pair of representatives of these two classes is then at distance two. This excludes a triangle. It excludes a 5-cycle as well, for the two classes two steps away from a given class would be adjacent but both contained in one independent row. The diameter bound leaves a 7-cycle.

From a fixed vertex, two-step walks forward on the cycle reach exactly $`m^2`$ distinct vertices by girth, necessarily the entire class two steps forward since there is only one intervening class. Thus all classes have size $`m^2`$. But two-step walks back to the starting class reach exactly $`2m(m-1)`$ vertices other than the start, also the entire remainder of the class. This gives $`m^2-1=2m(m-1)`$, contrary to $`m\ge2`$.

## Degree four

Only $`m=2`$ with $`4\le f\le7`$ remains. Then $`w=13`$ and $`6\le M\le9`$. Choose $`x`$ with four distinct neighboring rows, as above. There must be at least two components. If $`M\lt9`$ there are exactly two by (3), and all four choices of sides occur.

For vertices $`u,v`$ at distance two, (1) implies

```math
|S_u\setminus S_v|=m|N(v)\cap T_u|.
\tag{4}
```

Indeed count walks of length two from $`v`$ into $`S_u`$. There are $`d`$ ending at $`v`$ and one to each other member of $`S_u\cap S_v`$. No neighbor of $`v`$ belongs to $`S_u`$ by independence. So (1) gives the same count as $`d^2-m|N(v)\cap T_u|`$.

Taking neighbors $`u,v`$ of $`x`$ with choices differing on only one component shows that each component side size is even by (4). They are both at least three by (3). Therefore $`M\lt9`$ requires $`M=8`$ and $`f=5`$.

Write $`A`$ for adjacency and $`S=A^2-3I`$ for the matrix of the rows $`S_x`$. At $`f=5`$ the symmetric relation $`y\in F_x`$ consists of adjacency plus a perfect matching $`R`$, since the third-layer pairs with four paths are symmetric. With $`J`$ the all-ones matrix, (1) gives

```math
2R=AS+2S-2J-2A=A^3+2A^2-5A-6I-2J .
```

In particular $`A`$ commutes with $`R`$. The rational $`(-1)`$-eigenspace of $`R`$ has dimension $`n/2=17`$ and is orthogonal to the constants. The restriction of $`A`$ to this space is annihilated by $`X^3+2X^2-5X-4`$. This cubic is irreducible over the rationals by testing the possible integer roots $`\pm1,\pm2,\pm4`$. Hence the dimension must be a multiple of three, a contradiction.

This leaves $`M=9`$ and $`f=4`$. Every third-layer vertex has exactly two shortest paths, so the graph is distance-regular with intersection array $`\{4,3,3;1,1,2\}`$ by girth and (1). This array [uniquely determines the odd graph](https://aeb.win.tue.nl/drg/graphs/Odd.html) on triples of a seven-element set, two triples adjacent if disjoint. Conversely it has girth six by the array and line diameter at most three by [Kumar, Mohar and Pragada, Lemma 3.1](https://arxiv.org/pdf/2607.02698v1#page=9).

## Verification and scope

This is a written proof by OpenAI Codex for Cinna Davis's collection, without independent mathematical review or Lean verification. The [finite checks](check_girth_six.py) test the layer identities, component count and exceptional examples. The proof is independent of those checks. The [source screen](SOURCES.md) was supplemented on 12 December 2026 with searches for regular graphs of girth six, line diameter three, odd graphs and projective planes. No exact classification was found in that bounded search. The result leaves irregular graphs and graphs with short cycles outside its scope.
