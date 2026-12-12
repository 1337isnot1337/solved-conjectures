# Reduction to the last ten palettes for degree at least 104

Assume $d\ge104$ and suppose a completely balanced six-coloring of $K_N$, where $N=6d+1$, contains no two vertex-disjoint rainbow triangles with complementary palettes. We prove the reduction used in the [six-point proof](proof.md).

Call a palette **large** if no set of at most three vertices meets all its triangles. Every palette complementary to a large one is absent, since even one such triangle would provide a three-vertex cover. A palette that is not large has at most $9d^2$ triangles. Indeed, at a specified vertex there are three choices of the two incident colors and at most $d^2$ choices of the neighbors for each.

## Each color has a connected link

In the family of large palettes, the link of a color $x$ is the graph on the other five colors joining $y,z$ when $xyz$ is large. A disconnected link has a cut with sides of sizes $1,4$ or $2,3$ crossed by no edge. Merge the colors according to the singleton $x$ and the two sides. Each rainbow triangle of this three-coloring has one of at most four or six original palettes, respectively, all of which have covers of size at most three. Deleting their union $D$, of size $k\le12$ or $k\le18$ respectively, leaves a coloring with no rainbow triangle.

We rule out these deletions. We use [Gallai's partition theorem, Lemma 1.3](https://users.renyi.hu/~pach/publications/gallaicoloring031113.pdf) in the following form. A rainbow-triangle-free coloring of a complete graph of order at least two admits a partition into at least two parts, with each interface monochromatic and at most two colors used on the interfaces in total. The arguments adapt the repository's two grouped-color deletion bounds to small fixed covers.

First record a counting rule. Suppose the remaining vertices split into $m$ nonempty blocks such that a union of colors of original degree $r$ has all its remaining edges internal, and $mr=6d$. Each size $s_i$ is at least $r+1-k$. Put $a_i=r+1-s_i$. Then $\sum_i a_i=k+m-1$. Each vertex in block $i$ needs at least $\max(0,a_i)$ edges of this union to $D$, and $D$ has capacity at most $kr$. Hence

```math
kr\ge (r+1-k)(k+m-1),
\qquad r(m-1)\le(k-1)(k+m-1).
```

**Groups of degrees $d,d,4d$.** Call the colors $A,B,C$ in this order. Color $C$ must be on an interface in a Gallai partition, since otherwise every part has size at least $4d-k+1$. Say $A$ is absent between parts. Every part has size at least $d-k+1$, so the $B$ interfaces form a matching, as $2(d-k+1)>d$. Each part on such an interface has size at most $d$. Merge its endpoints for each matching edge. At least two blocks remain since one matched pair holds at most $2d$ vertices. All interfaces are now $C$ and each block has size at least $2d-k+1$, so there are at most three blocks.

If there are two, apply Gallai's theorem again in the larger one, of size $s\ge(N-k)/2>8d/3$. If $C$ is absent between its parts, then each part has size at least $s-2d$ by the internal $C$-degree and at most $d$ by an interface. There must be exactly three parts, since $2d<s$ and $4(s-2d)>s$. Two interfaces of the same color meet at a part, giving degree at least $2(s-2d)>d$ in that color. This is impossible. Thus $C$ occurs between parts. All surviving $A,B$ edges at vertices in this block lie inside it, so the same matching merger splits it into at least two blocks with only $C$ between them. In total there are now exactly three. The counting rule for $m=3,r=2d$ would give $4d\le11\cdot14$, impossible.

**Groups of degrees $d,2d,3d$.** Again write $A,B,C$ in this order. Color $C$ must occur on an interface, as otherwise every part has size at least $3d-k+1>2d$ and no interface color is possible. If $B$ is absent between parts, their sizes are at least $2d-k+1>d$ and all interfaces are $C$.

Otherwise $A$ is internal and all parts have size at least $d-k+1$. The graph of $B$ interfaces has maximum degree two since $3(d-k+1)>2d$. Each part has at most three $C$ neighbors since $4(d-k+1)>3d$. Thus there are at most six parts. If the $B$ graph is disconnected, merge each component to give only $C$ interfaces. If connected, it is a path or cycle.

* A cycle on $p$ parts has total size at most $pd$, by summing the $B$-degree bounds.
* A path on two, three or four parts has total size at most $4d$. For two parts each size is at most $2d$. For three the ends together have size at most $2d$ and so does the middle. For four use the two middle degree bounds on the alternating pairs.
* For a five-part path the first, third and fifth sizes are each at most $d+k-1$ by the constraints at the second and fourth parts. The second and fourth sizes sum to at most $2d$. The total is at most $5d+3k-3<N-k$.

Consequently the connected case has six parts, with $A$ internal. The counting rule would give $5d\le17\cdot23$, impossible. In the remaining case of all $C$ interfaces, each block has size at least $N-k-3d$, so there are exactly two. Each also has size at most $3d$ by the cross degree. Now $a_i=3d+1-s_i$ are positive integers of sum $k+1$, so $k\ge1$ and their squares sum to at most $k^2+1$. Counting edges in $A,B$ into $D$ gives

```math
3dk\ge\sum_i s_i a_i
\ge (3d+1)(k+1)-k^2-1,
\qquad 3d\le k(k-1)\le306,
```

contradicting $d\ge104$. Thus each link is connected.

## The four possibilities

No color belongs to every large palette. To see this, avoid a specified color. At each vertex at least $\binom{5d}{2}-5d^2/2$ pairs of the $5d$ remaining neighbors complete a triangle avoiding that color. Divide the sum by three, then subtract at most $5N\binom d2$ triangles with a same-color wedge in the remaining colors. This leaves at least $5Nd(d+2)/6$ rainbow triangles avoiding the specified color, more than the $90d^2$ possible if all ten such palettes were small.

Each of six connected links has at least four edges and each palette contributes three, so there are at least eight large palettes. There are at most ten by complementarity. The [finite enumeration](../erdos-pyber-tuza-rainbow-six-cycle/connected_palette_orbits.py) scans subsets of the twenty triples of sizes eight through ten. It checks complements, common colors and connectivity, then removes the orbit of each survivor under all color permutations. The representatives, with their labeled multiplicities, are

| Family | Multiplicity | Palettes |
| --- | ---: | --- |
| $D_9$ | 120 | 012 013 024 134 234 125 035 235 045 |
| $\mathcal A$ | 90 | 012 013 023 014 024 134 015 125 035 045 |
| $\mathcal B$ | 120 | 012 013 023 014 124 234 025 125 135 045 |
| $\mathcal C$ | 12 | 012 013 024 134 234 125 035 235 045 145 |

In every ten-palette case all other palettes are absent. In the nine-palette case the only possible palettes outside $D_9$ are $023$ and $145$, both small. Thus every palette lies in $\mathcal C$ with the possible exception of $023$, which occurs at most $9d^2$ times.

## Excluding the two other ten-palette cases and the nine-palette case

Use the independent infinite words of the [main proof](proof.md). Every prescribed tree on sampled words has independent uniform edge colors, by removing one leaf at a time. In particular a term of the form

```math
6L(F,c)-\sum_{h=0}^5 L(F,h)
```

has mean zero whenever $F$ is the complete coloring on some ordered roots and $c$ is the color from the first root to a fresh word.

**Family $\mathcal A$.** The [four-point checker](../erdos-pyber-tuza-rainbow-six-cycle/verify_star_leaf_A.py) starts with 48. For each of the 24 orderings $i,j,k,l$ it adds a star-table value on the colors from $i$ to $j,k,l$, and the centered term above on the rooted triangle $i,j,k$ with fresh color $c_{il}$. The tables minimize the keys under the symmetries stated in the checker. The mean is $-3188/3$ by uniformity on stars and centering. Yet direct enumeration of all $6^6$ colorings gives minimum 16 over the 14,172 allowed ones. This excludes $\mathcal A$.

**Family $\mathcal C$ with at most one additional palette.** Use the [five-point checker](../erdos-pyber-tuza-rainbow-six-cycle/verify_five_palette_certificate.py) and [fixed coefficient file](../erdos-pyber-tuza-rainbow-six-cycle/five_palette_certificate_C.py). The score starts at $120\cdot33$. For each of the 120 orderings it adds three tree entries, one for each tree shape on five vertices, and a centered leaf entry using the first four vertices as roots. Missing entries are zero. Tree keys minimize the edge-color tuple over tree automorphisms and color permutations preserving $\mathcal C$. Leaf keys minimize the ordered root coloring, marked vertex and new color jointly over root permutations and these same color permutations.

For each ordering $i,j,k,l,m$ and each permutation $\sigma$ preserving $\mathcal C$, also subtract

```math
720\,\mathbf 1_{\{\sigma(c_{ij})=0\}}\,
v(\sigma(c_{ik}),\sigma(c_{jk}))\,
v(\sigma(c_{il}),\sigma(c_{jl})).
```

Here $v$ is the supplied vector in lexicographic order on pairs fitting beside color 0 under $\mathcal C$, extended by zero to every other pair. Given the words at $i,j$, the two factors involving $v$ are independent and identically distributed. Their conditional product mean is a square. Hence the entire score has mean at most that of the constant and tree terms, which the checker computes as $-164735/9$.

For a five-point coloring with at most one distinct palette outside $\mathcal C$, let $b$ count triangles of that exceptional palette. The extended integer check gives

```math
S_5\ge72-699516\,b.
```

It starts with all $6^6$ ordered four-point colorings, retaining a canonical restriction under vertex and color permutations. It appends all $6^4$ stars to each representative. Choosing the least of the five possible four-point restrictions, with the least star over all maps realizing that restriction, retains one representative per orbit. The score and $b$ are invariant by construction. There are 551 representatives with $b=0$ and 2,196 with a single extra palette. The verifier checks the minimum and the largest required penalty per exceptional triangle using integers.

In the nine-palette case the probability that a sampled triple has palette $023$ is at most

```math
\frac{6\cdot9d^2}{N^3-N}\lt\frac{1}{4d}.
```

Indeed the first nonconstant column of the three words is uniform on the $N^3-N$ nonconstant ordered triples of letters. To have three different colors it must list the three vertices of a base triangle in some order. In the ten-palette $\mathcal C$ case there is no exceptional triple. Thus in both cases $\mathbb E b\le10/(4d)$ and

```math
\mathbb E S_5\ge72-\frac{1748790}{d}
\gt-\frac{164735}{9}
```

for $d\ge104$, a contradiction. Only $\mathcal B$ remains, as required.
