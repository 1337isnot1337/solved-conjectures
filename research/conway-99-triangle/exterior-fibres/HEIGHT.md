# Oriented cuts of a triangle shell

**Unconditional restrictions in a hypothetical Conway graph, 12 December 2026.** Given anticomplete triangles $T,L$, colour the 36 neighbours of $T$ according to whether they see $L$. There is an orientation of the cubic shell with indegree one on the 18 points that do, two on the 18 that do not. In particular, **every monochromatic component contains at most one cycle**. Components with a cycle use at most ten vertices in total on the first side and eleven on the second. This is required for each of the [exterior triangles](OPPOSITE.md), with the orientation allowed to vary. The proof covers both translated lattice minima, disconnected shells and prisms.

## A bound at height three

Write $`Q=3I-A`$, $`Q[y]=y^\mathsf TQy`$, $`s(y)=\sum_i y_i`$ and $`\kappa=\mathbf1/11`$. Then $`Q^2=7Q+2J`$, $`Q\kappa=-\mathbf1`$ and $`Q[\kappa]=-9`$. The vector $`u=\kappa-\mathbf1_T`$ has $`Q[u]=0`$ and $`s(u)=6`$. The entries of $`h=-Qu`$ are two on $T$, zero on its shell and one on the 60 exterior vertices.

For **every integer vector** $y$ of height $`h^\mathsf T y=3`$ we have

```math
Q[y]+s(y)\ge 6.
```

Indeed $`\chi=\kappa-2y`$ is $Q$-orthogonal to $u$ and satisfies

```math
Q[\chi]=-9+4(Q[y]+s(y))\equiv7\pmod8,
```

since $`Q[y]\equiv s(y)\pmod2`$. Add an integral multiple of $`2u`$ to $\chi$ to make its sum $t$ lie in $`[-5,5]`$, possible since that sum was odd. Both the orthogonality and $`Q[\chi]`$ are unchanged. Also $`b=Q\chi`$ still has odd integral entries. Thus

```math
99\le b^\mathsf T b=7Q[\chi]+2t^2.
```

If $`Q[\chi]\le7`$, equality is forced with $`\lvert t\rvert=5`$ and all entries of $b$ of absolute value one. But $`\mathbf1_T^\mathsf T b=\kappa^\mathsf T b=-t`$ is impossible on three points. Hence $`Q[\chi]\ge15`$, proving the bound. No embedding into a larger lattice is needed.

## The orientation

Write $U$ for the shell and $`X=U\cap N(L)`$. The indicator of $L$ attains equality. Test $`y=\mathbf1_L\pm\mathbf1_S`$ for arbitrary $`S\subseteq U`$. Writing $`e(S)`$ for the induced edge count gives

```math
e(S)+\lvert S\cap X\rvert\le2\lvert S\rvert,\qquad
e(S)-\lvert S\cap X\rvert\le\lvert S\rvert.
```

Equivalently the imbalance of the two colours on $S$ is at most the size of its edge boundary in the shell. Make one slot per vertex of $X$ and two per vertex of $`U\setminus X`$. There are 54 edges and 54 slots. Assign each edge to a slot of an endpoint. For any set of edges with endpoints $S$, the first inequality supplies at least as many available slots as edges. Hall's theorem gives the assignment. Orient into the assigned endpoint. Each component in $X$ has at most as many edges as vertices by counting indegrees. On the other side count outdegrees.

More generally, for $L$ any exterior three-set, replace $`\lvert S\cap X\rvert`$ by the number of edges between $S$ and $L$ and add $`3-e(L)`$ to both right sides. This follows by the same substitutions.

## Restrictions inside the intersection

For $`S\subseteq X`$, set $`k=\lvert S\rvert`$, $`z=\mathbf1_T+\mathbf1_L+\mathbf1_S`$ and $`b=Q(3\kappa-2z)`$. The preceding norm argument has a useful exact version. Since $`Q[z]=6-k-2e(S)`$, expansion gives

```math
\sum_v\frac{b_v^2-1}{8}=7(k-e(S))+(k-7)(k-8)+1.
```

Indeed the squared form on $`3\kappa-2z`$ equals $`15+8(k-e(S))`$ and its coordinate sum is $`15-2k`$. For $`v\in S`$ the entry $`b_v=2\deg_S(v)-5`$. The same formula holds on $`T\cup L`$. On $`X\setminus S`$ the entry is $`2\deg_S(v)+1`$.

In particular a connected unicyclic induced subgraph on seven or eight points has at most **one** edge to the rest of $X$. If a degree-one vertex occurs, that component is already isolated from the rest of $X$. Each of the six anchors meets the set in two or three points, except possibly one anchor meeting it in one or four. These statements follow since the total defect is one, every term is a nonnegative integer, and each point off $S$ in $X$ contributes at least its degree into $S$.

In fact **at most ten vertices of $X$ lie in components with a cycle**. Take $S$ to be the union of those components, so $`e(S)=k\le14`$ by [the defect bound](OPPOSITE.md). Translate $`3\kappa-2z`$ by $`2u`$. Its squared form stays 15 since $`3\kappa-2z=\kappa-2(\mathbf1_L+\mathbf1_S)+2u`$. Its sum becomes $`27-2k`$. The total defect of the new field $`b'=b-2h`$ is

```math
\sum_v\frac{(b'_v)^2-1}{8}=(k-13)(k-14)+1.
```

Let $P,R$ be the 18 points meeting only $T$, only $L$ respectively, outside both triangles. In the cubic shell of $L$, the number of edges from $S$ to $R$ is $`3k-2k=k`$. At least $`18-k`$ points of $R$ therefore have no neighbour in $S$. Each has $`b'_v=-3`$. At $`k=12,13,14`$ this exceeds the respective budgets $`3,1,1`$. At $`k=11`$ it uses the whole budget of seven. Then each vertex of $T$ would have $`b'_v=2\deg_S(v)-9=\pm1`$, requiring at least twelve incidences with $S$ when there are eleven.

On the other side **at most eleven vertices of $P$ lie in components with a cycle**. Take $S$ to be their union, $`k=\lvert S\rvert=e(S)\le14`$. Here $`y=\mathbf1_L-\mathbf1_S`$ attains the height-three bound. Use $`\chi=\kappa-2y-4u`$ of sum $`2k-21`$ and squared form 15. Its field $`Q\chi`$ has total defect $`(k-10)(k-11)+1`$. Each $`v\in R`$ has entry $`5-2\deg_S(v)`$ and contributes at least $`\deg_S(v)-3`$. Each point $p$ of $P$ has six neighbours in $`X\cup R`$, and the number of edges from $S$ to $X$ equals $k$ by cubicity. Hence

```math
(k-10)(k-11)+1\ge5k-54,
```

excluding $`k=12,13,14`$. For $`k=11`$ equality requires seventeen points of $R$ with three neighbours in $S$ and one with four. The entries on $S$ equal $`5-2\deg_S(v)`$ and have absolute value one, so the components there are cycles without trees attached.

## An integer test retaining all six anchors

Now allow $`d\in\{0,1,2\}`$ edges between disjoint triangles. Put $`H=T\cup L\cup X`$ with $X$ all points outside the triangles meeting both. The cross edges are a matching. Summing the common-neighbour quotas of the nine cross pairs gives $`18-d`$ incidences. The matched endpoints inside the triangles supply $`4d`$, leaving $`18-5d`$ points of $X$. Let $M$ be the adjacency induced on $H$. Put

```math
G=12I+2J-M-M^2,\qquad a=14\mathbf1-M\mathbf1.
```

Each outside vertex sees at most one of the six anchors. Its cell is that anchor or a seventh cell if none. The cell sizes are $`n_i=a_i`$ for anchors and $`n_7=99-\lvert H\rvert-\sum_{i=1}^6 n_i`$. Let $w$ be any integer weight vector supported on $X$ and put $`s_i=(Gw)_i`$ for anchors and $`s_7=a^\mathsf T w-\sum_{i=1}^6 s_i`$. For $`s=nq+r`$ with $`0\le r\lt n`$ put $`F(n,s)=nq^2+(2q+1)r`$. Necessarily

```math
w^\mathsf T G w\ge\sum_{i=1}^7 F(n_i,s_i).
```

Indeed if $B$ is adjacency from $H$ to its outside, $`BB^\mathsf T=G`$, $`B\mathbf1=a`$. The entries of $`B^\mathsf T w`$ sum to $s_i$ on cell $i$. Their squares sum to at least $`F(n_i,s_i)`$ there since $`(t-q)(t-q-1)\ge0`$ for integral $t$. Equality requires all entries in each cell to be its two rounding values. Thus for **nonnegative** weights, if equality holds and $`G_{ij}>0`$ for an anchor $i$, then $`w_j\le\lceil s_i/n_i\rceil`$.

## A finite comparison

The selected disjoint-triangle patterns in a trial lift from [c9911](https://github.com/1337isnot1337/solved-conjectures/pull/1963) include the following failures. Another lift can change the supports.

| Cross edges | Patterns tested | Patterns excluded here | Excluded multiplicity |
| ---: | ---: | ---: | ---: |
| 0 | 186 | 12 | 155 |
| 1 | 463 | 20 | 85 |
| 2 | 62 | 4 | 17 |

The [certificates](weights.txt) give the source line, multiplicity, $d$, gap (left side minus right side), edges within $X$ and nonzero weights as a multiset. Use zero-based anchors 0 through 5, the first triangle followed by the second. The first $d$ positions are matched in order. Fill the remaining cross-pair quotas in lexicographic order, numbering the fresh points from 6. The file uses one-based source line numbers.

Of the 36 certificates, 35 have negative gap with binary weights. In line 328 the gap is zero with weight two on sites 14 and 17. The cell with anchor 3 has total four on eight points, yet $`G_{3,14}=1`$. This contradicts the equality condition. In line 147 the ten sites 7, 9, 10, 12, 13, 16, 17, 18, 20, 22 span eleven edges, also contradicting the orientation theorem.

Run `python3 check_height.py` in this directory to [replay](check_height.py) the 36 certificates. An optional argument gives the path to the original weighted file with SHA-256 `2bfe41fb58020a5e035ded7ada6ae2b286b2d192650dab37e53a52625a2b8eaa` for a further line-by-line comparison. The check does not certify feasibility of any other pattern or exclude all possible integer counts. See [sources and scope](SOURCES.md).
