# Reconstructing the exterior from the lines meeting a triangle and its neighbours

**Scope.** This is a necessary rigidity result for Conway's [Problem 2](https://oeis.org/A248380/a248380.pdf), still open in this note. The argument uses the two common-neighbour conditions in the whole graph. It assumes no graph automorphisms, no particular lattice minimum, no bound on a matrix rank and no restriction on the [group of transports](primitive.md). It does not prove that any of the required data can be realized.

**Proposition.** In a labelled strongly regular graph with parameters $`(99,14,1,2)`$, fix a triangle $`L`$ and let $`U`$ be the 36 neighbours off $`L`$ of its three points. The set of all triangles meeting $`L\cup U`$ uniquely determines the graph.

Equivalently, give the full neighbourhoods of the 39 vertices and, at each of them, give the mate pairing on its neighbours. There is at most one way to finish the 60 remaining rows. In particular, all transports between the given roots and around any squares are then unique, even those involving edges not in the input. The uniqueness is for full graph completions. The proposition does not assert uniqueness for a relaxation of the strongly regular graph equations.

## The given data

Every edge lies in exactly one triangle, called its line. The graph on the neighbours of a vertex is a matching. Partition $`U`$ according to the unique point of $`L`$ adjacent to each vertex. Each of the three parts has 12 vertices. In $`C=G[U]`$ there is a matching within each part and a perfect matching between each two parts. Indeed, a vertex of the first part and a point of the second on $`L`$ have two common neighbours, one on $`L`$ and the other in the second part.

Write $`W`$ for the remaining 60 vertices, $`E`$ for their adjacency matrix and $`S_v=N(v)\cap U`$ for $`v\in W`$. Let $`B`$ have rows the indicators of $`S_v`$. Each row has two ones in each part, by counting common neighbours with the three points of $`L`$. Thus $`E`$ has row sum eight. Two distinct rows of $`B`$ intersect in at most two places.

Let $`s_v`$ count edges in $`C[S_v]`$. This is a matching with at most three edges. Only cross-part edges can occur since the within-part edges already have a common neighbour on $`L`$. Hence

```math
 \sum_{v\in W}s_v\le 36 .
```

Here each of the 36 cross-part edges can have at most one third point in $`W`$. At $`v`$, exactly $`6-2s_v`$ of its neighbours in $`W`$ have their mates in $`U`$. That leaves exactly $`2+2s_v`$ neighbours in $`W`$ with no shared label in $`U`$. The given triangles specify all edges having a shared label, including the third point on each of their lines.

## A change at one vertex

Suppose two completions with exterior matrices $`E,E'`$ differ. Let $`R\subseteq W`$ be the set of changed rows and $`r=|R|`$. By symmetry all changed entries lie in $`R\times R`$. For $`v\in R`$, put

```math
 P=N_E(v)\setminus N_{E'}(v),\qquad
 Q=N_{E'}(v)\setminus N_E(v),\qquad t=t_v=|P|=|Q|.
```

Both sets are contained in $`R`$. Every member has its label set disjoint from $`S_v`$, so $`t\le 2+2s_v`$. With $`F=E-E'`$, subtracting the two block equations for $`A^2+A=12I+2J`$ gives

```math
 FB=0,\qquad (E+I)F+FE'=0 .
```

We use the equal-sum observation from [Yongxian Zhang's rank-four trade analysis](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/far-rank-four-trade.md). The sums of the indicator rows for $`P`$ and $`Q`$ are identical. Their inner product gives

```math
 6t\le M:=\sum_{p\in P,\ q\in Q}|S_p\cap S_q|\le 2t^2 .
```

Thus $`t\ge 3`$, forcing $`s_v\ge 1`$ and $`r\le 36`$. Define $`p_z=|N_E(z)\cap P|`$, $`q_z=|N_E(z)\cap Q|`$ for $`z\in W`$. For $`z\notin R`$ the second difference equation gives $`p_z=q_z`$ since columns $`z`$ are unchanged. If $`e`$ counts edges between $`P`$ and $`Q`$ in $`E`$, summing the common-neighbour equations over $`P\times Q`$ gives

```math
 e+\sum_{z\in W}p_z q_z=2t^2-M\le 2t(t-3).
```

If $`t=3`$, the two unions of exterior neighbourhoods of $`P`$ and of $`Q`$ are disjoint and both contained in $`R`$. The three members of $`P`$ all have neighbour $`v`$. After removing it, their seven-element neighbourhoods meet pairwise in at most one vertex. Their union with $`v`$ therefore has at least $`1+21-3=19`$ vertices. The three eight-element neighbourhoods from $`Q`$ meet pairwise in at most two vertices, giving at least $`24-6=18`$ more. This contradicts $`r\le 36`$. So $`t_v\ge4`$ throughout $`R`$.

## Counting how many neighbours can stay fixed

Write $`d=d_v=|N_E(v)\cap R|`$ and $`k_v=8-d_v`$. Then $`t\le d\le8`$. Since $`p_z=q_z`$ outside $`R`$, we obtain

```math
 \sum_{p\in P} k_p
 =\sum_{z\in W\setminus R}p_z
 \le \min\{4t,\ 2t(t-3)-e\}.
```

The first bound uses $`k_p\le 8-t_p\le4`$. To lower-bound $`e`$, count the two common neighbours of $`v`$ with each $`q\in Q`$ in the first graph. All lie in $`W`$ since $`S_v\cap S_q`$ is empty. A witness $`z`$ outside $`R`$ gives a triangle $`vqz`$ in the second graph, as its two incident edges are unchanged. Different $`q`$ require different such $`z`$, and each $`z`$ must be one of the $`2+2s_v-t`$ unchanged neighbours of $`v`$ without a shared label. The witnesses inside $`R`$ belong to $`P`$ or to the $`d-t`$ other neighbours of $`v`$ there. One such other neighbour covers at most $`t`$ incidences with $`Q`$. Two cover at most $`t+2`$, since their neighbourhoods overlap in at most two places. Consequently

```math
 e\ge e_0=\max\{0,\ 2t-\min(t,2+2s_v-t)-b(d-t)\},
 \qquad
 b(0)=0,\quad b(1)=t,\quad b(2)=t+2,\quad b(j)=2t\quad(j\ge3).
```

For clarity, the following table records the minimum of
$`t(8-d)-\min\{4t,2t(t-3)-e_0\}`$
over $`4\le t\le\min(d,2+2s_v)`$.

| $`s_v`$ | $`d=4`$ | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|
| 1 | 16 | 8 | 2 | −4 | −8 |
| 2 | 14 | 4 | −12 | −18 | −24 |
| 3 | 12 | 2 | −12 | −21 | −32 |

In every cell this gives both bounds

```math
 t_v k_v-\sum_{p\in P} k_p
 \ge 60-12d_v,\qquad
 t_v k_v-\sum_{p\in P} k_p
 \ge 52-14s_v-6d_v .
```

## Closing the count

The left sides sum to zero over $`v\in R`$, since the edges removed from the first graph form an undirected graph of degrees $`t_v`$. On the other hand,

```math
 \sum_{v\in R} d_v \le 3r+\frac{r^2}{12}.
```

Indeed, extend $`1_R-(r/60)1_W`$ by zeros to all vertices. It is orthogonal to the constants, so its adjacency Rayleigh quotient is at most three by the strongly regular graph equation. Expand and use the row sum eight of $`E`$.

The first lower bound now gives $`0\ge r(24-r)`$, so $`24\le r\le36`$. The second gives

```math
 0\ge 52r-14\cdot36-6(3r+r^2/12)
   =34r-504-r^2/2 .
```

This concave quadratic is positive at both 24 and 36 and hence throughout the interval. This contradiction proves the proposition.

## When the transport group is projective

Assume the [fixed cyclic transport](primitive.md) has its closed-walk group contained in $`\mathrm{PGL}(2,13)`$ in its degree-fourteen action. Give just the neighbourhoods of the 39 vertices, omitting the mate pairings. Fix a point $`x\in L`$. A choice of projective coordinates at $`x`$, up to a common projectivity, now suffices for **at most one** completion with this projective structure. There is also a direct reconstruction below.

Choose coordinates on $`N(x)`$ in which all the closed walks there act projectively. Carry them along one chosen path to each other vertex. In these coordinates every edge transport is projective, by closing that edge with the chosen paths. Recall that on crossing $`ab`$ with third point $`c`$, the rule sends $`b`$ to $`c`$, sends $`c`$ to $`a`$ and sends each other neighbour of $`a`$ to its other common neighbour with $`b`$.

Use paths within $`L`$ and then one edge out of $`L`$ to reach $`U`$. All their transports are given by the data, since every starting neighbour on these steps has a known neighbourhood. For $`w\in W`$ and $`u\in S_w`$, we know five preimages under $`T_{uw}`$. For $`v\in S_w\setminus\{u\}`$ they are

```math
 T_{uw}^{-1}(v)=
 \begin{cases}
 w & u\text{ adjacent to }v,
 \\ \text{the unique element of }(N(u)\cap N(v))\setminus\{w\}
   & \text{otherwise}.
 \end{cases}
```

The paths ending with $`uw`$ and $`u'w`$ therefore identify four common labels, the other members of $`S_w`$. A projectivity is determined by three distinct input-output pairs. Use one of the six paths as reference and align the other five to it, rejecting inconsistent labels. This locates all six members of $`S_w`$ in the coordinates at $`w`$, and specifies every $`T_{uw}`$ with its target expressed in those coordinates. In particular $`T_{uw}^{-1}(u)`$ is known. It is the mate of $`w`$ at $`u`$. This recovers the input of the proposition.

For a bound on the number of initial choices, write $`L=\{x,y,z\}`$ and consider the return along $`xyzx`$. It fixes $`y,z`$ and [has no other fixed direction](primitive.md#6-a-consequence-for-prisms). With $`y,z`$ at zero and infinity the return is multiplication by a unit of some order $`m\gt 1`$. Thus on the other twelve directions there must be $`k=12/m`$ cycles of length $`m`$. Put one specified further direction at one. Choose the multiplier, assign the other cycles to the remaining cosets of its cyclic subgroup, and choose the image of one representative per remaining cycle. The following are upper bounds, before checking the four-label alignments.

| Order $`m`$ | 2 | 3 | 4 | 6 | 12 |
|---|---:|---:|---:|---:|---:|
| Coordinate choices $`\varphi(m)m^{k-1}(k-1)!`$ | 3840 | 324 | 64 | 12 | 4 |

### Recovering actual adjacency from the aligned maps

Here is a way to find the exterior rows without trying graphs that might complete the recovered mate pairings. It also specifies what is needed for an arbitrary transport group if its maps are supplied separately.

First recover the maps $`T_{ur}`$ on edges within $`U`$. Two values are known from the third point, found by intersecting the known neighbourhoods. A third value comes from another neighbour in $`L\cup U`$, since $`u`$ has four such neighbours. This determines the map by projectivity. For the unconditioned version, take these maps and the aligned $`T_{uw}`$ as input. The latter specify the six labelled positions at $`w`$ and eight anonymous positions for its exterior neighbours. No names for these eight neighbours are assumed.

For every anonymous position at $`w`$, denote its unknown vertex by $`v`$. For each $`u\in S_w`$ look at its preimage $`r`$ under $`T_{uw}`$.

* If $`r=w`$, then $`v=T_{uw}^{-1}(u)`$ is identified.
* Otherwise $`w,r`$ are nonadjacent. Indeed a third point would map to $`u`$, which is labelled. The square rule gives $`T_{ur}(w)=v`$. Thus $`r`$ cannot be on $`L`$. If $`r\in U`$, this identifies $`v`$. If $`r\in W`$, join the position to the position $`T_{ur}(w)`$ at $`r`$.

Merge positions joined this way or given the same explicit name. Each class points to just one vertex in any completion. We show that the classes separate distinct vertices exactly. A class with no assigned name must contain positions at at least seven of the eight exterior neighbours of its target $`v`$. In fact each position at $`w`$ in this class has links to six distinct other neighbours of $`v`$. Repetition of $`r`$ would give $`w,r`$ three common neighbours, namely $`v`$ and two members of $`S_w`$. Also $`w,v`$ share no member of $`U`$, as that would give the first case. So the mate of $`w`$ at $`v`$ is in $`W`$ and cannot be one of the six nonadjacent link partners. If the class had seven positions then every one of their seven vertices would need the same eighth vertex as mate at $`v`$, impossible. Hence each unnamed class contains all eight positions for its target. Named classes for a given target were already merged, so they too contain all eight positions.

Make a matrix $`D`$ with rows indexed by $`W`$ and columns by classes, marking which vertices have a position in that class. In any completion $`D`$ is $`E`$ with its columns permuted. Consequently $`DD^\top=E^2`$ and the only possible output is

```math
 E=12I+2J-BB^\top-DD^\top .
```

The algorithm is a necessary reconstruction. Reject any failure of the stated sizes, label or map consistency and test any output against all 99 adjacency rows and the original input. The projective argument does not apply to the alternating and symmetric group cases. No candidate graph is supplied here.

[Source comparison, controls and limitations](cross-root-sources.md)
