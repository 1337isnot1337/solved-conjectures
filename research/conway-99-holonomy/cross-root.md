# Aligning cyclic transports through different roots

**Partial result for [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf).** Fix a triangle $`L`$ in a labelled strongly regular graph with parameters $`(99,14,1,2)`$. The input consists of the neighbourhoods of the 39 points on or adjacent to $`L`$. No line pairings at these points are supplied.

The projective transport cases give a short list of candidate exterior graphs. [The frame comparison](frame-rigidity.md) shows there can be at most one projective completion on this list. The argument uses no graph automorphisms and no choice of lattice minimum. It requires the actual neighbourhood data and does not produce such data. The unrestricted existence question remains open here.

## Input

Every edge lies in exactly one triangle, called its line. The graph on the neighbours of a vertex is a matching, with the endpoints of an edge called mates. Write $`U`$ for the 36 neighbours off $`L`$ of its three points. Each has a unique neighbour on $`L`$, and three neighbours in $`U`$. Indeed, it has a mate in its own part and one common neighbour off $`L`$ with each of the other two points on $`L`$.

Write $`W`$ for the remaining 60 vertices and $`E`$ for their unknown adjacency matrix. The given data determine all six-element sets $`S_w=N(w)\cap U`$ for $`w\in W`$. Each point of $`L`$ has two common neighbours with $`w`$, giving two members of $`S_w`$ in each part. Let $`B`$ have rows the indicators of $`S_w`$. Then $`E`$ has row sum eight. [The row-pruning result of c9906](https://github.com/1337isnot1337/solved-conjectures/pull/1961) reconstructs the graph given additional mate pairings at shell points. Here we derive the missing pairings in a specific group case and recover the graph directly from transports.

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

The paths ending with $`uw`$ and $`u'w`$ therefore identify four common labels, the other members of $`S_w`$. A projectivity is determined by three distinct input-output pairs. Use one of the six paths as reference and align the other five to it, rejecting inconsistent labels. This locates all six members of $`S_w`$ in the coordinates at $`w`$, and specifies every $`T_{uw}`$ with its target expressed in those coordinates. In particular $`T_{uw}^{-1}(u)`$ is known. It is the mate of $`w`$ at $`u`$. This recovers all the mate pairings required by the row-pruning result.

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
