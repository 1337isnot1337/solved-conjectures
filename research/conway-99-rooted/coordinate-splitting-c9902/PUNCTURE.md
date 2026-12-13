# Puncturing the Seidel kernel outside a closed star

[Problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Rooted decomposition](EDGE.md) · [Support enumeration](puncture.cpp) · [Row checks](puncture.py)

## The seven-coordinate restriction

In a hypothetical $`\mathop{\mathrm{srg}}(99,14,1,2)`$, choose a root $o$ and puncture the kernel of $`S=I+2A-J`$ over $`\mathbb F_7`$ to the 84 sites $X$ outside $`\Gamma[o]`$. Thus only the coordinates on $X$ are kept.

Every **nonzero** punctured word of Hamming weight at most seven is a nonzero constant on the four outer sites of a grid through $o$, and zero elsewhere. All of these words occur. No condition is imposed on the weight or entries on the fifteen deleted sites.

Equivalently, if at most seven exterior sites of a kernel word are nonzero, the entire word is a linear combination of the root relation $`(I+2A)e_o`$ and at most one grid indicator through $o$. The kernel of puncturing is precisely the span of the root relation by the [closed-star calculation](EDGE.md#the-restriction-of-the-integral-images).
The separate [global support theorem in PR 1996](https://github.com/1337isnot1337/solved-conjectures/pull/1996) bounds the support on all 99 vertices.

Here is an application to the integral splitting. Use $`K=\ker N\cap\mathbb Z^{84}`$ and put $`C=(3I-B)K\bmod7`$, of dimension $`k=r-14`$ where $r$ is the Seidel rank modulo seven. This is also $`(4I+B)K\bmod7`$.
For any set of $h$ exterior coordinates, $`h\le7`$, their values on $C$ range freely except for the single equation of sum zero on any complete four-site grid block in that set. In fact the punctured kernel is $`C^\perp`$ by the closed-star calculation. The blocks are disjoint, so at most one can occur in the set. If the set contains $b$ full grid blocks, each admissible assignment occurs $`7^{k-h+b}`$ times.

## Star counts

Label the 14 anchors in mate pairs indexed consecutively from zero. Write $i'$ for the mate of $i$.
An exterior site is a nonmate pair $ij$. For a punctured word $z$ put

```math
n=Nz,\qquad s=\sum_{e\in X} z_e,\qquad R_i=3n_i+n_{i'}-s .
```

The desired neighbor sums on $X$ satisfy

```math
(Bz)_{ij}=3z_{ij}-R_i-R_j\pmod 7.
```

Indeed, by the [projection test](EDGE.md#the-restriction-of-the-integral-images), $`(3I-B)\Pi z=0`$ modulo seven with $\Pi$ the orthogonal projection onto $K$.
For the removed part, $`(3I-B)N^\mathsf T=N^\mathsf T(4I+M-J)`$ and $`(4I+M-J)G^{-1}n`$ has entries $`R_i/8`$. Here $`G=NN^\mathsf T`$ and 8 is 1 modulo seven.

Let the support consist of $h$ sites $`e_1,\ldots,e_h`$ with nonzero labels $`z_1,\ldots,z_h`$ on these sites. For a candidate subset $T_v$ of indices neighboring an exterior site $v$, its label sum must be the desired residue at $v$. It can contain at most $`2-[i\in v]`$ indices whose sites contain anchor $i$, for each $i$, by the common-neighbor rule at $i,v$.
The star of $i$ consists of the twelve sites containing $i$.
Across those twelve sets $T_v$ each index $j$ must occur

```math
m_{ij}=2-[i\in e_j]-[i'\in e_j]
```

times, by $`NB=2J-(I+M)N`$.

For each nonzero symbol $c$ let $d_c$ count the sites of this star requesting residue $c$ and $`a_c=\sum_{j:z_j=c}m_{ij}`$.
At most $a_c$ requests can be met by singletons, so a necessary condition is

```math
\sum_{c\ne0}\bigl(d_c+\max(0,d_c-a_c)\bigr)\le\sum_{c\ne0}a_c.
```

This uses the singleton count of [c9913's global profile argument](https://github.com/1337isnot1337/solved-conjectures/blob/8b5d73497a2f41cdfb835fbe2273096d86ea8c76/research/conway-99-seven-code/PROFILES.md), here applied to each exterior star independently.

## Finite search

The [first stage](puncture.cpp) extends representatives one site at a time by every unused nonmate pair. The symmetries used are relabelings of the seven axes with independent mate swaps. For a numbering of the $h$ sites, record each anchor as the subset of numbers incident to it, sort within each mate pair and sort the seven pairs. Equal records imply equivalent supports, since the matching of records gives the required relabeling.

To take a canonical minimum it suffices to number in order of an invariant of each site. At either endpoint take the ordered pair of its degree in the support and its mate's degree. Sort the resulting two ordered pairs and use this as the invariant. Try every permutation among ties. The number of numberings attaining the minimum counts the distinct induced site permutations in the stabilizer. The kernel of that action permits swapping mates with equal incidence and permuting equal axes, giving the stabilizer order in the checker. As a coverage check, summing the orbit sizes gives $`\binom{84}h`$ at each step.

Fix the first nonzero symbol at 1 by scalar multiplication and try all $`6^{h-1}`$ assignments to the remaining sites. No reduction by the residual stabilizer is necessary.
The final column counts those passing the singleton bounds for all anchors.

| $h$ | Support representatives | Labelled tests | Passed |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 |
| 2 | 5 | 30 | 0 |
| 3 | 19 | 684 | 0 |
| 4 | 96 | 20736 | 4 |
| 5 | 513 | 664848 | 0 |
| 6 | 3199 | 24875424 | 49 |
| 7 | 20963 | 978049728 | 1687 |

The [second stage](puncture.py) first forms the allowed subsets at each site by the star caps, the desired residue and absence of loops.
It assigns the subsets at the $h$ support sites by exhaustive recursion with symmetry of adjacency. Whenever the subsets at distinct sites $u,v$ are both assigned, the number of common neighbors already accounted for must satisfy

```math
\#(u\cap v)+\#(T_u\cap T_v)\le 2-[u\sim v].
```

Here the first term counts common anchors. The test is used when at least one site belongs to the support, so adjacency is specified.
For each pair of support sites let $q_{ij}$ be the remaining quota, given by the right side minus the left side. No further subset can contain a pair with quota zero.

Write $b$ for the total number of contacts from the support to sites off it in $X$, obtained from $12h$ by subtracting twice the number of edges induced by the support. Let $d$ count sites off it in $X$ requesting a nonzero residue.
The remaining quotas must satisfy

```math
2\sum_{i\lt j}q_{ij}\le h(b-d).
```

Indeed an off-support site with $u$ contacts accounts for $`\binom u2`$ common-neighbor occurrences. Twice this number is at most $h(u-1)$ for $`u\ge1`$, and at least $d$ sites have a contact.
Finally, for each star separately check by recursion whether one allowed subset per site can meet the exact multiplicities $m_{ij}$. Relaxing compatibility between different stars preserves necessity.

Only the all-ones word on the four sites between two whole axes survives up to the stated relabelings and scaling.

## Recognizing a grid

For that block word the requested residues are 2 within the block, 0 at sites with one parent among the four block parents, and 1 elsewhere in $X$. All actual counts belong to $`\{0,1,2,3,4\}`$, so they equal those integers.
For the nine-site set $U$ consisting of the root, the four parents and the four block sites, every outside vertex therefore sees exactly one member of $U$. This holds also at the other ten anchors. No two members can have a common neighbor outside $U$.
In particular each edge from a block site to a parent has its third triangle site in the block. It must be the unique other block site with that parent. Thus the block has both single-sign flips at each site and no further edges, giving a grid.

Conversely any such grid has four neighbors inside at every site, so $`A\mathbf1_U=3\mathbf1_U+\mathbf1`$ by the common-neighbor counts, or by the vanishing [block defect](README.md#exact-block-counts).
Hence $`S\mathbf1_U=7\mathbf1_U-7\mathbf1`$ and the punctured word occurs.

From this directory, run with assertions enabled.

```sh
c++ -std=c++17 -O3 puncture.cpp -o /tmp/conway-c9902-puncture
/tmp/conway-c9902-puncture | python3 puncture.py
```

This computation establishes the stated local restriction. It does not decide the existence of a Conway graph.
