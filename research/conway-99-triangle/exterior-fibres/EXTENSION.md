# Retaining a vertex outside the two triangles and their common sites

**Five induced counts, 12 December 2026.** In a hypothetical Conway graph write $C_i$ for the unlabelled induced count at zero-based index $i$ in the [Davis catalogue](PAIRS.md). We have

```math
C_{505551}+C_{512180}
\ge C_{507427}+C_{502504}+C_{511498}.
```

This tests information lost when all five additional vertices are required to meet both triangles. A trial vector passing the [earlier four-term inequality](PAIRS.md) violates this one by 28. Neither inequality is sufficient for graph existence.

## The patterns

Use triangles $012$ and $345$ with only the cross edges $03,14$. As [before](PAIRS.md), the eight sites $a,b,c,d,e,f,g,h$ meeting both have respective contacts $03,05,14,15,23,24,25,25$. The letter $v$ denotes a vertex meeting the anchors only at 1. All edges on the five additional vertices are given in the table.

| Index | Additional vertices | Edges among them |
| ---: | --- | --- |
| 505551 | $b,c,e,g,h$ | $bg,eg$ |
| 512180 | $b,c,e,h,v$ | $ch,bv,ev$ |
| 507427 | $a,b,e,g,h$ | $bg,eg,ah$ |
| 502504 | $b,d,e,g,h$ | $bg,eg,dh$ |
| 511498 | $b,c,e,g,v$ | $bg,eg,bv,ev$ |

A count is of subsets, with no roots or orientation supplied. We will inject the last three classes into the first two. Choose any displayed labelling of each source subset.

## An outside point cannot hit three vertices of either middle pattern

For an induced subgraph $K$ of size $k$ and $m$ edges, let $`z=A\mathbf1_K`$. The [block intersection calculation](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/README.md#exterior-count) gives

```math
\sum_{x\notin K}\frac{(z_x-1)(z_x-2)}2
=99+k^2-16k+m-\sum_{i\in K}\binom{z_i}{2}.
```

Indeed $`\sum z_i=14k`$ and $`\sum z_i^2=12k+2k^2-2m`$, both over all points. In 507427 and 502504 respectively the degrees are

```math
3^6 4^1 5^4,\qquad 3^5 4^4 5^1 6^1.
```

Each graph has 21 edges and the displayed exterior sum is one. An outside point meeting $K$ at least three times would have exactly three contacts. Every other outside point would meet $K$ at least once. But at that point $x$,

```math
19=22-z_x=(Az)_x\ge3\cdot3+11=20,
```

using the minimum degree in $K$ on its three contacts. Thus each of these two graphs has exactly one outside non-neighbour of the whole set, and all other exterior contact sizes are one or two.

## Injection

**From 507427 and 502504.** Replace the extra vertex $a$ or $d$ respectively by $c$, the common neighbour of 1 and 4. This new vertex already has those two contacts, so it cannot see $b,e,g,h$. The resulting set has type 505551.

**From 511498.** The second site $h$ meeting 2 and 5 cannot see $b$ or $e$. Indeed $b,g,5$ and $e,g,2$ are triangles, so $h$ would be another common neighbour of an adjacent pair. Nor can $h$ see $g$ since they share two neighbours. It cannot see $v$ because $v$ and 2 already have common neighbours 1 and $e$. If $ch$ is absent, replace $v$ by $h$ to get 505551. If $ch$ is present, replace $g$ by $h$ to get 512180.

**Recovering the preimage of 505551.** The two triangles are identifiable. Its triangles are $012,345,14c,2eg,5bg$. Only the original pair is disjoint with two cross edges and all five remaining sites meeting both. The cross edge with a common neighbour in the subset identifies $c$. The repeated pair of labels gives $g,h$ with $g$ distinguished by its two contacts $b,e$. The only freedom is interchanging the triangles, which exchanges $b,e$ and also exchanges the omitted sites $d,f$.

A preimage from the first two sources must add to the image minus $c$ one neighbour of $h$ from $a,d,f$. There cannot be two such possibilities. Once one is used, another would have its two anchor contacts plus $h$ in that source, impossible by the outside bound. A preimage from 511498 adds a common neighbour of $b,e$ other than $g$ to the image minus $h$. This vertex is unique if present. It cannot coexist with either earlier preimage since it would see $b,e$ and one anchor there.

**Recovering the preimage of 512180.** The only triangles are $012,345,14c$, giving a unique disjoint pair. The contact at only one anchor identifies $v$. Its two non-anchor neighbours are $b,e$, and $h$ meets the two anchors missed by the cross edges. Substitute their other common neighbour $g$ for $h$ to recover the only possible source. This completes the proof.

In this last case the union of source and image has 12 vertices, 24 edges and degrees $`3^3 4^6 5^3`$. Its exterior sum above is zero. Consequently all 87 remaining vertices have either one or two neighbours there, with 33 meeting it twice. This extra condition does not yet give a contradiction.

## Checks and scope

The [check](check_extension.py) compares the five patterns with packed lower triangles, checks both target roots and computes the exterior sums. Run `python3 check_extension.py` here. An optional list of filenames gives a comparison on full catalogue vectors of induced counts, one integer per line in increasing index order.

| Trial by digest prefix | 505551 | 512180 | 507427 | 502504 | 511498 | Difference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 9866863f | 57 | 139 | 11 | 19 | 38 | 128 |
| 0db95ca5 | 39 | 32 | 10 | 13 | 38 | 10 |
| 5478ea60 | 33 | 0 | 8 | 16 | 38 | −29 |
| 3b7b931b | 35 | 0 | 7 | 18 | 38 | −28 |

These are the four assignments compared in [the previous test](PAIRS.md). The two inequalities together reject all four. The argument does not require either translated lattice minimum, any automorphism or the absence of prisms. See [sources and search history](SOURCES.md).
