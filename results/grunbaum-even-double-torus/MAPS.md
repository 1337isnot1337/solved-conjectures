# The small cubic maps

The [minimum proof](MINIMA.md) uses one published graph enumeration and one new finite computation. The former counts abstract graphs. We give a complete checker for the latter, which counts their maps, and explicit witnesses for the constructions.

## Which graphs to consider

By the weak column of [Brinkmann, Goedgebeur, Hägglund and Markström, Table 2](https://arxiv.org/pdf/1206.6690#page=8), the graphs to consider up to order 18 are Petersen and two graphs on 18 vertices. In this convention the cyclic connectivity lower bound is four, so cuts of size four are allowed. See their [definitions in §2](https://arxiv.org/pdf/1206.6690#page=4). We distinguish the two 18-vertex graphs by the number of perfect matchings, 19 and 20. These are the two Blanuša graphs.

The [first checker](check_even.py) obtains the 19-matching graph from the seven oriented cycles of the double-torus example. The [map checker](check_minima.py) gives the edges of the 20-matching graph, using the numbering in [Orbanić, Pisanski, Randić and Servatius, p. 96](https://hrcak.srce.hr/file/1435#page=6). It checks cubicity, lack of triangles and all edge deletions of size at most three. Any deletion that disconnects the graph leaves just two components, one a single vertex. For each perfect matching its complementary cycles include an odd cycle. Conversely, a proper three-edge-coloring would give a perfect matching leaving only even cycles. These tests certify two distinct weak snarks. The published count gives completeness.

## Why the map search is exhaustive

An **angle** at a cubic vertex is an unordered pair of its incident edges. There are three angles there. In a map with simple facial cycles, the faces partition the angles. Conversely, take a collection of simple cycles using every angle once. Each edge occurs in exactly two cycles since at one endpoint exactly two angles contain it. Glue the polygons using the endpoint labels. At every vertex the three angles make a triangular link, so the resulting space is a closed surface. The graph is connected and every face is a disk. The cycles thus specify a map up to homeomorphism.

To enumerate candidate cycles we start at the least vertex of the cycle and try both directions, keeping the traversal in which the second vertex precedes the last numerically. No internal vertex may repeat. At each stage of the partition search, take the first uncovered angle and branch over all cycles through it whose angles are still free. This generates every partition once. For Petersen we keep all lengths since the reduced core can have odd degrees. At order 18 we need only even cycles since a core of this size in the minimum proof has had no reductions.

Two faces must traverse their common edge in opposite directions for the surface to be orientable. The checker assigns one face a direction and propagates this condition. Consistency is equivalent to orientability. The surface then follows from the Euler characteristic. For isomorphism, enumerate all vertex permutations preserving adjacency and nonadjacency by extending partial maps one vertex at a time. Encode each face by its sorted undirected edges, then sort the faces. Taking the least such encoding under all graph automorphisms identifies exactly the isomorphic maps, since an isomorphism must preserve the facial cycles and a graph isomorphism doing so extends across the disks. There is no distinguished orientation.

## Counts

A labeled system fixes the vertex labels of the underlying cubic graph. Starting points, directions and order of the face lists are ignored. The automorphism group orders of Petersen, the 19-matching graph and the 20-matching graph are respectively 120, 4 and 8.

| Graph | Surface | Labeled systems | Map classes |
| --- | --- | ---: | ---: |
| Petersen | $`N_1`$ | 2 | 1 |
| Petersen | $`N_2`$ | 30 | 1 |
| Petersen | $`S_1`$ | 20 | 1 |
| 19 matchings | $`S_2`$ | 2 | 1 |
| 19 matchings | $`S_3`$ | 16 | 4 |
| 19 matchings | $`N_4`$ | 2 | 1 |
| 19 matchings | $`N_5`$ | 42 | 11 |
| 19 matchings | $`N_6`$ | 32 | 8 |
| 20 matchings | $`N_5`$ | 92 | 13 |
| 20 matchings | $`N_6`$ | 48 | 6 |

Every Petersen map here has an odd face. In the orientable case the lengths are 5, 5, 5, 6 and 9. The other two cases have respectively six pentagons on the projective plane, and lengths 5, 5, 6, 6 and 8 on the Klein bottle.

Combining the table with the reduction, there are **1, 4, 24 and 14** minimum triangulations on $`S_2,S_3,N_5,N_6`$, respectively. We do not infer a classification of all minima on $`N_4`$ from the weak snarks alone. The reduction there could discard vertices.

## Explicit cycle systems

Each space-separated word denotes one cycle, with the last vertex joined back to the first. Digits denote 0 through 9, and A through H denote 10 through 17. The cycle directions here are arbitrary. The gluing always matches equal vertex labels. The checker tests the displayed systems for membership in the corresponding rows.

For Petersen use two pentagons on 0 through 4 and 5 through 9, joining indices one step apart on the first and two steps apart on the second, with spokes between corresponding indices. The Klein bottle system is

```text
01234 01683275 049685 12796 349758
```

The first and fourth faces have odd length and contain vertex 1. In the dual, the triangle corresponding to 1 contains both odd vertices.

For the next three systems use the 19-matching graph, with exactly the labels of the seven-cycle construction.

**Orientable genus three**

```text
0427351EFAGHDB98 04516GHEFC 08376GABDC 16729BAFCDHE 245389
```

**Five crosscaps**

```text
042738 04516GHEFC 089BDC 15389276GABDHE 16735429BAFE AFCDHG
```

**Six crosscaps**

```text
0427351EFAGHDB98 04516GABDC 08376GHEFC 16729BAFCDHE 245389
```
