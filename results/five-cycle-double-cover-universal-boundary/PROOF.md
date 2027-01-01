# Five-cycle double cover conjecture: universal cubic boundary replacements

**Status: structural transfer.** The unrestricted conjecture remains open. The original audit checked finite local witnesses. A later [partial Lean formalization](FORMALIZATION.md) proves the ordinary boundary criterion for a single network. Planarity, the global substitution and preservation of bridgelessness remain outside Lean. No independent mathematical review or priority claim.

## Scope and attribution

The Five-cycle double cover conjecture of Celmins and Preissmann asks whether every bridgeless graph has a double cover by five even subgraphs. Here a cycle in a cover may be disconnected, and any of the five subgraphs may be empty. A replacement below preserves every cover of a specified exterior, with its five members individually labelled; it does not create a cover of an arbitrary exterior.

This differs from the unrestricted **number of cover members** result. Oum's [exposition of the July 2026 proof](https://arxiv.org/abs/2607.16356), Theorem 18 and §9.1, gives an eight-member bound and states the five-member conjecture separately. [Li, Hao, Luo and Zhang (2025)](https://doi.org/10.1016/j.disc.2025.114515) study non-separating cycles and restricted 5/6-member covers. [Hoffmann-Ostenhof](https://arxiv.org/abs/1209.0096) characterizes when a specified 2-regular subgraph is included in a five-cover. [Huck and Kochol (1995)](https://doi.org/10.1006/jctb.1995.1029) prove existence in cubic graphs with a 2-factor of oddness at most two. [Zhou and Wang, Oct. 2026 revision](https://arxiv.org/abs/2610.01137v2), and [Zerafa](https://arxiv.org/abs/2609.28118), study matching formulations in claw-free cubic graphs, without resolving the five-cover conjecture. [Máčajová, Mazzuoccolo and Tabarelli's publication record](https://iris.unimore.it/handle/11380/1411494) studies four-port patterns for ordinary circuit double covers; do not infer a fixed five-member palette from that result. [Hušek and Šámal](https://arxiv.org/abs/2607.24724) gives another exact five-cover condition in terms of a flow. The earlier prescribed-circuit rank criterion [in this repository](https://github.com/1337isnot1337/solved-conjectures/commit/8646b391) is a different restriction. Searches for square, domino, four-pole and degree-reduction formulations located no earlier resolution and did not establish priority for this exact lifting statement. Ordinary (existence-only) cubic reductions are not claimed here as new.

## Encoding

Give each edge the two-element subset of the five member indices that contain it. Treat subsets as binary vectors, with addition equal to symmetric difference. The zero-sum condition at each vertex is equivalent to the five even-degree conditions. Let P be the ten two-element subsets of {1,2,3,4,5}. A port is one dangling half-edge at a cubic vertex: it has its own label and counts in the zero-sum rule at that vertex. Summing the rule at every vertex cancels internal edges twice, so the port labels must sum to zero. A cubic network is called universal here if every zero-sum tuple in P on its ports extends.

## Universal four-port network

Use vertices u and v, the edge uv, and two internally disjoint three-edge u–v paths. The ports a,b and c,d, respectively, sit at their internal vertices in u-to-v order. If the first edge labels on the two paths are x and y, the respective path sequences are x, x+a, x+a+b and y, y+c, y+c+d. The central edge has label x+y. The zero-sum equation at v follows from a+b+c+d=0. Thus it suffices to choose x,y such that all seven internal labels have size two.

Each label can be regarded as an edge on the five indices. Parity says that the multigraph of the four labels has even degrees. If a label repeats, deleting that pair leaves two identical labels. If no label repeats, the four edges must form a 4-cycle (a 3-cycle and one extra distinct edge would have two odd-degree vertices). Up to relabeling indices, the repeated cases are: all equal; or two adjacent index-edges or two disjoint index-edges, each repeated on one of the three partitions of the four ports into pairs. For four distinct labels, the three possible opposite-edge pairings in their index 4-cycle determine the orbit; the symmetries of the index 4-cycle act transitively on all orderings realizing a given opposite-edge pairing. This gives ten orbits, with the ports themselves held fixed.

The following table is the full constructive witness list; digits ij denote the index set {i,j}.

~~~text
a  b  c  d   | x  y  x+y
12 12 12 12  | 13 14 34
12 12 13 13  | 13 12 23
12 12 34 34  | 13 14 34
12 13 12 13  | 24 25 45
12 13 13 12  | 13 12 23
12 13 24 34  | 13 12 23
12 13 34 24  | 13 35 15
12 34 12 34  | 13 14 34
12 34 13 24  | 13 12 23
12 34 34 12  | 13 14 34
~~~

The four ports are cofacial in the planar embedding with the two long paths on the outer face.

## Universal six-port network with paired ports

Start with a triangle of vertices, each with two external ports, and replace each vertex by the universal four-port network. The triangle edges are internal links. Let A and B be the sums of the two external labels at the first and second triangle vertices. The sum at the third is A+B. Pick one internal edge label x and make the other two x+A and x+B, taking the edge between the first and second vertices to be x. These assignments satisfy conservation at each vertex.

To pick x in P, the requirement for a nonzero shift S of size two is to meet S in exactly one index; for size four it is to be contained in S. These are the only nonzero shifts. Two size-four sets meet in at least three indices. For a size-four set and a size-two set, there is an index in their intersection and another in the size-four set outside the size-two set. For two intersecting size-two sets, choose a common index and one outside their union, and for disjoint ones choose one from each. Zero imposes no restriction. Thus every even shift pair admits x. All four-pole substitutions now extend by the four-port theorem. The two ports of each pair are consecutive on the outer face of a planar embedding: place the four-port networks in disjoint disks at the triangle vertices, with their two exterior ports consecutive on the outer side.

## Universal replacements at arbitrary degree

For d at least 3, take a plane tree with d leaves and internal vertices of degree three (start with a trivalent star; replacing a leaf by two leaves and an internal vertex increases d by one). Replace every tree edge by two parallel wires. At each leaf, put a single trivalent vertex attaching its two wires and one external port. At each internal vertex put a six-port network, with two ports per incident bundle. Match ports of neighboring networks along their two wires without crossings in a thin strip around the original tree edge. The leaf ports are all on the outer face and can be identified in any prescribed cyclic order by naming them in the order in which they occur. There are d leaves and d−2 internal vertices, so the total number of vertices is 19d−36.

For a zero-sum boundary tuple, assign to each wire bundle two labels whose sum is the sum of the external labels on one side of that tree edge. This sum is the same on the other side. Every even subset of five indices is a sum of two members of P: for size zero repeat a label, for size two use two pairs sharing a third index, and for size four partition into two pairs. The three bundle sums at each internal node add to zero, since their sides partition the leaves. Thus the six-port criterion applies there. At a leaf the bundle sum is exactly the label on its single external port, as needed. These local extensions retain precisely the shared wire labels, so they glue. Degrees two and three can instead be left as a single edge (a two-port connection with equal labels) or a single trivalent vertex.

Consequently at any vertices of degree at least three in a loopless multigraph one can substitute these local cubic networks simultaneously. Restriction to unchanged and inter-network edges, identifying each such edge with its original edge, maps all labelled five-covers of the expanded graph onto the labelled five-covers of the original. The reverse implication is conservation by summation inside each substituted network, and surjectivity is universality, applied independently. Planar embeddings and prescribed local cyclic orders can be maintained. Bridgelessness is preserved in a bridgeless input: each four-port core is internally bridgeless, each triangle link lies on a cycle through its three connected cores, and either wire of a doubled tree edge has an alternative route using the other wire and connectivity at each end. An edge corresponding to an original edge has an alternative route by lifting a cycle through that original edge. For an induced such four-port network inside a cubic graph, contraction of that network to one vertex is therefore also an exact five-cover equivalence, with the exterior labels fixed. Nothing here asserts that a general cubic graph admits a sequence of these contractions or that an arbitrary quotient has a five-cover.

## Audit

The witness table is checked using only pairwise symmetric differences. Exhausting all ordered four-tuples of the ten available labels gives 640 zero-sum tuples, all extendable; this checks the orbit list and the extension result, rather than assuming that permutations of ports preserve the two long paths. The separate six-port argument covers every possible even shift (also checked for all 256 ordered shift pairs), including zero and coincident shifts. The final construction matches each physical wire label on both ends and keeps the external tuple unchanged. The converse uses conservation, not embeddability. Neither the orientable five-cover requirement nor a requirement that a prescribed circuit stay in a single member is guaranteed by these substitutions.
