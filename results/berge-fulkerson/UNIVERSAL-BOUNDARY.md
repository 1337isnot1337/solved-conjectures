# Berge–Fulkerson conjecture: parity-universal boundary replacements

**Status:** Restricted structural transfer, not a resolution of the conjecture. Direct written audit and finite local check only; no independent mathematical review, formal verification, or priority claim.

A Berge–Fulkerson labeling assigns each edge a two-element subset of six indices, with the three pairs at each cubic vertex partitioning the six indices. The six indices then define six perfect matchings, covering each edge twice. For a cubic multipole use the same rule, including dangling edges (ports). If t is the number of ports, the number of internal vertices has parity t, by counting degrees. Summing the incidence of each color over the vertices shows that each color must appear among the port pairs with parity t: internal edges are counted twice. The result below builds one connected cubic network that extends every tuple with this necessary property, for every fixed t≥2. The network does not depend on the tuple.

## A universal four-port network

Use vertices 0 through 7 and one port at each of 0,1,2,3, in that order. The internal edge order for the table is:

```text
67 56 07 27 14 36 04 45 13 25
```

An even boundary word on four ports can be read as a four-edge multigraph on the six indices, all degrees even. If a pair repeats, the remaining two pairs are identical too. This gives one constant orbit and three positional pairings each for two intersecting and two disjoint pairs. If all pairs differ, they form a 4-cycle on the indices; its three possible opposite-edge pairings give three orbits, since the dihedral symmetries of the index cycle act transitively on words realizing the same opposite-edge pairing. This is the same set of ten orbits identified in Máčajová–Mazzuoccolo’s Proposition 2.3 and Figure 2. Thus the ten rows cover all cases, up to a permutation of the six indices that does not permute the ports. Digits ij denote the unordered pair {i,j}.

```text
12 12 12 12  |  12 56 34 56 34 34 56 12 56 34
12 12 13 13  |  16 35 34 25 34 24 56 12 56 46
12 12 34 34  |  56 34 34 12 34 12 56 12 56 56
12 13 12 13  |  12 36 45 36 45 45 36 12 26 45
12 13 13 12  |  16 25 34 25 24 34 56 13 56 46
12 13 24 34  |  26 34 45 13 45 15 36 12 26 56
12 13 34 24  |  56 24 34 12 24 13 56 13 56 56
12 34 12 34  |  12 34 56 34 56 56 34 12 12 56
12 34 13 24  |  16 24 35 24 25 35 46 13 16 56
12 34 34 12  |  56 12 34 12 12 34 56 34 56 56
```

Every row is a direct certificate: at each vertex its incident three entries, counting the port if present, are pairwise disjoint with union all six indices. In particular, the module can take two input labels and emit any two output labels having the same symmetric difference as the inputs. It can also keep the labels unchanged or exchange them. A module is cubic and connected; four original degree-three vertices form a K4 after suppressing its four port vertices. No claim that it can place all four ports on one face is needed.

## Normal form for a multiset of port pairs

We record the following purely combinatorial fact. A move replaces two index edges by two (not necessarily distinct) index edges with the same odd-degree index set, equivalently the same symmetric difference of the two labels. If the t inputs have parity t at every index, a sequence of O(t) moves makes the multiset a union of identical pairs of index edges when t is even; when t is odd it makes such a union plus exactly three index edges partitioning the six indices.

View the labels as a loopless multigraph on the six indices. If t is even, decompose it into edge-disjoint simple cycles, counting two parallel edges as a cycle. If t is odd, repeatedly choose two odd vertices in the same component and remove a simple path between them; exactly its two endpoints change parity. Each component has an even number of odd vertices, so this yields three edge-disjoint simple paths whose endpoints jointly are the six distinct indices. The remaining multigraph is even and decomposes into cycles.

A path or cycle with three successive edges ab,bc,cd on distinct vertices can be shortened by replacing ab,cd with ad,bc. This leaves a pair of copies of bc to be set aside, and uses the new ad in the shortened path or cycle. On a simple path or a simple cycle of length at least four such a segment exists whenever at least three edges remain. Thus paths reduce to lengths one or two, and cycles to digons or triangles. A digon supplies a set-aside pair. A triangle can be moved to any triple of indices by changing one vertex at a time: replace the two edges at the removed vertex by the two edges to the new vertex, keeping the third edge. This takes at most three moves, with no loops.

For even t the triangles occur in even number after setting aside pairs; make each two identical, then set aside the three resulting pairs. For odd t call each length-two path and each triangle a defect. The number of defects is even: the three paths would contribute three edges at length one, each length-two path adds one, and each triangle contributes an odd number. Pair the defects. Two triangles are handled as above. For a length-two path a–z–b and a triangle, move the triangle to {a,z,b}; this yields two identical edge pairs and the single edge ab. For two length-two paths with distinct endpoints a,b,c,d, pick z outside these four (two indices are available) and move their intermediate vertices to z using at most two moves. On path a–z–b then change the intermediate vertex from z to c. Now the four edges are ac,cb,cz,zd. Replace ac and zd by ad and cz; set aside the two copies of cz and retain ad,cb. This re-pairs the four endpoints without changing the six distinct endpoints of all three surviving one-edge paths. Those three edges partition the six indices. All moves use actual existing edges of the multiset and preserve its size. The shortening count is at most t/2 and each pair of defects needs at most four moves; a budget of 5t suffices.

## A fixed network of arbitrary arity

Use t rails, with the external ports at one end. A four-port module placed on two adjacent rails has two incoming and two continuing ports; parity is precisely the rule for a move and permits identity and swapping. For each of 5t rounds, use two fixed descending sweeps: the first can bring any designated rail label to rail 1 by swapping a consecutive segment, and the second can bring any other designated label to rail 2 without touching rail 1. Unused switches are set to identity. Then a module on rails 1 and 2 performs the chosen move. This realizes any sequence of at most 5t abstract moves, treating identical occurrences as separately numbered when routing them. After the normal form is obtained, t full passes of adjacent swap modules can make any permutation by bubble sorting the numbered labels to their final positions.

For even t, join the terminal rails in fixed adjacent pairs. The two half-edges joined by this closure have identical labels under the normal-form assignment. For odd t, close the first t−3 rails in adjacent pairs and attach the final three to a single cubic vertex. Those three labels partition all six indices, as the local rule requires. These are fixed connections, with no dependence on the state of the switches. This is a quadratic-size construction; in the trivial cases t=2 and t=3 one may instead use an edge or a single vertex. The switched network is connected because adjacent rails interact through connected modules. The cap can be inserted into an exterior by identifying equally ordered ports; no maintenance of planarity, cut-connectivity, or girth is claimed.

In particular, any two universally extendable pieces with the same ordered number of ports have exactly the same effect on the existence of a labeled six-matching cover of any fixed exterior: restriction leaves the external labels as they were, and the parity criterion is sufficient for both pieces. This is not a proof that arbitrary pieces are universally extendable, that the replacement is smaller than them, or that the exterior of a general bridgeless cubic graph is itself coverable.

## Sources and audit

[Máčajová and Mazzuoccolo’s cyclic-connectivity reduction](https://iris.univr.it/retrieve/e14ff6e5-5cce-0209-e053-6605fe0ad24c/macajova_mazzuoccolo_r.pdf) uses the same two-subset encoding, parity and four-port gluing in its reduction to cyclically five-edge-connected snarks. [Máčajová–Mazzuoccolo–Tabarelli](https://doi.org/10.26493/1855-3974.3409.c13) analyze admissible signature sets along a five-cut in a smallest counterexample; our universal caps are not a small-counterexample reduction. [Superposition snarks](https://www.sciencedirect.com/science/article/pii/S0195669821000366) use particular collections of multipoles for restricted six-cover constructions. [Luo, Hao, Luo, Zhang and Zhou](https://doi.org/10.1002/jgt.70097) study prescribed partial matchings and odd dividers, not unrestricted cubic existence. [Magalhães Júnior and Silva](https://arxiv.org/abs/2607.29511) study infinite variants and restate the classical target. Searches for parity-complete four-poles, universal six-matching boundary gadgets and arbitrary-arity superpositions locate related techniques but do not establish priority for this construction.

The finite check validates the ten witness rows and the coverage of all 1,725 ordered parity-admissible four-port words; the arbitrary-arity theorem is by the explicit normal form, not by enumeration. In particular, treating two paths as fixed paired endpoints would be incorrect: the proof permits changing their pairing before the final cubic cap. The only necessary boundary invariant used is color parity at all six indices. A check independently tested every ordered pair routing through the two descending sweeps for rail counts 4 through 19; the sweep argument works for arbitrary rail count.
