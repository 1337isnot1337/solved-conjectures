# Boundedly many ternary moments and one socket matching on the fifteen paths

Let $`S`$ be a spanning-triangle-tree shore of a globally vertex-minimum simple quintic four-edge-connected counterexample. Suppose the ordinary exterior $`X=G-S`$ is three-edge-connected and each proper color of the triangle-tree owns at least seven exterior sockets. A socket row assigns a nonzero ternary current to each physical socket. Determine its demand on $`S`$ by summing at the owners, using the same sign for each socket. On balanced rows, the entire test for a missed demand has the following form.

**Condition on a bounded number of linear forms in the physical socket currents. In each resulting section, the missed rows are either empty or specified by unary restrictions and binary restrictions on one matching of the physical sockets.** The number of forms is independent of the shore, its attachment size and the number of native three-cuts in the exterior. In particular the residual tests have disjoint supports. This improves the [fifteen-path support theorem](FIFTEEN-FIXED-PATHS-SUPPORT-THE-TRIANGLE-TREE-BOUNDARY-TEST.md), whose individual paths could have arbitrarily many distinct moment rows. The matching may have arbitrarily many pairs under the present bound.

The [exact response](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md) first requires zero proper-color moment. In that subspace a missed row must have zero face moment at each covered triangle and nonzero face moment at each uncovered one. Off the fifteen paths these constraints reduce to at most one scalar condition on the common total of a proper color. We concentrate on the faces on those paths. If $`|S|\le24`$, the whole original test has at most 22 face moments, so assume $`|S|>24`$.

## One common tree and one varying prefix

Form a bipartite tree $`J`$ with a node for every edge and every face of the triangle-tree, joined by incidence. Initially this is a three-leaf star. Each new triangle attaches to its base edge and adds its two other edge nodes as leaves. Fix a proper color $`i`$. For each site of color $`i`$ contract its incident edge nodes and face nodes to a single node. They are connected since the site's link is a tree, and these node sets are disjoint for different sites of the same color. The resulting tree is exactly the auxiliary $`D_i`$. An uncontracted link of $`J`$ joins a face to its edge opposite color $`i`$. A path in $`D_i`$ lifts to a simple path in $`J`$ using those uncontracted links and the unique connecting subpaths in the contracted parts.

Choose lifts of the at most fifteen paths and let $`K`$ be the minimal subtree containing them. It has at most 30 leaves, hence at most 28 branching nodes. Assign each covered or uncovered condition on the paths to just one path containing its label. Set aside any assigned face at a lift endpoint or at a branching node of $`K`$, at most 58 in all. Assign each socket a home face containing its owner, fixed for all the following tests.

Orient each lifted path. At a remaining assigned face $`f`$, its incoming and outgoing edge nodes represent two edges of its triangle. Denote their common site by the pivot, with color $`j`$. One of the two edges is opposite color $`i`$, so $`j\ne i`$. Write $`k`$ for the remaining color. Give both ends of the incoming edge potential zero and give the third vertex value one. In the three branches of $`J-f`$ extend these values by affine functions of the three proper colors, matching the two values on the corresponding edge of $`f`$. The site potential is well defined: the face nodes containing any site remain connected through edge nodes incident to that site, and adjacent prescriptions agree on their common edge. Every face except $`f`$ has zero sum of its potentials, while $`f`$ has sum one. Thus this potential tests exactly the coefficient at $`f`$.

The incoming branch has zero potential. The affine function $`P`$ on the outgoing branch vanishes at $`j`$ and takes nonzero values of opposite sign at $`i,k`$. On the third branch the potentials at $`i,k`$ match the actual vertices of the face: one has its incoming value zero and the other has its outgoing value one. The potential at $`j`$ in this third branch is $`-1`$. The pivot vertex itself has potential zero.

Fix the ordered pair of incoming and outgoing edge-color types, at most four possibilities on a path of color $`i`$. For any socket set $`A`$ write $`x(A)`$ for the sum of its currents. The exact face moment is

```math
m_f= P(i)x(I)+P(k)x(Q_f)-x(W_f).
```

Here $`I`$ is the fixed outgoing half of the color-$`i`$ socket partition along the entire path. At a face with incoming edge opposite $`i`$ the apex and third branch count on the outgoing side; with outgoing edge opposite $`i`$ they count on the incoming side. The set $`Q_f`$ of color-$`k`$ sockets comprises those with home in the outgoing branch, also counting homes at $`f`$ and in its third branch when the color-$`k`$ vertex has value one. These sets decrease by inclusion along the oriented path. The set $`W_f`$ consists of color-$`j`$ sockets whose homes lie in the third branch, excluding homes on $`f`$. The $`W_f`$ are pairwise disjoint across **all** assigned faces remaining on **all** the paths. Indeed $`f`$ has degree two in $`K`$, so this third branch is outside $`K`$ and attaches only at $`f`$.

## The number of distinct prefix sets is bounded

On a single path fix its ordered edge types, the covered status, and one of the four sizes $`|W_f|=0,1,2,\text{ or }\ge3`$. There are fewer than 2120 distinct sets $`Q_f`$ in this family. Otherwise, since distinct nested prefixes differ by at least one socket, retaining every fourth distinct prefix gives $`M=530`$ ordered anchors differing by at least four sockets in each consecutive gap. Omitting surplus anchors and reversing the enumeration if necessary gives the same spacing. The following replacements work for every choice of $`L`$ anchors from these $`M`$.

For empty $`W_f`$, or when all have size at least two, choose $`L=12`$ anchors in four consecutive triples. Make one cap for each of the eleven successive color-$`k`$ differences. Each has at least four sockets. Give the eight differences within triples no additional wiring, making their totals zero. Join the first and third between-triple differences by an edge, and join the middle between-triple difference to the residual cap by another. The residual cap receives all sockets not otherwise used, including all sockets of color $`i`$. If the $`W_f`$ are nonempty, attach each of the twelve selected $`W_f`$ to its own cap and join the three caps of each triple in a triangle.

The first two terms of $`m_f`$ are constant within each triple. At the four triples they take values of the form

```math
b,\qquad b+t,\qquad b+t+s,\qquad b+s,
```

where $`t,s`$ are nonzero and may include the common factor and the sign of the prefix differences. The four values visit all ternary residues. In each cap triangle at least one vertex has zero net triangle current: a nonzero net at every vertex would make each a source or a sink in a cyclic ordering, impossible on an odd cycle. Thus at least one $`W_f`$ in each triple has zero total. This also holds for empty $`W_f`$. The twelve tested moments include all three residues, so a missed row, with the same status on all twelve faces, is impossible.

For singleton $`W_f`$, choose $`L=4`$ anchors in two consecutive pairs. Wire the two singleton sockets in each pair directly to one another. Cap the first and third color-$`k`$ differences without extra wires and join the middle difference cap to the residual cap by an edge. The two prefix levels are constant on the pairs and differ by a nonzero current. At a pair with level $`b`$ the moments are $`b+1,b-1`$. They cannot both vanish, and both avoid zero only if $`b=0`$. The two different levels therefore cannot give a missed row for either common status.

These replacements use at most 24 new sites. A cut keeping $`X`$ together costs at least four. Each difference or residual cap has at least four sockets; each triangle cap has at least two sockets and two triangle edges, and any two such caps together already have at least four sockets. A cut below four must consequently be an ordinary three-cut of $`X`$ with all other wires and socket attachments intact. Since every flow of the replacement would lift, minimum order requires such a cut. Orient its trace away from one fixed ordinary endpoint of a color-$`i`$ socket in the residual cap. It is nonempty by the original four-edge connectivity.

Mark one color-$`k`$ socket in each of the $`M-1`$ elementary gaps and one socket in each positive $`W_f`$ of the $`M`$ candidate anchors. The rooted native three-cut traces are laminar on these at most $`2M-1`$ marks, with at most $`4M-3`$ distinct nonempty traces. Every required cut has a nonempty trace on the marks. If it meets a difference cap, its color-$`k`$ marks are a union of whole intervals between selected anchors. Its first and last such marks specify two distinct selected anchor indices. Otherwise it must contain a whole spike triangle or a directly wired pair of singleton sockets, identifying at least two selected indices by their marks. This holds also when some ordinary socket endpoints coincide, by restriction of native splits to the individual labels.

One trace thus covers at most $`\binom{M-2}{L-2}`$ choices. For $`M=530`$ and $`L\le12`$,

```math
M(M-1)>L(L-1)(4M-3).
```

There are more choices than all possible traces cover, a contradiction. This proves the prefix-set bound for each family.

## Repeated prefix levels and the residual matching

Fix a family and one of its prefix sets. Every face now has the same baseline $`h=P(i)x(I)+P(k)x(Q_f)`$. For empty $`W_f`$ one linear moment is enough for the entire family at this level.

If every $`W_f`$ has at least three sockets, there are at most 41 such faces at the level. Otherwise take 42 of them, choose any five, attach each selected set to its own cap, join two by one edge and join the other three in a triangle. Attach all remaining sockets to one residual cap. The pair supplies both nonzero totals and the triangle supplies zero somewhere, so the five face moments include all three residues. Each individual paired cap has at least three sockets and one extra edge; two caps already have at least six sockets. Thus every surviving cut below four again comes from a native three-cut. Its rooted trace contains all marks of a whole selected pair or triangle. On $`M=42`$ candidate marks there are at most $`2M-1`$ laminar traces, each identifying two selected indices. Since $`M(M-1)>5\cdot4(2M-1)`$, one choice gives the contradiction.

For covered faces of size two there are at most 85 faces at a level. Use seven selected caps on $`M=86`$ candidate spikes, connecting four in a complete graph and three in a triangle. At least one divergence in the complete graph is nonzero since a ternary circulation there would orient every cubic site as a source or sink and make the four-clique bipartite. At least one triangle divergence is zero, so the seven face moments cannot all equal zero. A single cap now has at least two sockets and at least two added edges. The same trace count works since $`M(M-1)>7\cdot6(2M-1)`$.

Condition on the proper-color moment, the common color total when it is needed, the set-aside face moments, and every distinct baseline $`h`$. Also condition on the individual moments for all faces of size at least three and the covered faces of size two. For a coarse uniform bound there are at most $`15\cdot4\cdot2\cdot4\cdot2120`$ families with a fixed prefix. Each needs at most one baseline and 85 individual face forms. Together with the set-aside faces and aggregate conditions this is below 90 million linear forms. All can be specified before the physical row is chosen.

In a fixed section any incompatible scalar condition discards the whole section. The remaining singleton checks are unary; on an uncovered face of size two, with socket values $`u,v`$, the only condition is $`u+v\ne h`$. When $`h=0`$ this requires $`u=v`$. When $`h\ne0`$ it forbids just the ordered pair $`u=v=-h`$. Every socket in any of these unary or binary tests belongs to its face's $`W_f`$, and those sets are mutually disjoint. This proves the claimed matching structure uniformly for arbitrary path lengths. The exterior can still correlate different pairs or restrict the attainable scalar sections. Showing that some exterior flow escapes the missed rows remains open.

## A finite product for the boundary indicator

The conditional description gives one uniform composition law before the scalar section is known. Let $`D`$ be the number of linear forms and $`V=\mathbb F_3^D`$. Process the matching pairs and remaining singleton sockets in any order. For each block, record its additive contribution $`v\in V`$ to the linear forms, together with the set $`A\subseteq V`$ of sections permitting its observed unary or binary values. A block without a residual test permits all sections. Combine two records by

```math
(v,A)(w,B)=(v+w,A\cap B).
```

The identity is $`(0,V)`$. At the end, with record $`(v,A)`$, the physical row is missed exactly when $`v\in A`$ and $`v`$ passes the scalar conditions. This is a finite commutative product for the indicator, with at most $`|V|2^{|V|}`$ states uniformly in the number of sockets. The original exterior assigns currents to particular sockets, so its support in these states still matters for nonvanishing.

[Exact check of the common-tree face formula, cap orientations, trace bounds and pair restrictions](verify_path_socket_matching.py).
