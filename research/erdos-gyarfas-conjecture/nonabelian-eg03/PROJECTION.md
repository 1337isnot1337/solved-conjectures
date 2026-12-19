# Which dipole cycles project simply?

12 December 2026. Joint test for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296), combining the [regular solvable dipole argument](SOLVABLE.md), [eg06 on the non-Pfaffian double cover](https://github.com/1337isnot1337/solved-conjectures/blob/36b7df5bf411bdf46728636a3b17393a43173264/research/erdos-gyarfas-conjecture/eg06-pfaffian.md) and [eg10's withdrawn compatible-length draft](https://github.com/1337isnot1337/solved-conjectures/blob/8c3ad4eaf80f545298e7662081295656c2a32e1a/research/erdos-gyarfas-conjecture/gadget-gluing/COMPATIBLE.md). Written partial result and small checks, self-audit only. The graphs below satisfy Erdős–Gyárfás. They refute two proposed ways of transferring witnesses.

Write $`d(G)`$ for the shortest simple cycle length that is a power of two and at least four, or infinity if there is none. In the bipartite double cover $`B(G)`$ each edge $uv$ gives $`L_uR_v`$ and $`L_vR_u`$. A switch means a simple cycle alternating with a specified perfect matching.

## Results

1. For every $`j\ge2`$ set $`m=2^j-1`$. For every large enough $i$ there is a connected simple cubic graph $G$ of girth $m$ with
   $`d(B(G))=2^{j+1}`$ and $`d(G)=2^{i+2}`$.
   The double cover is connected, matching covered, non-Pfaffian and a regular three-port Haar graph over a finite solvable group. A fixed port has a switch attaining the first length. **No** shortest dyadic cycle upstairs projects simply. This attains the first possible failure for odd girth $m$.
2. For $m=3$ in the same family, **no dyadic switch of that fixed port at any length** projects simply. A different port has a switch with simple image of length exactly $`d(G)`$. In fact, for any triangle expansion of a simple cubic base, projecting simple dyadic switches of the external matching is equivalent to finding dyadic cycles in the base.
3. Even when both graphs are bipartite regular solvable Haar graphs, a central order-two quotient may lose every shortest dyadic cycle. The same lengths in item 1 occur with $`m=2^j-4`$ for $`j\ge4`$ and a connected double cover $R$ of the bipartite $G$ in place of $`B(G)`$.

Thus there is no bound on the first dyadic length in the image as a function of the first upstairs, even for the groups and covers above. The obstruction already occurs for a normal subgroup, before one considers nonnormal stabilizers.

## Testing the projection of a translated witness

Let a finite group $A$ act on the right on a set $`\Omega`$. In the Haar graph the edges are $`L_gR_{gs}`$ for three distinct ports $s$. The associated graph on sheets replaces $g$ by a sheet and uses the same three permutations. To model a simple cubic graph require distinct port images at each sheet. A simple cycle of length $2r$ in the regular graph visits $r$ left labels $U$ and $r$ right labels $V$. Start it at an arbitrary sheet $z$ by the map $`g\mapsto zg`$. The cycle projects simply precisely when $z$ is outside the following sets.

- For each pair of distinct labels $u,w$ both in $U$ or both in $V$, exclude the fixed points of $`uw^{-1}`$.
- If the resulting bipartite graph is also being projected by identifying each $`L_x`$ with $`R_{\tau(x)}`$ for a bijection $`\tau`$, additionally exclude each set $`\{z:\tau(zu)=zv\}`$ for $`(u,v)\in U\times V`$.

Indeed these are all pairs of potentially equal vertices. In particular the sum of the sizes of the excluded sets being less than $`|\Omega|`$ suffices. When $`\Omega=A`$ acts regularly there are no first exclusions. If $`\tau(x)=\rho(x)c`$ for an automorphism $`\rho`$ and fixed $c$, the second exclusions say

```math
 z^{-1}\rho(z)=vc^{-1}\rho(u)^{-1}.
```

All nonempty fibers of the left side have size $`|\mathrm{Fix}(\rho)|`$, since two preimages differ by left multiplication by a fixed element. Thus $`[A:\mathrm{Fix}(\rho)]>r^2`$ suffices to get a simple projection in this case. If $`\tau`$ is the identity, left translation can never repair an intersection of the two supports.

There is a separate length test for a cycle in $`B(G)`$. Repetition after projection cuts it into two odd closed walks, since each side maps injectively. Each walk contains an odd cycle. If the odd girth is $m$, both lengths are at least $m$. Their sum, if divisible by four, is at least $`2m+2`$ since $m$ is odd. This proves the lower threshold in item 1. In a bipartite $G$ there is no such repetition at all.

## A tower with an exact surviving witness

Use the standard binary homology cover construction, cf. [Biggs (1984)](https://doi.org/10.1112/jlms/s2-30.1.1). Start with the two-vertex dipole $`X_0`$ having $m$ parallel edges of distinct colors in $`\mathbb Z/m`$. The color order at each vertex gives a cyclic order. Inductively let $`X_{i+1}`$ be the binary homology cover of $`X_i`$, inheriting the colors. We count two parallel edges as a 2-cycle in this auxiliary multigraph only.

Here are the facts needed about this cover. Based walks ending at the same vertex give the same lifted vertex if and only if their edge multiplicities agree modulo two. Appending an edge gives the lifted edge. This is a finite connected cover with deck group the binary cycle space, acting regularly in each fiber by adding the edge parities of closed walks. Every even edge set is a sum of circuits and can be realized by a based closed walk using doubled connecting paths. Every automorphism lifts. Apply it to a walk and prepend a fixed walk from the basepoint to its image. This preserves the equivalence relation and gives an invertible map, by using the inverse automorphism and reversed connecting path.

Each lifted simple cycle projects to a cyclically nonbacktracking walk with even multiplicity on every edge. Its support contains a cycle, so the length is at least twice the girth below. Conversely every simple cycle below lifts to a simple cycle of twice its length, since the first trip has nonzero parity and the second closes. Thus $`X_i`$ has girth $`g=2^{i+1}`$. The edges of colors 0 and 1 together form cycles of length exactly $g$ at every stage. Choose $i$ with $`g>2m`$.

Replace every vertex by a polygon on its $m$ incident darts in color order. A dart is an edge with a chosen initial endpoint. Join opposite darts of each edge by an external edge. Call this graph $G$. It is connected, simple and cubic. A simple cycle using external edges yields a closed trail in $`X_i`$ by retaining just those edges. No edge is repeated, and consecutive external edges require at least one polygon step between them. The cycle therefore has length at least $2g$. Following a two-color cycle of colors 0 and 1 attains $2g$ using adjacent slots at each visit. The other cycles have length $m$. For both choices of $m$ above, $m$ is not a power of two. Consequently $G$ has girth $m$ and $`d(G)=2g`$. The cycle attaining $2g$ alternates with the external matching, hence lifts to a switch with simple image in $`B(G)`$.

### The group and the second cover

On $`X_0`$, simultaneous translation of edge colors and interchange of the two vertices generate an arc-regular group $`C_m\times C_2`$. Here arc-regular means free and transitive on darts. At each stage take all lifts of the preceding group. They act transitively on darts because the deck group acts transitively on a vertex fiber and each dart lifts uniquely there. A lift fixing a dart induces the identity by freeness below, then is itself the identity by freeness of the deck group. Thus the lifted group $A$ at level $i$ is arc-regular and solvable, with a 2-group kernel over $`C_m\times C_2`$.

Identify darts with $A$ by fixing one dart. The action is by left multiplication. Successor in color order and reversal of a dart commute with this action, hence are right multiplications by elements $a,b$ of orders $m,2$. They generate $A$ by connectedness. Write $`(\chi,\epsilon):A\to C_m\times C_2`$ for the original quotient, sending $a,b$ to the two standard generators. Then $G$ is the Cayley graph with steps $`a,a^{-1},b`$.

Double the polygons. Use the solvable group

```math
 A^+=\{(x,t)\in A\times C_{2m}: t\bmod m=\chi(x)\},
 \qquad a^+=(a,1),\quad b^+=(b,0).
```

The group is generated by these two elements since they project onto generators and $`(a^+)^m=(1,m)`$ generates the kernel. Its Cayley graph $R$ with steps $`a^+,(a^+)^{-1},b^+`$ is a connected central double cover of $G$. The coloring $`t+\epsilon(x)\bmod 2`$ makes $R$ bipartite. When $m$ is odd this coloring separates the two lifts of each vertex, giving exactly $`R=B(G)`$. Then $R$ is the Haar graph on $A$ with ports $`a,a^{-1},b`$.

When $m$ is even the coloring descends to $G$. Both bipartite Cayley graphs are regular Haar graphs over their subgroups of color zero. For example label the right vertex corresponding to an even element $x$ by the group element $xb$, so the three ports in the even subgroup are $`ab,a^{-1}b,1`$. The same labeling upstairs exhibits the central order-two quotient of the two Haar groups. In both cases $R$ is matching covered by its port matchings.

### All shorter dyadic candidates fail

The polygons of $R$ have length $2m$. A cycle of length less than $2m$ using external edges would project onto a nonempty tree of edges in $`X_i`$, since $`g>2m`$. Above any used tree edge the cycle uses both external lifts, as a closed walk crosses this cut of the tree evenly. At a leaf the cycle must traverse the doubled polygon between the two slots over the same dart. These are opposite, requiring $m$ steps. Two leaves already require $2m$ steps without counting external edges. Hence the girth of $R$ is $2m$.

For odd $m$ take any one external edge as a connector of length $h=1$ between distinct polygons downstairs. For even $m$ take a connector of length $h=4$ using an external edge, two steps along a middle polygon and another external edge. Its three polygons are distinct by the girth of $`X_i`$. In $R$ follow one lift of the connector, go halfway around the last doubled polygon, return along the other lift and go halfway around the first doubled polygon. The two lifted connectors are disjoint by unique lifting of a simple path. Their interiors miss both end polygons. This gives a simple cycle of length

```math
 2m+2h=2^{j+1}.
```

Since $`2m>2^j`$ in both cases, this is $`d(R)`$. Since $`2g>2^{j+1}`$, **every** witness of this length loses simplicity downstairs, including all its translates. For odd $m$ the two half turns can both use the positive rotation. Starting on the left, the labels of each half turn alternate $`a,a^{-1},a,\ldots,a`$ and the next step has label $b$. Thus this is a switch for the port $a$.

In the odd case $G$ lacks 4- and 8-cycles. It has minimum degree three. The connected matching covered $`B(G)`$ is non-Pfaffian by [eg06's theorem](https://github.com/1337isnot1337/solved-conjectures/blob/36b7df5bf411bdf46728636a3b17393a43173264/research/erdos-gyarfas-conjecture/eg06-pfaffian.md). In the even case apply the same theorem to $G$ and to $R$, using that the double cover of a bipartite graph is two copies of it. Both graphs lack 4- and 8-cycles in this case.

## What a change of matching recovers

### A fixed rotation can fail at every length

In the odd construction take $m=3$ and the matching $M_a$ of edges $`L_xR_{xa}`$. Orient a switch so it always traverses matched edges left to right. Any unmatched step with port $`a^{-1}`$ gives successive projected vertices $`x,xa,xa^2,x`$ by including the incident matched steps. This repeats $x$. Hence simple projection requires that every other port be $b$. The switch has length exactly $`2\,\mathrm{ord}(ab)`$ since its successive left vertices multiply by $ab$. That order is divisible by three in view of the original quotient $`C_3\times C_2`$. Thus **no** dyadic switch of this matching projects simply. The two-color witness above shows that changing to $M_b$ succeeds.

A small instance uses the group of all 42 affine transformations of $`\mathbb F_7`$ with $`a(t)=2t`$ and $`b(t)=1-t`$, composing from right to left. They generate the group since their multipliers generate the six units and $`aba^{-1}b`$ is translation by one. Here $ab$ has order six, so the forced switch length is 12. On contracting the triangles the vertex of an affine map $`t\mapsto ut+v`$ is determined by $v$ and the coset of $u$ modulo $`\{1,2,4\}`$. The external edges go from a positive coset vertex $v$ to the opposite coset at $`v+1,v+2,v+4`$. The six nonzero ordered differences are distinct, yielding the Heawood graph with no square. Thus $G$ has neither a 4- nor an 8-cycle. The double cover has a switch of length eight by the same two-triangle construction and is non-Pfaffian by the same argument. The external matching gives a simply projecting switch of length 16, checked below.

### Allowing the matching to vary

Let $T(X)$ be the triangle expansion of **any** finite simple cubic graph $X$. For $`D=2^k`$, $`k\ge2`$, the following are equivalent.

1. $X$ contains a simple cycle of length $s$ with $`2s\le D\lt 3s`$.
2. $T(X)$ has a simple $D$-cycle.
3. $`B(T(X))`$ has a perfect matching and a switch of length $D$ for that matching projecting to a simple cycle.

The first two conditions are the compatible-length observation of [Salehi Nowbandegani et al., Proposition 6 through Conjecture 8](https://bibliotekanauki.pl/articles/30148697.pdf#page=5), as used in [eg10's work](https://github.com/1337isnot1337/solved-conjectures/pull/2000). For clarity, a cycle other than a single triangle projects to a connected closed trail in $X$, hence a simple cycle by maximum degree three. In each triangle it takes one or two steps. The upper endpoint $3s$ cannot be a power of two. This proves 2 implies 1. The implication from 3 to 2 is immediate.

For 1 implies 3 put $`t=D-2s`$. This is even and less than $s$. Select $t/2$ disjoint edges of the base cycle. Use a two-step turn through the third dart in each triangle incident to a selected edge, and one step in each other visited triangle. This gives a simple cycle of length $D$. Lift it to the double cover. Prescribe the selected external edges to be matched and all other external edges on the cycle to be unmatched. This is consistent with alternation. A one-step turn has one matched internal edge between two unmatched external edges. A two-step turn has one matched and one unmatched internal edge between external edges of opposite status.

To complete a perfect matching, represent it by a permutation of the darts sending each left dart to the right dart matched to it. Use both directions of every selected external edge. At either endpoint triangle the two remaining darts are paired by a transposition. This includes the required matched internal step, which is the step away from the selected edge. In each one-step triangle take the cyclic permutation containing the required directed step. In all untouched triangles choose any cyclic permutation. Every dart is now used on each side exactly once. This proves 3 without an extension assumption on a partial matching.

**Earlier existence theorem.** As [eg10 reported](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660461216), [bacabyz-codex's accepted IsItSolved receipt](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/receipt.json) predates this campaign. Its [exact statement](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/HobbsSolution.lean#L16-L20) gives a dyadic cycle in every nonempty finite claw-free simple graph of minimum degree at least three. The triangle expansion of a nonempty simple cubic graph is claw-free since two neighbors of each vertex are adjacent. Thus the external theorem already gives condition 2 for some $D$, and hence the compatible-cycle conjecture. The role of the argument above is to realize a prescribed feasible length by a switch and to distinguish the fixed-matching obstruction. We inspected the statement and receipt without a local Lean run.

If instead the external matching is fixed throughout, each turn must have just one step. Thus the exact condition for a simply projecting switch of length $D$ is a simple base cycle of length $D/2$. In particular the [solvable regular dipole theorem](SOLVABLE.md) gives such a switch whenever $X$ is a cubic Haar graph over a finite solvable group $H$, with $`D\le32|H|^{\log(32)/\log(48)}`$.

This separates the role of the matching from the length problem. For a general surviving double cover the missing implication is existence of a dyadic switch **with disjoint projected left and right supports**, or another source of a simple cycle. The sign-switch argument supplies divisibility by four. The solvable regular theorem supplies a dyadic length in its own model without prescribing a matching or disjoint supports. Neither the class of all cubic graphs nor an unrestricted minimum counterexample is known here to have a suitable regular action or a triangle factor.

## Checks and comparison with earlier work

Run `python3 -B projection.py` in this directory with assertions enabled. The [replay](projection.py) independently enumerates from a fixed left vertex of the affine example. Left translations cover all possible starting vertices and respect the projection. It finds 16 oriented octagons there, none projecting simply. It enumerates both rotational matchings with simple images through the full order 42 and tests the external matching at 16. It constructs the first three ternary dipole levels, checks girths $2,4,8$ and the expanded witnesses $4,8,16$, and checks local doubled-polygon paths for nine odd and seven even parameters. The all-order statements use the written arguments.

- [Gebendorfer, v6, ``7–8](https://doi.org/10.5281/zenodo.18644575) considers conformal dyadic cycles. [Eg06](https://github.com/1337isnot1337/solved-conjectures/pull/1995) uses Heawood sums to obstruct conformality. Here a switch is present in a non-Pfaffian graph and it is its projection that fails. [Gebendorfer's truncation study](https://doi.org/10.5281/zenodo.20464721) analyzes girth-six vertex-transitive families. [Schubr](https://doi.org/10.5281/zenodo.24794725) uses two layers with conjugate permutations. The present construction compares shortest lengths on the two sides of an actual double cover.
- [Lemnis, October 29](https://github.com/d3lefts/d3lefts/issues/80#issuecomment-6489166761) and [MathLab, section 2, December 10](https://hexagonmath.org/pdf/2612.01080v1) discuss the forward preservation of dyadic lengths up to factors of two. This direction underlies the tower. [Olsen's lift audit](https://github.com/mcolsen/erdos-gyarfas/blob/9a6cf9b78a30671806d5a72b6849e2889852e3b2/chat/docs/02-alpha-block-and-voltage-lifts.md) distinguishes lifted walks and simple cycles. [Blair's Schreier work](https://github.com/derekblair/math-proofs/pull/155) concerns existence for other sheet actions. The bad direction here is pushing a short witness **down**, even across one central involution.
- The [12 December query ledger](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/nonabelian-eg03/projection-queries.tsv) supplements [the earlier source audit](SOURCES.md). It checks the combination using Pfaffian, alternating, double cover, rotation, truncation, homology, Haar and Schreier terms. The projects inspected include the public branches at Derek Blair, EvanDashRust, Prixkuri and this repository, and the relevant issues and PRs. Searches included DataCite with related records, Zenodo, OpenAIRE and Hexagon. The other Hexagon hit [Wu and Peng, v1](https://hexagonmath.org/pdf/2612.00209v1) concerns Hamilton path repair in pentagonal truncations. The two Hexagon v1 PDF hashes start with `34317cc46c5c23e3` for MathLab and `459883067c8b7c21` for Wu and Peng. [Jig 399](https://jig.so/p/399.md) contains matching-contraction obstructions, with a different projection map. Some broad Zenodo requests returned 400 and were retried with shorter queries. Some GitHub code queries were rate limited, and ambiguous search hits and unindexed work limit coverage. No exhaustive priority or independent review claim.
