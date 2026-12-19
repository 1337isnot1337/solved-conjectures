# Five-flows by grouping the monochromatic edges of a cubic cut

Choose vertex signs $`\chi=\pm1`$ on a simple cubic graph $`G`$ so that the monochromatic edges form a matching. Every maximum cut has this property. Let $`a,b`$ count the positive and negative monochromatic edges, interchanging colors so that $`a\ge b`$. Put $`\tau=a+b`$. The signed cubic degree sum gives $`3\sum_v\chi_v=2(a-b)`$, so $`r=(a-b)/3`$ is an integer.

Suppose $`G`$ has cyclic edge connectivity at least five. Write $`h`$ for its edge expansion capped at one and $`D`$ for the minimum distance between the endpoint sets of distinct monochromatic edges. If
```math
                           D\ge 2+10/h,
```
then the number of nowhere-zero modular five-flows in a fixed reference orientation is at least
```math
                          5^b6^r\ \ge\ 6^{\tau/3}.                      \tag{MG1}
```
There is no girth or oddness hypothesis. The cut obstruction below uses only $`D\ge12`$ and can allow arbitrarily small expansion. A physical routing condition in the last section dispenses with expansion and with the cyclic-connectivity assumption.

## Changing the signs at the defects

For any monochromatic edge of old sign $`s`$, either leave it unchanged or flip exactly one endpoint. Assume for now that the ordinary distance between distinct such edges is at least three. In the first case its only monochromatic edge remains the original one. In the second case its old edge becomes bichromatic, and the two other edges at the flipped endpoint become monochromatic of sign $`-s`$. These two edges form a three-vertex path. The changes for distinct original edges affect disjoint sets of vertices: their supports are contained in the original edge and its neighboring vertices. Call this closed neighborhood $`P_e`$.

Pair each negative edge with one positive edge, then divide the remaining positive edges into triples. For each pair either leave both edges alone or flip one endpoint of each, in any of four ways. For each triple flip one endpoint of exactly one edge, in any of six ways. In the resulting signs $`\sigma`$ every group contains equal numbers of positive and negative monochromatic edges. The same degree sum gives $`\sum_v\sigma_v=0`$.

Triple the odd representatives used in the balanced valuation. As comparison current put five units from the positive to the negative end of each presently bichromatic edge and zero on every monochromatic edge. To attain divergence $`15\sigma_v`$, the additional load at $`v`$ is
```math
                         Q_v=5\sigma_v\,d_{=}(v),                     \tag{MG2}
```
where $`d_{=}`$ is the final monochromatic degree. A neighborhood left alone has total load $`10s`$, all of the same sign. A neighborhood flipped at one endpoint has total load $`-20s`$, all of one sign: the new three-vertex path carries $`-5s,-10s,-5s`$. Within each group the positive and negative loads separately have magnitude at most twenty, and the total vanishes. The original comparison has room for four more units in either direction on every edge up to the allowed magnitude nine. Consequently every shore $`S`$ satisfying $`|Q(S)|\le4|\delta S|`$ passes the exact inequality $`5|\sum_{v\in S}\sigma_v|\le3|\delta S|`$. Passing on every shore gives an actual modular five-flow by integral incidence feasibility. Distinct final signs give distinct modular flows, since the unique odd representative of each nonzero residue determines the vertex sign by its divergence. [Odd representatives and integral feasibility](FULL-FIVE-FLOW-BOUNDARY-SUPPORT-OF-NEAR-BIPARTITE-CUBIC-FRAGMENTS.md#choosing-the-vertex-signs-for-a-prescribed-word).

## The groups crossed by a deficient bond

A failed inequality has a bond witness by additivity over connected components and passage to the complementary sign. When both banks are cyclic, a bank meeting at most one neighborhood $`P_e`$ passes: its absolute load is at most twenty and its width is at least five. A connected tree bank meeting at most one also passes. If $`x,y`$ are its majority and minority orders, $`e_A,e_B`$ its monochromatic internal edge counts and $`c_B`$ its number of boundary ends at minority vertices, then
```math
                   x=4y+2+(2e_A-x)-2e_B-2c_B.
```
For a single matching edge or a single monochromatic three-vertex path $`2e_A-x\le1`$. Thus $`x\le4y+3`$ and $`5(x-y)\le3(x+y+2)`$, the required inequality.

Neighborhoods of different defects are at distance at least $`D-2`$. If $`D\ge12`$ and a tree bank of order $`v`$ meets $`k\ge2`$ neighborhoods, its doubled tree tour gives $`2(v-1)\ge10k`$. Hence $`4(v+2)\ge20k`$ covers its entire load. For (MG1) the same argument on a spanning tree of a smaller cyclic bank gives $`2(v-1)\ge(10/h)k`$ and $`4|\delta S|\ge4hv\ge20k`$. Every choice in every group therefore succeeds. At $`\tau=0`$ the proper coloring already gives the balanced valuation.

In particular a smallest counterexample satisfies $`h(D-2)<10`$ for **every** maximum cut. There is a more local statement at $`D\ge12`$. A group is split by a physical bond if its union of neighborhoods meets both banks. For every pairing and tripling above, and for every choice of the sign changes specified by those groups, a failed bond is cyclic and satisfies
```math
              |\delta S|<5\,\#\{\text{groups split by the bond}\}.       \tag{MG3}
```
Indeed a group contained wholly on either bank contributes zero to $`Q(S)`$, and one split group contributes at most twenty in absolute value. Both banks must meet at least two different monochromatic-edge neighborhoods. Conversely any one grouping for which all cyclic bonds meet the reverse weak inequality supplies all $`5^b6^r`$ flows even in the absence of expansion.

If all opposite pairs are left alone, the positive and negative final monochromatic counts both equal $`(2a+b)/3`$. Thus the absolute load on any bank is at most $`10(2a+b)/3`$. Any failure must in addition have width
```math
                  |\delta S|<\frac56(2a+b)\le\frac53\tau.              \tag{MG4}
```
Only $`r`$ endpoint flips were used. In the minimum graph one bounded physical minor tests all such choices and all groupings simultaneously when $`D\ge12`$. Anchor the at most $`6\tau`$ vertices in the neighborhoods, take $`w=\lceil 5(2a+b)/6\rceil-1`$, list every bond of width at most $`w`$ separating two anchors, and contract the components after deleting their boundary edges. Keep anchor signs and mark each surviving edge with its original sign or its direction from positive to negative. Dropping internal loops gives at most $`1+w(6\tau-1)B_w`$ bags. Indeed every failed test has such a bond by (MG4). The old sign sum on each lifted shore is recovered by the signed degree sum from its crossing ends and the monochromatic edges lying inside the shore, whose ends are anchors. Changing the signs at the selected anchors evaluates the final valuation on that shore. Conversely every failing minor shore is a genuine physical inequality. This is a bounded test with selectable sites. No uniform bound on $`\tau`$ for a smallest counterexample follows. [The two-terminal bound and contraction](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md#listing-all-bonds-between-two-terminals).

## Five edge-disjoint trees per group

Here assume that every $`P_e`$ induces the tree on the two centers and their four other neighbors, and that the neighborhoods are vertex-disjoint. These local hypotheses hold, for instance, at girth at least five and defect distance at least three. There are eight exits per tree, two from each of its four leaves. For a pair leave both defects untouched. For each triple choose one edge and one of its ends to flip. Suppose one can connect the groups in the following way.

For every group use five trees outside the neighborhood interiors, each with one labeled exit as terminal at each member neighborhood. All these trees across all groups are edge-disjoint, with the selected exits used only once. Equivalently delete the neighborhood interiors and retain each exit as a separate terminal half-edge at its exterior endpoint; an edge running directly between two neighborhood exits is a connecting wire. At a flipped edge the selected exits must include all four exits on its flipped half and one on its other half. At unflipped edges any five distinct exits work.

These conditions suffice for a five-flow. Send residual current $`2s`$ outward through each selected exit of an unflipped edge of old sign $`s`$ and $`-4s`$ outward through each selected exit of a flipped edge. In the first case let $`l`$ of the five exits lie on one half. Its central vertex has load $`5s`$, and $`1\le l\le4`$ gives $`|5-2l|\le3`$ on the central edge. Each leaf branch carries at most four. In the second case each flipped-side leaf exports $`-8s`$ and has load $`-5s`$, so its branch has magnitude three. The far-side leaves carry zero or four along their branches. The transfer across the central edge has magnitude four. These currents give exactly (MG2) inside every neighborhood.

On an exterior tree the two terminal currents are opposite for a pair. On a triple they are $`2s,2s,-4s`$. Every subset sums to a value of magnitude at most four, so the unique tree transport has magnitude at most four throughout. Edge-disjointness permits adding the transports to the comparison current. Dividing by three supplies a feasible fractional point for the odd-representative bounds; integral incidence feasibility then gives the modular five-flow. This proves a sufficient global packing condition at arbitrary order, independently of cuts in the rest of the graph.

For an explicit family, take any number $`t\ge3`$ of groups of three six-vertex trees, with all their centers positive and all leaves negative. Number the exits $`0,\ldots,7`$ in corresponding order, with $`0,\ldots,3`$ on the first half of each tree. In each group create eight positive exterior vertices, the $`j`$th joined to exit $`j`$ on each of the three trees. Cyclically shift the group of the exterior endpoint on exit seven of the first tree of each group. The connected simple cubic graph has $`26t`$ vertices. Consecutive groups are linked in a ring by the shifted edges, giving cyclic bonds of width two and expansion tending to zero. Exits zero through four still give five disjoint three-branch stars per group. Independently in each group any of its three defects can be the one flipped at its first end. The graphs have at least $`3^t`$ distinct five-flows so obtained. [Local loads and direct reconstruction on the ring](verify_grouped_monochromatic_five_flows.py).
