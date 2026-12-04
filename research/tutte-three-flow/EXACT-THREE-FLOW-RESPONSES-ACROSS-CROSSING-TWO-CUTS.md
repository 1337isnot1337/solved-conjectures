# Exact three-flow responses across crossing two-cuts

In the [girth-nine spanning-triangle-tree reduction](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md), the degree-four density test may be applied **separately to the ordinary three-edge-connected vertex classes**. In particular, neither the number of cyclic two-cuts nor the number of original edges in excess of twice the order is bounded. We give a more general sufficient condition which can also pass when a single three-edge-connected class contains arbitrarily many excess edges.

Let $`J`$ be a connected ordinary terminal part of maximum degree five in an ambient simple graph of girth at least nine. At each site its incidences outside $`J`$ are distinct terminal legs making five incidences in total. Partition the sites into bags. Contract each bag to one vertex in a quotient multigraph $`Q`$, retaining all ordinary edges between bags with their multiplicities and discarding loops. Assume that

1. every nonempty set of $`s`$ sites inside a single bag induces at most $`2s`$ ordinary edges, and
2. the physical edges of $`Q`$ can be partitioned into two forests. Equivalently, any nonempty set of $`m`$ quotient vertices induces at most $`2m-2`$ edges, including multiplicities. [Nash-Williams's forest decomposition theorem](https://doi.org/10.1112/jlms/s1-39.1.12).

**All the physical boundary conclusions of the [maximum-average-degree-four theorem](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md) hold.** Up to two arbitrary terminal currents at distinct sites can be fixed. Alternatively one may prescribe any signs on up to three legs at each of two outside stars, even if the stars share a terminal owner. With one star fixed, any binary marking nonconstant on the remaining legs has at least two sums. Without pins, the words span the zero-sum ternary space, and a nonconstant binary marking attains all three sums except for a singleton bank or the partition of an ordinary bridge. In either exception both units occur. If all required exterior parts meet the criterion, the original three-flow extends across the spanning-triangle-tree shore, with any conserving choices on the other components.

The conditions are hereditary. In a connected induced subproblem take the nonempty intersections with the old bags. Its quotient is a connected subgraph of the old quotient. Edges lost even between nonempty bags only reduce the quotient.

## Why a stalled prescription still exposes an owner 3-core

Let $`p_v`$ count the prescribed terminal incidences at site $`v`$. There are at most six pins and at most one owner can receive two: two common neighbors of the external anchors would make a four-cycle. Suppose $`d_J(v)+p_v\ge4`$ at every site. We prove the current degree-four sites have a nonempty ordinary 3-core. If just one bag is occupied this is precisely the [single-part Moore argument](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md#a-stalled-prescription-forces-a-nonempty-owner-3-core).

Suppose $`m\ge2`$ bags are occupied. Write $`b_X`$ for the number of ordinary edges from a bag $`X`$ to other bags, and $`p_X`$ for its pins. The two quotient forests give
```math
                   \sum_X(b_X+p_X)\le4m-4+6=4m+2 .
```
At a stall a singleton bag costs at least four in this sum. A bag on two sites costs at least six, since it has at most one internal edge. Hence if any bag has order at least three, some such bag $`X`$ satisfies $`b_X+p_X\le6`$. Otherwise the lower bound from one large bag alone would raise the total above $`4m+2`$. If all occupied bags have at most two sites then the whole graph already meets the single-part sparsity bound: an induced subset meeting $`a`$ bags spans at most $`2a-2`$ interbag edges and at most one further edge for each bag contributing two vertices. The single-part argument therefore applies in this case.

For the selected larger bag put $`s=|X|`$. Its total internal degree is at least $`4s-p_X-b_X\ge4s-6`$. At $`s=3`$ this contradicts the forest bound, so $`s\ge4`$ and its average degree is at least $`5/2`$. Prune vertices of internal degree zero or one until the remaining graph has minimum degree two. This preserves or increases an average degree exceeding two. Use a component having at least that average. At girth nine the irregular Moore bound for average degree $`d`$ is
```math
              P(d)=1+d\big(1+(d-1)+(d-1)^2+(d-1)^3\big).
```
Since $`P(5/2)>21`$ and $`P(4-6/22)>60`$, the original bag has more than sixty sites. [Alon, Hoory and Linial, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

Take as seeds in $`X`$ all sites with native degree in $`J`$ different from four, and the endpoints in $`X`$ of interbag edges. At most $`p_X`$ sites have degree below four and their total deficiency is at most $`p_X`$. The sum of native degrees in $`X`$ is at most $`2|E(X)|+b_X\le4s+b_X`$. Consequently at most $`p_X+b_X`$ sites there have native degree five. The interbag edges supply at most $`b_X`$ additional seeds. Altogether there are at most $`2(p_X+b_X)\le12`$ seeds.

If the native degree-four sites of $`J`$ had empty 3-core, take any order that peels them with at most two remaining degree-four neighbors. Restrict this order to the nonseeds in $`X`$, placing the seeds first. Each added site has at least two earlier ordinary neighbors in $`X`$. Indeed all four of its native edges stay in this bag and at most two end later. The first sixty sites would induce at least $`2(60-12)=96`$ edges. Pruning once more gives a component of minimum degree two and average degree at least $`16/5`$. But $`P(16/5)=38001/625>60`$. The contradiction proves there is a nonempty owner 3-core for every stalled prescription.

## Charging the quotient edges

For every induced set $`U`$, even disconnected, we have
```math
                    |E(U)|\le 2|U|+\frac{2|U|}{159}.
```
Restrict the two quotient forests to the occupied bags and surviving interbag edges. Orient each forest toward roots and charge every edge to its tail. Each occupied bag receives at most two charges. If it contributes $`s`$ sites and at most $`2s-2`$ internal edges, its bound of $`2s`$ pays all its charges.

Every other occupied bag has $`s\ge159`$. A singleton already pays its charges. At orders two and three the girth rules out $`2s-1`$ edges. At larger orders a graph with at least $`2s-1`$ edges has average at least $`4-2/s>2`$, so its pruned subgraph has a component of minimum degree two and at least this average. Thus $`s\ge P(4-2/s)`$. Starting with $`s\ge3`$ and rounding upward gives successively $`s\ge73,157,159`$. Each large bag can contribute at most two unpaid edges, and there are at most $`|U|/159`$ such bags.

## Physical boundary induction and the original three-flow

The [simultaneous pin induction and low-site marking proof](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md#realizing-both-groups-including-their-overlap) apply with this hereditary class. When a site has degree plus pin count at most three, remove it and lift using its two free genuine legs. Otherwise the stalled-prescription lemma supplies a nonempty owner 3-core. Pass the direct pins to the complementary components and apply the [owner parity and marking composition](ITERATED-OWNER-THREE-CORES-FORCE-PHYSICAL-EXTENSION.md#the-boundary-assertions-carried-through-a-step). A doubly pinned site has degree at most three and lies outside the core, so the genuinely frozen core owners still belong to disjoint stars. When a marking has two different free labels at a removed site $`x`$, orient those legs oppositely and its other three incidences coherently. The new star of requests at $`x`$ is compatible with the old external star by simultaneous pinning, including a shared owner. When the free labels agree, transfer their label to the edges meeting $`x`$ and apply induction in each component.

There is one further numerical hypothesis in the proof of the exact unpinned marked sums. Each component of $`J-x`$ must have at least one old genuine leg when a site $`x`$ of degree at most three is removed. At order $`s\ge4`$ the charging bound gives at least $`s-4s/159-3>0`$ such legs. At smaller orders the internal graph is a forest and the count is at least $`3s-1`$. Thus if the genuine legs have one common label per component, those labels transfer to the five incidences at $`x`$. The original singleton-or-bridge conclusion follows as before.

For the [global socket count](ITERATED-OWNER-THREE-CORES-FORCE-PHYSICAL-EXTENSION.md#a-global-density-estimate-independent-of-recursion-depth), let $`K`$ be the obstructing set of order at least 29. Write $`w\le11`$ for its sites of degree below five, $`\Delta\le6`$ for the total positive deficiency below four, and $`s_B,s_U`$ for its degree-five sites in the removed slices and terminal components respectively. The frontier gives $`s_B\le\Delta_B`$ and at most $`w`$ incidences from retained terminal vertices $`U`$ to the rest of $`K`$. The charging bound sums over all terminal components and gives
```math
          s_U\le w+\Delta_U+4|U|/159,\qquad
          |K|\le2w+\Delta+4|K|/159\le28+4|K|/159 .
```
This forces $`|K|\le28`$, a contradiction. The required socket counts and the [physical extension across the original shore](A-SUBCUBIC-EXTERIOR-COMPONENT-FORCES-EXTENSION-ACROSS-A-TRIANGLE-TREE.md#a-bridge-block-prevents-failure) follow.


## Canonical bags and dense examples

Two sites belong to the same ordinary three-edge-connected class if no edge cut of size at most two separates them. This equivalence partitions the sites even when the physical edges induced by a class do not connect it internally. Every two distinct quotient vertices still have a separating cut of size at most two, since the original cut cannot split any class. The quotient is a cactus, allowing bridges and cycles of length two. Indeed a noncactus block contains a theta, whose two branch sites cannot be separated by two edges. Put all but one edge of each cycle, together with all bridges, in one forest; the omitted edges form a second forest by the cactus block structure. This proves the canonical class criterion, using only original edges in each class. [Mehlhorn, Neumann and Schmidt, Section 10](https://people.mpi-inf.mpg.de/~mehlhorn/ftp/CertifyingEdgeConnectivity.pdf#page=16).

There is another canonical choice. Take the maximal vertex sets whose induced graphs support two edge-disjoint spanning trees, including singletons. These sets partition the sites. If two such sets meet, contract their intersection to a point in each spanning tree of the second set and select a spanning tree of each resulting graph. Adding the selected edges to the two trees of the first set gives two edge-disjoint spanning trees on the union.

The quotient of these maximal sets has no nontrivial vertex set supporting two edge-disjoint spanning trees, since two quotient trees would lift using the two trees in each bag. Its edges are therefore coverable by two forests. Indeed if not, take a smallest violating quotient set of order $`s`$. Its proper subsets have at most twice their order minus two edges. A partition of the set into $`k\ge2`$ parts then leaves at least $`(2s-1)-2(s-k)=2k-1`$ edges between parts. This would give two edge-disjoint spanning trees by the tree-packing theorem. Hence it suffices to check the average-degree bound inside the maximal sets supporting two edge-disjoint spanning trees. [Nash-Williams's tree-packing theorem](https://doi.org/10.1112/jlms/s1-36.1.445).

Every simple subcubic graph is also an allowed quotient. At order $`s\ge4`$ the degree bound gives $`3s/2\le2s-2`$; simplicity suffices at smaller orders. Thus the theorem permits three-edge-connected cubic quotients, including families of unbounded treewidth. The criterion also composes at arbitrarily many partition levels if each intermediate quotient is covered by two forests. Indeed among any $`a`$ occupied leaf bags the interbag edges sum to at most $`2(a-1)`$, by adding the bounds $`2(k-1)`$ at the internal partition nodes with $`k`$ occupied children. Flattening the hierarchy therefore gives the same two-forest quotient condition.

For an example, take any connected simple three-edge-connected cubic graph on $`m`$ vertices as quotient. At each vertex put a copy of the [connected tight degree-three/five graph](EXACT-THREE-FLOW-RESPONSES-UP-TO-MAXIMUM-AVERAGE-DEGREE-FOUR.md#consequence-for-the-original-shore) on 1,320 sites. Each copy has twice as many edges as sites, two terminal legs at each degree-three site, and girth at least nine. The [edge-connectivity check](verify_physical_responses_across_two_cuts.py) verifies it is three-edge-connected. Realize each quotient edge by one physical edge between degree-three sites of the two bags, using each site at most once. Degree-three sites within a copy are independent. A new cycle uses a closed trail of at least three distinct quotient edges, and inside each visited bag its successive owners have distance at least two. Girth therefore remains at least nine.

A cut of size at most two cannot split any copy, and cannot split the quotient. Consequently the entire physical graph is a single ordinary three-edge-connected class. Writing $`n=1320m`$, it has $`2n+3m/2`$ ordinary edges. Its average degree is $`4+1/440`$, its excess grows linearly in its order, and it has its cubic quotient as a minor. Thus it can also have unbounded treewidth. The family occurs below an ordinary owner layer by attaching a separate outer cubic owner to each missing incidence, using compatible orders and [girth-preserving spoke switches](CUBIC-DEGREE-FIVE-NETWORKS-AND-A-SINGLE-EDGE-PARITY-SWITCH.md#a-cubic-defect-component-with-every-owner-attached). The theorem leaves open terminal graphs admitting no partition into internally sparse bags with a two-forest quotient.
