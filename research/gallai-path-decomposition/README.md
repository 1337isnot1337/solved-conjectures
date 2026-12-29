# Gallai’s path decomposition conjecture

**Earlier special class.** [Idris Ali Shaik’s October paper](https://hexagonmath.org/pdf/2610.00286v1#page=1) proves Gallai’s bound when at most two vertices have more than three neighbours in the subgraph induced by even-degree vertices. The two specified vertices can each receive at least two path ends, with potentially different decompositions. This is relevant to the endpoint requirements in the block argument below.

Tracking issue: [#1131](https://github.com/1337isnot1337/solved-conjectures/issues/1131).

The target is the full [Erdős #583](https://www.erdosproblems.com/583): the edges of every finite connected simple graph on $`n`$ vertices partition into at most $`\lceil n/2\rceil`$ nonempty simple paths. Paths are edge-disjoint, not necessarily vertex-disjoint. This is neither Gallai's longest-path intersection question nor the resolved Erdős–Gallai linear cycle-and-edge decomposition problem. The [contemporary catalogue](https://mathworld.wolfram.com/GallaisPathDecompositionConjecture.html), [Chu–Fan–Zhou](https://doi.org/10.1016/j.disc.2025.114725), [Zhang–Liu–Hong](https://arxiv.org/html/2611.21673v1), [Lin–Yang](https://arxiv.org/abs/2610.37173), and [Kim, §7](https://arxiv.org/abs/2610.07840v2) distinguish known partial results from the unrestricted problem. The original source is [Lovász, *On covering of graphs*, 1968, pp. 231–236](https://www.researchgate.net/publication/268652766_On_covering_of_graphs). Source and duplicate checks are recorded in #1131. See the [exact fixture checker](verify_block_gluing.py).

## Exact composition across the block-cut tree

Let $`p(G)`$ denote minimum path count. Use the usual blocks of a connected graph, counting each bridge as a two-vertex block. The one-vertex graph has path count zero, and below assume at least one edge. For each block $`B`$ choose an arbitrary path decomposition $`\mathcal D_B`$. For an articulation vertex $`v`$ in $`B`$ let $`e_B(v)`$ be the number of paths of $`\mathcal D_B`$ ending at $`v`$. Set
```math
E_v=\sum_{B\ni v}e_B(v),\qquad m_v=\max_{B\ni v}e_B(v),\qquad
J_v=\min\{\lfloor E_v/2\rfloor,\,E_v-m_v\}.
```
Then
```math
p(G)=\min_{\{\mathcal D_B\}}\left(\sum_B|\mathcal D_B|-\sum_vJ_v\right).
```
The minimum ranges over **joint** endpoint profiles within each block; marginals at different vertices of the same block cannot be optimized independently.

At a fixed $`v`$, endpoint paths in different blocks may be paired. The complete multipartite graph on endpoint tokens, one part per block, has maximum matching size $`J_v`$. The two terms are immediate bounds. If the largest part has more than half the tokens, pair every token outside it with a distinct one inside. Otherwise pair across parts until attaining the floor of half: if a maximum matching leaves two or more unmatched in one part, every matched edge must meet that part, or it could be replaced by two matches to unmatched tokens. In that case this part necessarily has more than half of all tokens, a contradiction.

Take these matchings simultaneously at all cut vertices, concatenating paired paths. To see that the result is a collection of simple paths, read any concatenation as a walk through the block-cut tree: crossing a join changes block, and two successive joins in the same local path are at distinct cut vertices. Therefore the walk has no immediate backtracking and cannot repeat a block or form a cycle. Two distinct visited blocks intersect, if at all, at a cut vertex whose unique block-cut-tree route is the length-two walk between those blocks. If both blocks use that vertex, it is exactly the join between them; neither local simple path uses it elsewhere. Thus there are no repeated graph vertices in a concatenation. Each match saves one path and edges still partition exactly.

Conversely, restricting any global simple path to blocks cuts it into contiguous fragments: leaving and re-entering a block would have to revisit an articulation vertex by the block-cut tree property. The fragments yield local decompositions, and the actual joins form valid multipartite matchings at cut vertices, never exceeding $`J_v`$. This proves equality.

Given finite tables of attainable joint profiles and minimum path counts for each block, the minimization can be done by a tree dynamic program. Root the block-cut tree. A block considers the local table and its child contributions, and sends a minimum cost for each possible endpoint count at its parent cut vertex. A cut vertex aggregates its child choices by keeping the sum and maximum of their endpoint counts as two integer state variables, then adds the parent count and subtracts $`J_v`$. The state variables are bounded by the degree of the cut vertex, so the work beyond the supplied local tables is polynomial. In particular bounded block order allows a polynomial exact algorithm by finite local enumeration, without making a claim about general polynomial-time computation of the path number.

## Optimal splits for prescribed branches of a single articulation

Suppose connected pieces $`G_i`$ meet only in one common vertex $`v`$ and are otherwise disjoint. Start with specified decompositions, with path counts $`p_i`$ and $`e_i`$ paths ending at $`v`$. If an internal path visits $`v`$ one may split it there, gaining two endpoint tokens at cost one path. The available split capacity is $`c_i=(d_{G_i}(v)-e_i)/2`$. Put $`P=\sum_i p_i`$, $`E=\sum_i e_i`$, and take $`j`$ with $`e_j=\max_i e_i`$. The best count obtainable by any such splits followed by cross-piece joins is
```math
P-\min\left\{\lfloor E/2\rfloor,\;E-e_j+\sum_{i\ne j}c_i\right\}.
```
In fact if $`s_i`$ splits are taken, $`S=\sum_i s_i`$, the saving from $`P`$ is
```math
\min\{\lfloor E/2\rfloor,\ E+S-\max_i(e_i+2s_i)\}.
```
This is at most the asserted value because the maximum includes $`e_j+2s_j`$. If $`e_j\le\lceil E/2\rceil`$ no splitting is needed. Otherwise take exactly $`\min(e_j-\lceil E/2\rceil,\sum_{i\ne j}c_i)`$ splits outside piece $`j`$. The final endpoint count in any other piece is at most $`E-e_j+2(e_j-\lceil E/2\rceil)\le e_j`$, so the maximum remains $`e_j`$ and the upper bound on savings is attained. This is an exact reassembly result for supplied decompositions, not an assertion that their starting local counts were optimal.

## A rooted reduction for a minimum counterexample

Let $`G_i`$ be the branches at an articulation vertex $`v`$, each including $`v`$. Suppose every branch admits a decomposition into $`p_i\le\lceil n_i/2\rceil`$ paths, where $`n_i=|V(G_i)|`$, with at least
```math
w_i=\max(0,\,2p_i-(n_i-1))
```
paths ending at $`v`$. Then $`G`$ satisfies the Gallai bound. Indeed $`w_i\le2`$; pair just these designated endpoint tokens across branches. If their total $`W\ge3`$, the largest part has size at most two, so the matching saves $`\lfloor W/2\rfloor`$; this is enough since $`2\sum_i p_i\le n-1+W`$. If $`W\le2`$ that last inequality already gives $`\sum_i p_i\le\lceil n/2\rceil`$.

In a smallest counterexample an even-order branch with odd terminal degree automatically satisfies the rooted requirement by endpoint parity and minimality. An odd-order branch satisfies it if it has a decomposition of at most $`\lfloor n_i/2\rfloor`$ paths, or if it has even terminal degree and its one-leaf augmentation is strictly smaller than $`G`$. For the latter, attach a leaf at $`v`$ and apply minimality. The path containing the added edge is either that edge alone, yielding one unit of slack upon deletion, or leaves an endpoint at $`v`$ in the restriction. With even terminal degree this implies at least two endpoints. This identifies concrete articulation configurations that cannot occur in a smallest counterexample; it does not assert that all articulation configurations are excluded.

Splitting a path and joining across an articulation are classical moves; see [Zhang–Liu–Hong, §2.1](https://arxiv.org/html/2611.21673v1) for recent sharp special-class reductions and the [external endpoint-budget program](https://github.com/xiaoyuyu6420/gallai-path-decomposition) for a different global invariant. No priority is asserted for the elementary moves. The full conjecture remains open.

## Two-vertex separators

[Exact two-port gluing](TWO-PORT-GLUING.md) classifies possible joins by the two endpoints and keeps one additional disjoint-pair statistic per side. It gives the exact splice value for supplied local decompositions in polynomial time. The [independent checker](verify_two_port_gluing.py) uses direct concatenation instead of the profile formula.

## Obtaining and testing local budgets

- [Tree-decomposition counts](TREEWIDTH-COUNTS.md) optimize over all local edge groupings and count unlabeled optima. The [checker](verify_treewidth_dp.py) independently compares both outputs with exact path enumeration.
- [Pendant-edge probes](PENDANT-PROBES.md) recover capped and uncapped root budgets via exact ordinary path numbers. Saturated probes transfer Fan's theorem to endpoint bounds outside marked vertices and give a rooted criterion for all branches at one cut vertex. The [checker](verify_pendant_probes.py) tests the transfer and two- and three-copy counts.

- [Exact branch replacement](BRANCH-REPLACEMENT.md) replaces all but one branch at an articulation by leaves and adds one scalar cost per replaced branch. It gives a two-copy rooted-defect test and a minimum-counterexample reduction. The [checker](verify_branch_replacement.py) compares the exact value with direct enumeration.

## Cuts in edges

[Connector rings and bridge trees](CONNECTOR-RINGS.md) give exact gluing costs across edge cuts. The formula applies to ear subdivisions and constrains degree-one and degree-two supports in a smallest counterexample. See the [direct checker](verify_connector_rings.py).

[Degree-two triangle contacts](DEGREE-TWO-CONTACTS.md) show that the two neighbors of any degree-two vertex in a smallest counterexample have degrees of the same parity, each at least four. The correction of 24 December 2026 withdraws the earlier odd-degree conclusion and gives two counterexamples to the path-cycle inference used there. Marked Walecki partitions also absorb a new triangle ear on any existing edge of an odd clique with a matching or star deleted, within the stated deletion bound.

[Reserved-tree pairing](RESERVED-TREE-PAIRING.md) removes low-degree vertices in pairs while keeping a spanning tree. If there are two or more such vertices, the core of a smallest counterexample has an edge cut of size at most two and admits a sparse quotient with at most one support per part.

[Two-edge closures and terminal parity](TWO-EDGE-CLOSURES.md) give inductive savings from closing paths on both sides, require even degrees at both distinct ports on each tight odd side when both sides are tight and odd, and identify when a cut of the core remains a two-edge cut after restoring the low-degree vertices.

[Copy amplifiers](COPY-AMPLIFIERS.md) turn a tight odd side with a simultaneous endpoint lock into a counterexample on twice its order. A patterned one-factorization controls the path count to bounded additive error for an arbitrary list of marked ports, allowing repetitions.

[Shared-terminal amplification](SHARED-TERMINALS.md) identifies several marked vertices across copies rather than adding connector edges. It converts an exterior-endpoint deficit into a finite counterexample and computes the exact asymptotic path count per copy by a finite, rational path-pattern LP.

[Universal marks and endpoint representatives](ENDPOINT-REPRESENTATIVES.md) express the exact apex-avoiding path cost by a Hall deficiency. A published Lovász–Bucić–Montgomery endpoint bound makes this deficiency zero for a universal apex. Together with a symmetric template, it proves the sharp shared-terminal rate for any number of universal marks and arbitrary edges among private vertices.

[A dominating pair of marks](DOMINATING-PAIR.md) suffices for the shared-terminal bound even without universal marks. The two-copy profile and cyclic lift prove the finite Gallai ceiling at every even copy count of at least six.

[Dense largest pieces of cones](DENSE-CONES.md) combine rooted Walecki constructions with zero-cost replacement of arbitrary secondary pieces, yielding exact finite path counts.


## Mixed terminal neighborhoods and cycle clusters

- [Endpoint gaps](ENDPOINT-GAPS.md) minimize free paths when attaching spokes to a fixed private partition, and make the two-terminal attachment search exact.
- [Alternating spokes](ALTERNATING-SPOKES.md) lift heterogeneous terminal neighborhoods using two copy types. An exact endpoint-graph shortage formula isolates the remaining obstructions.
- [Pseudoforests](PSEUDOFORESTS.md) and [matched breakpoints](MATCHED-BREAKPOINTS.md) handle forest and cycle interfaces, including overlap among breakpoint candidates and pooled charges.
- [Cactus lifts](CACTUS-LIFTS.md) splice across vertex-disjoint cycles without a triangle exception and extend to certain intersecting cycles with disjoint reserves.
- [Cyclic hub splices](HUB-SPLICES.md) treat bouquets, including overlapping bouquets with disjoint allocations. [Bridge-forest gluing](BOUQUET-BRIDGES.md) removes all forest attachment restrictions when every cycle-edge component is a bouquet or a single cycle.
- [Cycle-chain lifts](CYCLE-CHAINS.md) add an arbitrary chain of cycles as another bridgeless component, using a three-path parity repair when its end neighborhoods disagree.
- [Full private-cactus theorem](FULL-CACTUS.md) covers all arrangements of private cycles by cutting a directed Euler circuit at leaf-cycle marks, then repairing the endpoint parity as needed.
- [Generalized theta blocks](THETA-LIFTS.md) go beyond cacti by routing unused paths between two common hubs, with exact reserve and parity repairs.
- [Private subdivisions](SUBDIVISION-LIFTS.md) handle arbitrary multigraph core topology by pairing arms through one core vertex at a time, with a mixed-length corollary.
- [Once-subdivided cores](ONCE-SUBDIVIDED.md) handle all triangle-free simple cores at the one-interior boundary, with repairs for some triangle-rich cores.
- [Rooted cactus insertion](ROOTED-CACTUS.md) absorbs cycle trees at a single root by subdividing an existing endpoint edge without overspending its budget.
- [Simple-core subdivisions](SIMPLE-CORE-SUBDIVISIONS.md) remove the triangle condition at the one-interior boundary by absorbing exceptions into paths at a median contact.
- [Short mixed subdivision cycles](SHORT-SUBDIVISION-CYCLES.md) admit core triangles with two interiors and isolate the fixed-mark obstruction at a square.
- [Multigraph-core subdivisions](MULTIGRAPH-SUBDIVISIONS.md) cover all routes with at least one interior (two on loops), closing the short parallel-pair and loop cases.
- [Matching of unsubdivided edges](MATCHING-SUBDIVISIONS.md) covers every simple core, repairing the two-interior square using a core path endpoint or disjoint core reserves.
- [Forest of unsubdivided edges](FOREST-SUBDIVISIONS.md) permits adjacent direct edges under a core-parity condition, and replaces global matching by a cycle reserve test.
- [One-interior cycle capacity](ONE-INTERIOR-CAPACITY.md) uses exact endpoint-word costs and capacitated matching to assign undominated midpoints without external spares.
- [Pooled insertion budget](POOLED-INSERTIONS.md) optimizes all allowed midpoint placements jointly with two ordinary bipartite matching steps.
- [Interior anchors in an unsubdivided forest](FOREST-ANCHORS.md) enlarge the pooled optimizer's host choices, with an exact compatibility test for consecutive arcs.
- [One-contact cycle insertions](ONE-CONTACT-ANCHORS.md) allow host paths to reenter the same direct-edge tree, using greedy arc orientations to retain independent placement.
- [Standalone splice fallbacks](SPLICE-FALLBACKS.md) let the pooled optimizer consider incompatible options without needing more than one splice per final edge.
- [Grouped fallback hubs](GROUPED-FALLBACKS.md) remove reserve exclusivity for forest cycles and optimize fixed leftovers by an incidence-forest recursion.
- [Joint splice and fallback optimization](JOINT-FACTORS.md) uses a bounded-weight bipartite general factor to choose splices and group-only hubs together.
- [Bridge-only host contacts](BRIDGE-HOSTS.md) allow pending cycles to split finished paths that have no local path in the cycle block.
- [Bridge pairing with marked cycles](BRIDGE-PAIRINGS.md) gives an exact one-hub shortage and optimizes interacting bridge pairings on a tree.
- [Fixed endpoint links in marked bridge forests](BRIDGE-LINKS.md) optimize re-pairings even when fixed paths couple distinct variable trees.
- [Selectable marks in bridge-forest splices](BRIDGE-MARK-PROFILES.md) optimize all three terminal labels and the order of cycles sharing an anchor.
- [Three-state shortage for bridge splices](BRIDGE-MARK-SHORTAGE.md) gives a label priority, canonical local order, and smaller direct optimizer.
- [Closed local pairing for bridge splices](BRIDGE-LOCAL-PAIRING.md) consolidates E marks and removes the recursive stock search per incoming count vector.
- [Quadratic bridge-splice joins](BRIDGE-QUADRATIC-JOIN.md) aggregate weighted child rows using a signed surplus and the distinguished arm roles.
- [Linear bridge-splice joins](BRIDGE-LINEAR-JOIN.md) collapse integral ordinary-row choices to one common tradeoff and retain a constant number of score records.
