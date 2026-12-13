# Exact BEC for two-sided sparse-interface piece partitions

**Scope:** Exact-product BEC theorem when both inputs admit large pieces with uniformly sparse edges leaving each piece. Piece orders can differ, and there are no restrictions on either piece quotient or on internal edges. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Theorem

Fix c>0. For sufficiently small fixed δ>0 and sufficiently large degree caps a,b, the following holds. Let H,F have order n, degree caps a,b and (a+1)(b+1)≤n+1. Partition H into parts of orders between ca and a+1, and F into parts of orders between cb and b+1. Every vertex of H has at most δa neighbors outside its own part, and every vertex of F has at most δb neighbors outside its own part. Then H and F pack. Nothing is assumed about the internal graph in each part. By Sauer–Spencer it is enough to consider n≤2ab for the version without an extra forbidden board.

## The incidence grid exists at the exact product

Let α_i and β_j be the two lists of part orders. There is a simple bipartite incidence graph G on the parts with row degrees α_i and column degrees β_j. Equivalently, there is one slot for each edge of G and each part participates in as many slots as it has vertices. To check the bipartite degree criterion using integral max flow, for a row subset of size k it suffices that its total demand be at most Σ_j min(k,β_j). If k≥b+1 the right side is n. Otherwise Σ_j min(k,β_j)≥kn/(b+1)≥k(a+1)− k/(b+1)>k(a+1)−1. By integrality this meets all demands, since each α_i≤a+1. This is the exact-product arithmetic, including the final subtraction of one.

Independently in each part on each side uniformly permute its vertices into its incident slots. Match the two labels occupying each grid edge. This is a bijection. A pair of source vertices from one part cannot both land in one target part, because G is simple. Hence a conflict always has at least one **external** graph edge, meaning its endpoints lie in different parts of that input.

## Local lemma on four-assignment events

For each possible source edge, target edge, and orientation of the two placements, forbid the canonical four-assignment event specifying both source and both target labels at their required slots. A possible placement determines its grid edge uniquely from the two parts. Drop impossible events (including internal–internal edge pairs). Each event has probability at most O_c(1/(a²b²)), since when two entries are in the same part their labels are sampled without replacement and the part has size at least a fixed fraction of its cap.

Use the lopsided graph joining events sharing any slot or label **within the same permutation**. This is the canonical injection framework of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63), also verified for products of independent permutations in the [reservoir proof](bec-frugal-exception-reservoirs.md). It suffices to bound the sum of event probabilities touching any one coordinate. Overcount by counting events with an external F-edge and then, symmetrically, events with an external H-edge:

- For a fixed source label u there are at most a candidate source neighbors. There are at most nδb oriented external target edges. Thus at most a·nδb pairs need be counted, giving mass O_c(δ n/(ab)).
- For a fixed source slot (i,j), the source endpoint is in part i and the target endpoint in part j. Their respective oriented candidate incidences number at most (a+1)a and (b+1)δb, giving mass O_c(δ).
- For a fixed target label v its external target degree is at most δb, while there are at most na oriented source incidences. This again gives O_c(δ n/(ab)).
- A fixed target slot (i,j) has the same incidence count as the source slot. These bounds remain valid when the paired slot does not actually exist, since the count is only an upper bound.

The external-H contribution exchanges the two roles. Since n≤2ab, every coordinate has probability mass O_c(δ). Each event touches at most eight coordinates, so the sum of bad-event probabilities in its dependency neighborhood is O_c(δ). Taking charges twice the event probabilities satisfies the lopsided local lemma for δ sufficiently small (and caps sufficiently large). Some occupancy of the grid has no conflict. This proves the theorem.

### Optional forbidden placements

With the same incidence graph and n≤2ab, the argument allows a prescribed forbidden board if each vertex is incident to at most σab forbidden pairs and each **used** part rectangle P_i×Q_j has at most σab forbidden pairs, for sufficiently small fixed σ. A forbidden placement specifies just its source label and target label at their common grid slot, with probability O_c(1/(ab)). At a label the first bound, and at a slot the second bound, each gives O_c(σ) additional mass. Include those canonical events in exactly the same lemma. A global forbidden-degree cap alone does not bound a particular used rectangle.

## Balanced equality family

Let even a=b, n=b²+2b. In each graph use b parts of order b+1 and one of order b. Leave a positive fraction of the full parts as isolated cliques. In the other full parts start with cliques, remove a 2t-regular circulant with t a sufficiently small fixed fraction of b, and link these parts around a cycle with t disjoint matchings per consecutive pair. Use a clique in the part of order b. This preserves cap b and the modified parts have exterior degree 2t; isolated cliques have none. The two graph partitions and their internal removed edges need not be aligned. Both graphs attain cap b and (b+1)²=n+1. Each graph has a linear number of vertices with complete high neighborhoods, and both fail upper-cut discrepancy by taking a union of many isolated cliques. The grid theorem still applies. The example is not claimed to exhaust the theorem's piece configurations.

**Audit and attribution.** Source and target slot charges count all edge orientations only up to an absolute constant. Part size lower bounds are used in the atomic event probabilities and not in the degree criterion. Edge conflicts inside both input parts are excluded by the simple incidence graph, not estimated by the local lemma. The proof draws on the classical degree criterion for a zero-one matrix and the canonical injection lemma of Lu–Székely. The named conjecture originates with [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. [Kim–Liu](https://arxiv.org/html/2612.10346v1) addresses asymptotic and bounded-cap regimes; no claim is made about priority for this structured case or the unrestricted conjecture.
