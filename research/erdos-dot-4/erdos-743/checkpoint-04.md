# Checkpoint 04: matched cut-and-graft swaps

Fix a lower decomposition of K_m and start the new color as a spanning
star at x. An old edge uv transferred to the new color is paired with
a spoke xv transferred to that old edge’s donor, where v is the child
in the intended new tree rooted at x. This is the matched trade model;
no transfers between lower colors. Each used lower color replaces one
old vertex u by x in its vertex set, by preservation of its order.
Its old tree T is cut along a set F of edges containing the whole
vertex star of u. The remaining components, including {u}, have a
quotient tree with one edge per cut. Each component other than {u}
receives exactly one spoke from x: otherwise disconnected or cyclic.
Each cut edge transferred to the new color must be oriented toward
the endpoint receiving the donor spoke, because the top tree is
rooted at x and every vertex has a unique parent. Orienting the quotient
with indegree one on every component except {u} forces all cut edges
to be oriented away from u in T. The donor reattaches every non-u
component at the child endpoint of its cut edge from its parent
component. Its whole unrooted shape must match T.

Conversely, choose either nothing or a vertex u and a cut F as above in
each donor; reject choices unless the graft preserves the donor shape.
Combine the directed cuts. If no vertex has two incoming cuts and
there is no directed cycle, the new color consists of these cut arcs
plus x-spokes to exactly their parentless vertices, hence is a tree.
This characterizes all matched one-step trades. It does not cover assigning a
spent spoke to a different donor; see below. It is not a
claim about arbitrary extensions with exchanges among lower colors.

## A strict improvement and a remaining obstruction

A fixed shared-endpoint path packing from checkpoint 03 can extend at
m=5 by cut-and-graft to P_6, although no whole-donor-star trade works.
For the specific Walecki version in the checker, the cuts at donor orders
5,4,3,2 are respectively (), ((0,2),), ((4,1),(1,0)), (). Incoming children
are 2,1,0, so add x→3 and x→4 in the top path; its order along the path is
3,x,4,1,0,2. The order-three donor trades away both edges, so it moves leaf
4 out, keeps vertices 0,1 and forms the path 0,x,1. The order-four donor
trades one leaf edge; its other edges remain.

For any lower path packing in which all old leaves belong to S, adding
a path by matched cut-and-graft requires m−2 ≤ 2|S|. A used donor cannot
delete an interior vertex u, since all its incident edges must be cut
and would give two children at u in the top path's directed forest.
Thus u∈S. Distinct used donors must delete different u, since each
uses at least one outgoing arc from u. A donor receives at most two
spokes at x, since its shape is a path, so there are at most 2|S| cut
edges. The new path requires at least m−2 cut edges. For the Walecki
packing S has size two, so this stronger model fails at all odd m≥7.

This obstruction survives widening the swap to arbitrary cuts but not
rechoosing the lower packing. A full induction would need control of
the lower embedding or trades among lower colors, not just a larger
set of donor-root operations.

## Further prior-art checks

- Read Gyárfás, [Packing trees into n-chromatic graphs](https://users.renyi.hu/~gyarfas/Cikkek/159_treepack.pdf), Theorem 2 and proof. The n-chromatic-host formulation is logically equivalent to the clique formulation: the extension theorem lifts an existing exact clique packing using a labeled copy over each necessary color-pair, and the class of hosts includes K_n. It does not resolve the conjecture.
- Read first-page scope of Maciej Cisiński [arXiv:2611.04674](https://arxiv.org/abs/2611.04674): online packing of the three largest trees, with a 2-degeneracy argument for their predecessors. Not a packing of the whole sequence.
- [Palomar API query](https://data.palomar-registry.org/api/v1/results?q=Erdos%20743): exactly one returned record, PALOMAR-2026-12-04-000052, only the classical Bollobás variant through order floor(n/sqrt(2)); no Lean check performed. [Hexagon API exact name query](https://hexagonmath.org/api/v1/works?q=tree%20packing%20conjecture&per_page=100) returned no hits. [OpenAI contents index](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md) did not match full name, Erdős number or author pair. Ulam exact problem PDF endpoint returned 404. Luong-Le–Isaak exact PDF URL delivered an HTML barrier; restricted theorem scope verified via author abstract.
- Repeated the [Left to Solve search](https://api.github.com/search/issues?q=repo%3Alefttosolve2%2Fopen-math-agents%20%22Erdos743%22&per_page=100) with per_page=100: all 55 of 55 hits returned and incomplete_results=false, replacing the truncated first-page count in checkpoint 01. Reviewed all titles and target-specific entries in batch bodies. R1 is the conditional reduction; H1 is stars-or-paths. No result claiming the unrestricted R1.H2 appeared in this query. This is a bounded metadata search, not Lean verification.

## Why the matching restriction matters

The old parent edge of a vertex v in the new tree and the spoke xv
now absent from the new tree need not go to the same donor color.
Allowing that changes the problem. Given a labeled top tree R, take F
in each donor to be exactly its old edges in R. For a nonempty F,
a donor can choose any singleton component u of T−F to disappear.
Each other component must receive exactly one x-spoke at a vertex not
adjacent to x in R, and the rooted graft must preserve the donor's
unrooted shape. The spent spokes must be partitioned across these
per-donor choices. This is the exact *unmatched* model with no direct
old–old color transfers. The condition on the disappearing u in particular
survives removal of the matching restriction, but the two-parent
obstruction above does not automatically survive.

For the shared-endpoint path families at m=5,7,9, the companion
unmatched checker finds a spanning path and verifies every resulting
tree shape and the full edge partition independently of its search.
At m=7, for instance, the new path is 0,1,7,2,3,6,5,4, and its disused
spokes at old vertices {0,3,4,5,6} are grafted into orders 7,4,3 in
groups {0,3}, {4,5}, {6}. Thus the proved matched obstruction is not an
obstruction to flexible assignment, even without transfers between
lower colors. This gives a concrete route to try: pack the cut
components into the available spokes at the same time as embedding
the top tree. Automorphism root types constrain the allowed endpoint
sets, so finding a matching for a fixed labeled top tree does not
solve the remaining problem of choosing that labeling.

The matched checker separately exhausted 13,130 representative K6
packings against all 11 possible seven-vertex top shapes; every pair
passed. This exhausts the search for a matched fixed-packing failure
when m≤6 (the m=7 example is the first order), not for the unrestricted
conjecture. The packet includes both exact scripts and the search
outputs. No reservation or novelty claim.
