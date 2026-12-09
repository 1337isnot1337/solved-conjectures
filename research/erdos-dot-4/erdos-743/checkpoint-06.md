# Checkpoint 06: branching collisions and a root-free graft obstruction

In the common-endpoint path packing from checkpoint 03, let A,B be the old
common leaves, U the m−2 other vertices. The colors a(w) of Aw and b(w)
of Bw each biject U to the lower colors except the single edge AB.
Define π=b⁻¹a, a permutation of U.

Try to add the top tree rooted at the new x, with depth-two pivots
A,B, branch counts s,t at those pivots, and all other leaves adjacent
to x. Under the whole-donor-star model using only pivots A and B, the
criterion is precisely that there is S⊂U, |S|=s, with
|U ∖ (S∪π(S))| ≥ t. In fact S is the set of leaves moved to A; leaves
T moved to B must not lie in S (spent spokes are unique), nor lie in
π(S) (a donor used at A may not also be used at B). Each donor star
here has just one edge at either endpoint, so these are all constraints.

Take whole π-cycles for S until the remaining quota fits into a cycle,
then take a contiguous block from the latter. This yields |S∪π(S)|≤s+1
and works for every s+t≤|U|−1. On the tight line s+t=|U| it works
if and only if S is invariant under π, i.e. s is a subset sum of the
cycle lengths. This is exact for those pivot labels and top root only;
other roots, other pivots and unmatched swaps can change feasibility.

A refinement of the flexible-vertex bound: if d(v) is odd and v is
nonflexible, the local slack in CP05 is d(v)−2c(v)−2|H(v)|, an odd
nonnegative integer, hence at least 1. Consequently every forest-edge
coloring of K_m into m−1 trees has at least 3 flexible vertices when
m is even and m≥4. Indeed (m−1)|G|≥2(m−1)+(m−|G|), which rearranges
to m|G|≥3m−2. The two-good bound is sharp at odd m by CP03.

For the exact Walecki construction and A=∞, B=0, this permutation
has a closed form. The path starting at ∞ via j (1≤j≤k−1) ends at
0 via 2j−1; the path starting via j+k ends via 2j. The long path of
cycle j=0 starts via k, ends via 2k−1; the other path is AB. Thus
π is multiplication by 2 modulo 2k−1 in the coordinate w−1 on U.
At m=7 (k=3), its lengths are 1 and 4, so the tight branch pair
(2,3) cannot be obtained with these pivots and this root, whereas
every s+t≤4 can. When m−2=2^d−1, the permutation is cyclic left
rotation on d-bit words other than the all-ones word; tight feasible
sizes are subset sums of necklace-orbit lengths. This is an exact
arithmetic obstruction to the two-pivot whole-star move, not to actual
packing or to the flexible assignment of checkpoint 04.

The larger (m=8) mixed-shape run completed after checkpoint 05 was
staged: 12 sampled K8 lower packings, all 47 possible top shapes of
order 9 per sample. Preserve the later receipt general-grafts-expanded-results.txt
and reproduce with the seed and two stages ((7,30),(8,12)); no
inference of universal extendability.

Two-pivot checker validates the exact permutation formula and exhausts
all subset sizes at odd m=5⋯19. The bounded forward-citation check
found 43 indexed works citing Joos–Kim–Kühn–Osthus
(OpenAlex W2420798369), and four citing Janzer–Montgomery
(W4392933347), including Cisiński's strongest-three result. The
Semantic Scholar author-title lookup for the 1978 source returned 429.
Bollobás's Handbook of Combinatorics Theorem 4.3.4 explicitly credits
Hobbs (1981) for packing all diameter-at-most-three trees. It does
not give the fixed-lower-packing formula in its synopsis. The primary
Hobbs proceedings (Congr. Numer. 33, 63–73) have not been retrieved;
do not claim novelty of the CP05 graft or flexible-degree lemma.

## A capacity bound for unrestricted spoke assignments

Start from any fixed lower decomposition into paths, and let S contain
all their old endpoints. Fix a labeled top tree R, and let F=R−x be
its forest on old labels. Disallow transfers between two lower colors,
but permit unmatched assignments of spent spokes (checkpoint 04).
Write e_S for the number of edges of F with at least one end in S, and
w for the number of lower colors containing two F-edges incident at a
common vertex outside S. Then necessarily

    |E(F)| ≤ 2(e_S + w).

In fact each touched path donor has degree at most two at x after the
exchange, so contributes at most two old edges to F. It must lose
exactly one old vertex u and must contribute every donor edge incident
there. If u∈S, charge this donor to one of those old edges, incident
to S. Distinct donors charge distinct edges. Otherwise u was not a
path endpoint and both its donor edges appear in F, accounting for
one distinct color in w. This counting uses no pairing requirement
between an old edge and a replacement spoke.

For a top spider with r legs of length two, all others length one,
when x is its center the forest F consists of r disjoint edges and
isolates. Then w=0 and e_S≤|S|. For the common-endpoint path packing,
|S|=2, so r≤4 is necessary. This is sharp at m=9: the rooted witness
uses four length-two legs and verifies every lower path and the exact
edge partition. For m=11 and 13, r=5 fails with x pinned to the center,
but the checker exhibits full decompositions of the same shapes when
x is a middle or terminal vertex of a two-edge arm. The capacity check
therefore rules out forcing the central root, even under the broader
unmatched assignment model; it does not disprove root-free extension
or the Tree Packing Conjecture.

For these spiders a root-flexible attempt can select the new vertex role to
create usable same-color adjacent pairs in F, then keep the endpoint
assignments feasible via matching as in checkpoint 05. A spending bound
for one fixed root cannot substitute for that induction.

Erdős problem 743. Preliminary analysis; no resolution or reservation.

## A root-free obstruction to the unmatched one-step protocol

The preceding cap is not just a root-choice issue for bigger top
trees. For any integer r≥12, build R from a four-vertex path of
centers by attaching r disjoint new two-edge arms to each center.
Thus |R|=4+8r and the lower host has odd order m=3+8r. Take the
specific Walecki common-endpoint path packing of K_m. There is **no**
unmatched cut-and-graft extension to R from this fixed packing,
regardless of which vertex of R is assigned to x.

Call the 4r edges joining middle to terminal vertices of arms
terminal edges. They form a matching. Removing x destroys at most
one terminal edge, so at least 4r−1 must be supplied by lower donors.
The only lower path endpoints are S={0,∞}. Each used donor supplies
at most two old edges and loses one old vertex, whose whole old
donor star must be supplied. Count the terminal edges by where
their donors lost a vertex.

**Lost vertex in S.** Charge such a donor to an edge it supplies
that touches S. Charges are distinct. Each donor supplies at most
one terminal edge other than its charged edge. The number of terminal
edges supplied by these donors is therefore at most e_F(S)+p_F(S),
where the first term counts all F-edges incident to S and the second
counts terminal F-edges incident to S. If both labels in S are
centers of R, this is at most 2(r+2)+0. If one is a center and one
is not, it is at most (r+2)+2+1. If neither is a center, it is at
most 4+2. In every case the bound is 2r+4.

**Lost vertex outside S.** It has degree two in its old donor and
its two incident edges are exactly that donor's cut. For a terminal
edge to belong to such a donor, the lost vertex must be the middle
vertex of its arm, since the terminal vertex has degree one in R.
Thus the arm c–v–w, from center to middle to terminal, must be a
two-edge path in one Walecki donor. The old labels c and w are
neighbors of v along one of the original Walecki cycles. Whenever
all three labels are finite and v is the middle, c and w differ
by ±1 mod (m−1): each alternately listed sequence on either side
of the offsets 0,−1,1,−2,2,… is monotone with step ±1. Taking
contiguous subpaths on cutting at 0 and ∞ cannot add new wedges.
For each finite center there are at most two such terminal labels.
If ∞ is an old center, this allows at most r+6 wedge-supplied
terminal edges (r at ∞ and two per other center). Otherwise there
are at most eight finite-center contributions plus at most one
whose terminal label is ∞; 9≤r+6. A center mapped to the new x
cannot contribute such an old wedge at all, and only decreases
these bounds.

Together the two classes can supply at most 3r+10 terminal edges,
less than 4r−1 for r≥12. This contradiction is independent of the
labeling or role of x. For the first instance the lower clique is
K_99 and the prescribed top tree has 100 vertices. The companion
check verifies the Walecki monochromatic wedge property and the
counting inequalities. It does not list all embeddings or claim a
counterexample to tree packing; the lower copies may be chosen
differently, and the proof excludes direct trades between lower
colors. The strongest one-step swap model from checkpoint 04 thus
cannot by itself give an induction from an arbitrary lower embedding.
