# Signed cycle support peeling and ordered edge moments

31 December 2026. Research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Extends [edge-local cycle moments](EQUITABLE-PAIR-EDGE-LOCAL-CYCLE-MOMENTS.md) using the actual discrepancy-cycle support rather than the whole matching graph. This gives a rank-free reconstruction criterion for chordal support of large, growing degeneracy, and general obstructions for arbitrary shortest changed cycle length. The full named conjecture remains open. We use the same directly checked Section 2 weighted homomorphism lemma of [Rutz, pinned 28 Dec source](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), with no reliance on his distinct-row theorem.

## 1. The exact discrepancy support

Use the preceding setup: n=2m+s, m full-response pairs and s singletons, either all pairs with an equitable response partition or the full walk rank equal to the number of response classes. Ordinary deck mates have a common quotient and signed blocks F,F' with common diagonal and unsigned off-diagonal support H. If some sign cycle differs, let L>=3 be the least changed cycle length. All changed L-cycles are chordless in H.

Let J be the union of the edges of only the changed L-cycles, retaining their q nonisolated vertices. Thus L<=q<=m. Let d be the degeneracy of J (every nonempty induced subgraph has a vertex of degree at most d, and d is the least such integer). In particular 2<=d<=q−1. Set b=n−2q=s+2(m−q)>=0. The available weighted-count budget sees q, not m, because all changed cycles are supported on J.

For an ordered adjacent pair i,j and a polynomial P in L−2 ordered variables, define the matrix T_P as follows. Each changed unoriented cycle K through edge ij has exactly one orientation starting i,j. List its remaining successive vertices k_1,...,k_(L−2). Set

    (T_P)_ij = sum_K delta_K (product_(h=1)^(L−2) x_(k_h))
                                  P(x_(k_1),...,x_(k_(L−2))),

where delta_K is F' cycle sign product minus F cycle sign product. At a nonedge or on the diagonal the matrix is zero. If P is invariant under reversal of the variable order, T_P is symmetric; otherwise it need not be. All polynomials below may have coefficients in Q(t) common to the compared graphs.

**Support-peeling theorem.** Every entry of T_P is zero under either of these sufficient conditions:

- P is reversal-invariant and deg P <= b + max(0,q−d−L+2);
- P is arbitrary (ordered) and deg P <= b + max(−1,q−d−L+1).

A negative bound gives no statement for a nonzero polynomial. The theorem does not assume J known to an observer: it is a necessary condition on any hypothetical deck mate discrepancy.

## 2. Proof

For e=deg P and positive endpoint exponents a,c, the weighted L-cycle homomorphism count has cost at most a+c+L−2+e. It is intrinsic for a+c<=n−L+1−e. Cancel the common quotient trace, and use the least changed length L to cancel every closed walk which is not a simple L-cycle, as in the preceding proof. Thus

    (x^a)^T T_P x^c = 0    (a,c>=1, a+c<=n−L+1−e),

now on just the q distinct response nodes of J. Apply the same q-by-q inverse Vandermonde argument: if V_ia=x_i^a for a=1,...,q and w_q(i) is the last column of V^(-T), then the only potentially nonzero entries of V^T T_P V have a+c>=n−L+2−e. Consequently

    (T_P)_ij = w_q(i) w_q(j) R(x_i,x_j),
    deg R <= 2q−n+L−2+e = L−2+e−b.

This uses the last-column ratios as polynomials of degree <=q−a, proved in the preceding file. If the degree bound is negative, T_P is already zero. Otherwise the diagonal zero gives R(z,z)=0 identically whenever deg R<q. Both stated bounds guarantee this: the first yields deg R<=max(L−2,q−d), the second <=max(L−3,q−d−1), each strictly below q. Thus R=(z−w)^k Z with k=2 when P reversal-invariant (R symmetric), k=1 in general, and

    deg Z <= L−2+e−b−k.

For the bound e<=b in the symmetric case, or e<=b−1 in the ordered case, one can use the preceding shortest-cycle proof on q nodes: for any changed chordless L-cycle and each vertex i in it, its L−3 distinct nonneighbors in that cycle are roots of Z(x_i,w), because T_P is supported on J and those are nonedges even in H. The degree is <=L−4 in either case, so these rows vanish identically in w; L distinct rows then force Z=0. If the degree is negative, the conclusion is automatic.

It remains to prove the other alternative e<=b+q−d−L+k. Already deg Z<=q−d−2. Peel the support graph J by a degeneracy ordering. In the current graph after h peeled vertices, pick i of degree <=d among the q−h remaining vertices. Inductively write

    Z(z,w)=p_h(z)p_h(w) Z_h(z,w),
    p_h(z)=product_(previously peeled j)(z−x_j).

At each remaining nonneighbor j!=i, the entry T_P,ij is zero, and all evaluated factors p_h(x_i),p_h(x_j),x_i−x_j,w_q(i),w_q(j) are nonzero. Thus Z_h(x_i,w) has at least q−h−1−d distinct roots. But deg Z_h<=q−d−2−2h, strictly less than that number. Therefore Z_h(x_i,w)=0 identically. Exactly the same count for the column (support J is undirected even when T_P is not symmetric) gives Z_h(z,x_i)=0 identically. The two relatively prime linear factors z−x_i and w−x_i both divide Z_h; their product divides, and factoring them gives the next step of the induction. If the degree becomes negative before the end, the polynomial is zero. Otherwise after q steps it is divisible by a product of total degree 2q exceeding its bound, again zero. This uses an induced-subgraph degeneracy order, not a bound on every vertex degree.

We have proved both alternatives in each of the stated maxima. Ordered interior weights are now justified without an assumption of symmetry; the loss of one degree is explicit.

## 3. Chordal support, no quotient-rank requirement

For all-pairs equitable response classes suppose H is chordal. If any cycle sign differs, a triangle differs (chord induction), so L=3. There is one interior node, and P is automatically reversal-invariant. Put

    E=b+q−d−1,  b=n−2q.

The maximum in the theorem simplifies because d<=q−1. Then for every edge ij in J and integers h=1,...,E+1, the intrinsic equation is

    sum_(k: triangle ijk changed) delta_ijk x_k^h = 0.

The coefficient of t^(-1) in the h=1 equation also gives the zeroth power sum zero, since every x_k=t^(-1)+O(t^(-2)) and delta_ijk is a constant in {−2,2}. A vertex of degree <=d in J belongs to some changed triangle; pick one incident edge of that triangle. There are at most d−1 different third vertices of changed triangles at that edge. If E>=d−3 (equivalently 2d<=n−q+2), the moment indices 0,...,E+1 include the entire Vandermonde block needed for those distinct nodes. All delta values there must be zero, contradiction.

Hence **every nonisomorphic ordinary deck mate in this setup with chordal H would require its changed-triangle union to satisfy**

    2 degeneracy(J) > n−|V(J)|+2.

In particular, since n=2m and q<=m, **every all-pairs equitable graph with chordal matching-block support of degeneracy <=floor((m+2)/2) is ordinarily reconstructible**, without any full quotient walk-rank assumption, spectral bound, or fixed graph-order bound. More generally one may use n−q+2 directly, or a bound on the possible support q of changed triangles. For any chordal graph degeneracy equals largest clique size minus one, from a perfect elimination order and the largest clique. This admits an unbounded clique size growing with m, unlike a fixed local clique-size hypothesis.

For the other (singleton/pair, full quotient walk rank) setup chordal support was already reconstructed by the preceding linear-independence argument; the support inequality is additional necessary information.

## 4. General shortest-cycle criteria from the ordered theorem

The support-peeling bounds allow several checks on an arbitrary matching support (not necessarily chordal). First, a symmetric polynomial of degree (L−2)(q−L) suffices to isolate one specific changed chordless cycle K at an incident edge, by multiplying over the interior nodes the polynomial vanishing on all nodes of J outside K. If this degree is at most b+max(0,q−d−L+2), the support equation is contradicted. This extends the singleton-separation criterion by crediting pair classes outside the actual changed-cycle union and its degeneracy.

An ordered path selector often costs much less. Let D be the maximum degree of J. Fix an oriented edge i,j of K and its successive vertices k_1,...,k_(L−2). For each choice along the interior sequence, the allowable continuations at the current vertex exclude at least the preceding vertex, so at most D−1 distinct nodes can be next. Take a univariate polynomial vanishing at every other allowed continuation and nonzero at the desired one. Its degree is at most D−2. Multiply these separate selectors in the L−2 interior variables. A cycle orientation sharing the first edge but differing at the earliest interior choice is killed by that selector, because it still has the same preceding path. The product therefore isolates K itself at cost at most (L−2)(D−2). Thus a necessary condition for a nonzero discrepancy is

    (L−2)(D−2) > b + max(−1,q−d−L+1),

provided the right side is nonnegative (if negative, the inequality is automatic).

Under full quotient walk rank, one can leave the final interior position unselected. The remaining sum is a common nonzero factor times a constant-coefficient linear combination of the possible final response functions; those functions are linearly independent over Q by the full walk-rank argument. Therefore all final coefficients vanish. This reduces the sufficient degree to (L−3)(D−2) in that setting; the analogous strict lower bound on necessary degree follows.

The ordered argument applies even if many chordless cycles share a vertex set with additional edges outside their intersection: the exact path is being selected, not merely a list of vertices. At L=3 the symmetric criterion is stronger, as §3 uses the zeroth moment too.

Once all simple cycle products agree, choose vertex signs along spanning trees as in the preceding proof; the resulting literal pair swaps identify the two original graphs.

## 5. Audit and scope

Every weighted identity used here is under the strict total exponent <n, with all exponents positive; the zeroth triangle moment is recovered only by the known Laurent leading coefficient, not by invoking an unavailable weighted identity. The reduction to q nodes is valid because all changed L-cycle terms vanish outside J and all non-simple closed walks cancel by minimality. T_P can be nonsymmetric; row and column peeling are separately proved and the degree loss k=1 is not replaced by the symmetric k=2. All factors are in Q(t)[z,w], the distinct nonzero response nodes and Vandermonde dual scales are legitimate, and the order on the support is only an existential proof device. No use of an actual colored deck.

Primary attribution as in the preceding proofs. Fresh general-source search this checkpoint: [Zinchenko arXiv:2611.13728v1](https://arxiv.org/abs/2611.13728) claims the restricted two-card-type case, and [Dufresne et al. arXiv:2604.16567v1](https://arxiv.org/abs/2604.16567) surveys polynomial invariants; Rutz aiXiv 2612.12018 listing still identifies the distinct-response domain of the pinned source. No accepted full resolution or identical arbitrary-support weighted peeling criterion located in the bounded search; prior-resolution and signed literature caveats in the preceding source logs remain. No priority certification. The precise open remainder includes unrestricted equitable pair support (when the displayed support inequalities do not rule out changed cycles) and general non-equitable repeated classes.

Self-audited mathematical partial results only, not independently reviewed or formally verified. Keep on research pending the repository's review gate.