# Szymanski's conjecture: endpoint-switch certificates and a counting obstruction

**Scope:** a conditional split construction and an obstruction to the split method, not a counterexample to Szymanski’s conjecture. The unrestricted conjecture permits arbitrary directed paths and arbitrary intermediate crossings. Direct written self-audit only; no independent review, formal verification, or priority claim.

## Exact port test for one coordinate

Write the bidirected d-cube as two half-cubes indexed by bit b and let p denote the remaining d−1 bits. A request is (p,b) to (q,c). Choose a bit h for its middle half. It crosses the chosen coordinate at p before the middle segment if b differs from h, routes p to q in half h, and crosses at q after that segment if h differs from c. A request with p=q needs no middle edges. We require the nontrivial middle demands in each half to have distinct sources and distinct targets, i.e. to be a partial permutation.

The choice of all middle bits satisfying the two requirements below is decidable by 2-SAT. First, if two nontrivial projected requests share their source p or their target q, require their middle bits to differ. There are at most two such requests per projected port since the original demands form a permutation. Second, for each position p and direction b to 1−b, forbid simultaneous use by the pre-cross of the unique request originating at (p,b) and by the post-cross of the unique request terminating at (p,1−b). The respective uses occur if their middle bits are 1−b and b. Thus the constraint is a single forbidden pair of literal values. If both names designate one request, the forbidden conjunction is impossible already. Pre-crosses alone and post-crosses alone cannot repeat a directed arc. A permutation fixed point can be assigned its own half and uses no edge.

This test is exact for the port and projected-multiplicity constraints; it does not certify the existence of an interior routing of arbitrary partial permutations in either half. If both resulting partial permutations have arc-disjoint routings in their half-cubes, concatenating with the allocated crossing arcs proves the original request feasible. In particular, under rearrangeability in dimension d−1 the test supplies a sufficient split in dimension d: extend each partial permutation to a complete one temporarily and discard the added requests’ paths afterward.

## Even this relaxed split is exponentially rare

Let M=2 to the power d−1, so the original permutation has size 2M. For a coordinate, call a projected position exceptional if at least one original request from that position has its target in the same position. This is equivalent to some request terminating there having its source in that same position. At every nonexceptional position both originating and both terminating requests have nontrivial middle segments. The uniqueness constraints then force the pre-cross switch at that position to be identity or swap, and independently the post-cross switch to be identity or swap. They cannot both be swaps, since each swap uses both directed arcs at the position. Thus there are at most three possible joint settings at each nonexceptional position.

At an exceptional position, record the middle bits on its two source ports and its two target ports in at most 16 ways. Record also its internal partial bijection of the two local source to two local target ports in at most seven ways (one empty partial bijection, four with one pair, and two with two). This may overcount but suffices. Once these data and the good switch settings are fixed, the remaining demands within each half match distinct projected source positions to distinct projected target positions. Each half has at most M! such bijections (none when the two counts disagree). This description reconstructs the original permutation since nontrivial source and target ports are individually specified by their position and middle half.

Consequently the number of permutations that admit this certificate on the chosen coordinate with at most L exceptional positions is bounded by

```math
(M!)^2 \sum_{j=0}^{L}\binom{M}{j}3^{M-j}112^j.
```

Take L=floor(M/log M) for large M, using natural logarithms. The sum is at most 3^M exp(o(M)), from the standard binomial entropy estimate. Dividing by (2M)! and using the central binomial coefficient gives probability at most exp(−(log(4/3)−o(1))M).

For the complementary tail, if there are more than L exceptional positions then at least L original requests have their target equal to their source or its neighbor in the fixed coordinate. For a set of L distinct source ports the probability of those events together is at most 2^L/(2M)_L, because there are at most two admissible targets per port. Taking the union over source subsets bounds the tail by 2^L/L!, which is exp(−(1−o(1))M). Multiplying the combined bound by d for the possible coordinates is exp(o(M)) and preserves exponential decay. Thus for a uniform random cube permutation, with probability tending exponentially to one, **no** coordinate admits this endpoint-only partial-permutation split. This is an obstruction to a construction and gives no lower bound on how many arbitrary permutations can be routed by general paths.

For the stricter split requiring the middle demands to be permutations even after including trivial requests as demand ports, the same count simplifies to at most 3^M(M!)^2 per coordinate, without the tail. The relaxed obstruction is not a finite-dimension phenomenon.

## The exponential rate is sharp

For a fixed coordinate the following count also supplies a lower bound, even for the stricter port model. Choose independently two middle permutations of the M projected positions, one per half, and at every projected position choose one of the three allowed pairs of pre/post switches (no swap, pre only, or post only). Each of the 3^M(M!)² configurations yields a permutation that meets the strict port certificate. This lower bound concerns the same port certificate; it does not assume the inner permutations are routable.

For a fixed resulting permutation, form the degree-two bipartite multigraph between projected source positions and projected target positions, with one labelled edge per original request. A strict middle-half assignment must properly alternate on each even cycle of this multigraph. There are at most 2 to the power c such assignments, where c is the number of cycles, including double edges as cycles. Once the assignment is fixed, the switches and two inner permutations are determined. Thus the configuration multiplicity is at most 2^c.

Under uniform independent middle permutations, this projected multigraph is the union of their two matchings, regardless of the chosen switches. Its number of cycles has the distribution of the number of cycles in a uniform permutation of M elements. The expected number of cycles of a given length j is 1/j, by counting possible labelled j-cycles and their occurrence probabilities. Therefore the probability c exceeds the square root of M is o(1) by Markov's inequality. At least (1−o(1)) of all strict configurations thus project to permutations with multiplicity at most 2 to the power square root of M. Dividing their count by this multiplicity and by (2M)! gives

```math
\mathbb P[\text{fixed coordinate has a strict certificate}]
\ge \exp\bigl(-(\log(4/3)+o(1))M\bigr).
```

Together with the relaxed upper bound, the strict and relaxed certificate probabilities have the same exponential rate log(4/3) on the M scale. The rate is unchanged when any coordinate is allowed, since one coordinate supplies the lower bound and the factor d in the union bound is exp(o(M)). This sharp statement is about the endpoint-switch certificate, not unrestricted route existence.

## Robustness when requests may be dropped

The same method is exponentially rare even if it may drop any o(M) requests, with the same sharp rate log(4/3). In fact for a uniform random permutation, with exponentially high probability no coordinate can serve all but M/1000 requests by such a split, even when the dropped requests are chosen after seeing the permutation. This is a fixed small fraction of all 2M requests, and contrasts with the unrestricted near-one routing guarantee in the repository.

Fix the number q of dropped requests and one coordinate, with q≤M. Record the q missing source ports and q missing target ports, in binom(2M,q) squared ways. After removing the dropped requests, mark a projected position exceptional if a source or target port is missing there or a retained request is trivial upon projection. With at most L original trivial positions there are at most 2q+L exceptional positions. At the other positions the same three joint switch settings suffice, and at exceptional positions the previous 112 options are still an upper bound. Knowing the missing ports tells the decoder which entries of an exceptional record are unused.

The two half-cubes have at most M retained nontrivial requests each. If their counts are u,v, then u+v≤2M−q, so the number of projected inner bijections is at most u!v!≤M!(M−q)!. To see the last inequality, increase the counts up to total 2M−q if necessary, then use the fact that transferring a unit from the smaller count to the larger count without exceeding M can only increase the factorial product. The omitted bijection contributes at most q! possibilities, and q!M!(M−q)!≤(M!)². Thus the sum over q and the cost of the missing sets and exceptional positions are the only extra factors beyond the earlier bound:

```math
(M!)^2\sum_{q=0}^{Q}\binom{2M}{q}^{2}
\sum_{j=0}^{2q+L}\binom{M}{j}3^{M-j}112^j.
```

With Q=o(M) and L=floor(M/log M), both added combinatorial factors are exp(o(M)) by the same binomial entropy estimate. The lower bound for a strict certificate remains valid and establishes the same sharp rate. For Q=floor(M/1000) take M large enough that L≤M/1000. After factoring out 3^M, use H(t)≤t log(e/t) for the binomial terms. The missing-port factor has exponent at most 4M times (1/2000) log(2000e), and the exceptional-position factor at most M times [(3/1000) log(1000e/3)+(3/1000) log(112/3)], up to o(M). Their sum is below 0.052M plus o(M), strictly smaller than M log(4/3). The earlier tail estimate for L and union bound over coordinates apply without change. This conclusion rules out nearly full service by the specified endpoint-switch method on typical inputs, not unrestricted routing.

## A first-moment criterion for larger fixed outer blocks

For a fixed outer block of b coordinates, put K=2^b and M=2^{d-b}. Let C_b count ordered pairs of permutations of the K outer vertices whose pre- and post-routing can be done jointly by pairwise arc-disjoint directed paths of the outer b-cube. Only the ordered pair is counted, not the choice of its path witnesses. A strict port configuration consists of one such locally feasible pair at each of the M projected positions and one arbitrary projected permutation in each of the K middle subcubes. Conversely these data determine the original permutation and the middle-port assignment. Thus the exact mean number of strict port certificates for a uniform original permutation is

```math
C_b^M (M!)^K/(KM)! .
```

For fixed b its logarithm is M log(C_b/K^K)+O(log M). In particular C_b<K^K is a sufficient numerical criterion for exponential rarity, not a necessary one. A positive mean exponent says nothing by itself about how many permutations have a certificate, since different configurations can produce the same permutation. The exact mean counts port allocations, not successful completion within the middle subcubes.

The sufficient criterion also holds for relaxed certificates where trivial projected requests need no interior port, and when o(M) requests may be dropped. At a position with all ports present and no trivial projected request, all K middle colours are distinct on each side, so there are at most C_b joint settings. Each exceptional position, with a missing port or a projected trivial, has at most a finite constant number of records depending only on fixed b, recording all middle labels and local partial bijections. Random projected trivial pairs again have a factorial tail, now bounded by K^L/L!, using the K possible targets per marked source. The remaining partial permutation counts over the K subcubes are bounded by (M!)^{K−1}(M−q)! for q dropped requests with q≤M; the same factorial cancellation pays for their unknown bijection. With L=M/log M and q=o(M), choices of exceptional positions and missing ports contribute only exp(o(M)) beyond the C_b^M factor. This gives the same sufficient exponential criterion even after taking the union over all blocks of fixed size b. No claim is made that the criterion holds at every b.

## Attribution and audit

[Szymanski’s original formulation and references](https://dwest.web.illinois.edu/regs/szymanski.html), [Baudon, Fertin and Havel](https://doi.org/10.1016/S0166-218X(00)00386-3), and [Gu and Tamaki](https://doi.org/10.1006/jpdc.1997.1358) distinguish unrestricted single-round routing, shortest-path routing, and two-set routability. The middle-half construction is the classical Beneš matching setup, and the one-sided cross-first construction in Baudon–Fertin–Havel instead admits repeated demand sources in a half. The exact relaxed 2-SAT condition and counting claim here apply only to the partial-permutation endpoint model. The repository’s [earlier checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/1479#issuecomment-7635554425) constructs explicit exceptional permutations blocking all small outer blocks, including one coordinate. The result here does not claim priority for the existence of obstructions: it proves instead that one-coordinate certificates are exponentially rare for a uniform permutation and supplies the explicit relaxed port constraints. The targeted search did not establish priority for these claims.

The self-audit checked the direction of each crossing clause, trivial and stationary requests, reconstruction from port records, the seven partial bijections, and the factorial tail uniformly over coordinates.

Supplemental direct checks compared 2-SAT with exhaustive port assignments for all 24 permutations in dimension two and 320 generated permutations in dimension three, across every coordinate. A seeded sample of 200 permutations each in dimensions four through seven had respectively 192, 95, 6, and 0 with a certificate on some coordinate. The samples are not a proof of the asymptotic statement or an independent review.

[Immutable research proof and audit](https://github.com/1337isnot1337/solved-conjectures/blob/1dae0a541e96100a1735921be085ffebea5c732f/research/szymanski-endpoint-switch-obstruction.md), blob `e0dc27441137b34816e43e0252ad762d3bf0ba8c`.
