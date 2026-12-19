# Kelly–Ulam: exact total error across one-row marginals

**2026-12-15.** Restricted aligned incidence-table theorem; written proof and self-audit only. No general graph reconstruction result, independent review, or priority claim.

## Statement

Let f be the integer difference of two equally large point-word multisets in a product of m named row alphabets, each with at least two symbols. Let M be its positive mass (also its negative mass). Write f_-i for the signed table after deleting row coordinate i, and put

    A(f) = sum over i of half the L1 norm of f_-i,
    E(v) = sum over 0 <= j < v of the binary digit sum of j,
    Q = 2^m.

The earlier [distance curve](NOISY-ALIGNED-ROW-PROJECTION-DISTANCE.md) counts how many projections differ. Here the loss is the **total number of point substitutions in those projections**, counted with multiplicity. The minimum is as follows:

- For arbitrary finite alphabets and 0<=2M<=Q, it is exactly **mM - E(2M)**.
- When all the alphabets are binary, the exact answer for every M is **mR/2 - E(R)**, where R is the remainder of 2M modulo Q.

The optima are achieved by signed parity on a binary initial segment, plus full parity layers in the unrestricted binary case. If a fixed total N of parent points is required, the same optimum is attained whenever M<=N by adding a common background table of size N-M.

## Turn marginal cancellation into matchings

Replace an entry of f of absolute value a by a distinct unit copies of its word, with the appropriate sign. In any fiber of deletion i, pair as many positive and negative copies as possible. The number c_i of pairs obtained satisfies

    half the L1 norm of f_-i = M - c_i.

Each paired edge connects copies of words differing in exactly row i: identical words cannot have opposite signs, because f is a signed difference after cancellation at each word. Each fixed i contributes a matching; other coordinates have their own matchings, and a unit copy can be used once per coordinate. Counting these edges reduces the problem to bounding the total number of coordinate matching edges.

Use the classical binary cube edge-isoperimetric theorem: among v cube vertices the binary initial segment has the most internal edges, namely E(v). In particular

    E(a+b) >= E(a) + E(b) + min(a,b).

For this consequence, put binary initial segments of sizes a,b in two parallel slices of a sufficiently large cube. Their projections are nested, so there are min(a,b) edges between them; invoke the theorem on their union.

### Arbitrary alphabets

In any collection of S copies with any such coordinate matchings, total edges are at most E(S). Induct on the number of coordinates, with zero edges when there are none. Slice by one coordinate, with sizes s_1,...,s_l, placing a largest slice first. Edges in all other coordinate matchings lie within individual slices, so there are at most the sum of E(s_j) such edges by induction. Any edge of the sliced coordinate uses at least one copy outside the largest slice; those edges form a matching, so there are at most S-s_1. Applying the digit-sum inequality repeatedly, starting with the largest slice, gives

    E(S) >= sum over j of E(s_j) + sum over j>1 of s_j.

This proves the edge bound even if the alphabet has more than two symbols and copies have multiplicity. Consequently A(f)>=mM-E(2M). For 2M<=Q, choose a two-symbol subalphabet in every row and assign unit parity signs to the first 2M binary words, with all other entries zero. That initial segment has an even number of vertices and comes in pairs flipping the least significant bit, so both signs have mass M. Each internal edge joins opposite signs and contributes exactly one cancellation in its coordinate. There are E(2M) edges and equality follows.

### Exactly all masses for binary alphabets

Now every deletion fiber consists of just two words. For opposite signs on a cube edge, the cancellation is min of their absolute coefficients. This is the number of positive integer levels t at which both endpoints belong to

    S_t = {words x with |f(x)| >= t}.

Ignoring the sign requirement gives the upper bound sum over t of E(|S_t|) on the total number of cancellations. The sizes |S_t| are at most Q and sum to 2M.

The digit-sum inequality packs these sizes into full Q layers plus one remainder without reducing the bound. If a+b<=Q, replace two sizes by a+b and zero. If a+b>=Q, replace them by Q and a+b-Q. The second step also does not decrease the bound: binary complement gives

    E(Q-u) = E(Q) - m u + E(u)    for 0<=u<=Q.

Apply the inequality to Q-a and Q-b, whose sum is at most Q, and rearrange. In either step the number of partial nonzero layers decreases, so the total is at most floor(2M/Q) times E(Q) plus E(R). Since E(Q)=mQ/2, this implies A(f)>=mR/2-E(R).

Equality is achieved by putting coefficient magnitude floor(2M/Q) on the whole cube and one additional unit on the first R vertices, with parity signs everywhere. The full cube and the prefix of even size R are both sign-balanced. Opposite signs occur on every active edge and the layer edge bounds are attained. This proves the exact formula, including zero when 2M is a multiple of Q.

## Sharp weighted profile for binary rows

The same construction simultaneously minimizes weighted marginal error for arbitrary nonnegative row weights. Order the weights as w_1>=...>=w_m>=0; let w_(m+1)=0. Treat row 1 as the least significant binary bit, row 2 as the next bit, and so on. For S=2M put

    B_j(S) = floor(S/2^j) E(2^j) + E(S mod 2^j).

Then the exact minimum of the weighted sum of half L1 marginal differences is

    M times (sum over i of w_i)
      - sum over j of (w_j - w_(j+1)) B_j(2M).

To verify the joint bound, take any magnitude layer and any of the first j coordinate directions. Sum over the subcubes obtained by fixing all the remaining coordinates. Within each such subcube its total edges in these directions are bounded by E of its layer size, with a cap of 2^j vertices. Pack the list of sizes across **all** subcubes and all layers by the same digit-sum inequality and complement rule, now with cap 2^j. Their combined mass is 2M, so the cumulative cancellations in directions 1 through j are at most B_j(2M). Summing these cumulative inequalities with weights w_j-w_(j+1) proves the lower bound on marginal error.

The sorted initial segment attains every cumulative bound at once: for each j the least-significant j-bit subcubes are consecutive blocks in binary order, and the prefix is a sequence of complete blocks followed by one prefix within the final block. Complete magnitude layers also fill every block. All their edges connect opposite signs, so the weighted bound is exact. No analogous weighted claim is made for larger alphabets.

## Application to an aggregate view-error budget

In the [symmetric aligned point model](ALTERNATING-SET-ROW-DECKS.md), suppose each observed one-row projection still has its original mass, and a referee allows a total of at most U point substitutions over all m labelled views. If two parents are both compatible, their true views must differ by total substitution distance at most 2U, by the triangle inequality. Thus at any proposed point distance M one may compare 2U with the exact minimum above. Conversely, if the minimum is at most 2U, an extremal pair can share a received view list within U substitutions of both: take shortest unit-substitution paths between the respective projected tables, and split the combined path length across the two parents. The intermediate views need not be globally consistent because arbitrary observation errors are allowed. This is an aggregate-volume statement, distinct from allowing a fixed number of entire views to be corrupted.

The unrestricted binary formula does not extend unchanged to larger alphabets. For example with m=2 and three symbols per row, put +1 along one diagonal permutation of a 3 by 3 table and -1 along a disjoint cyclic-shift permutation. Both marginals vanish and M=3, while the binary optimum at this M is 1. The arbitrary-alphabet assertion above is intentionally restricted to 2M<=Q.

## Audit and source limits

- The product induction uses matchings, not the edges of a complete graph on each large-alphabet fiber. Counting every opposite-sign pair rather than a maximal matching would overcount cancellation.
- In the binary packing proof the full-layer and remainder optimizers are nested and can carry a consistent global sign; this is why the layer-by-layer upper bound is actually attainable.
- The result is for signed integer counts; arbitrary real signed measures can be scaled and do not have this same discrete mass curve. It is about aligned projection volumes, not about identifying labels or repairing alternating-group orientations.
- The classical binary initial-segment extremum is attributed to the edge-isoperimetric work of Harper, Lindsey, Bernstein and Hart; see [Hart, A note on the edges of the n-cube](https://www.ma.huji.ac.il/hart/papers/n-cube.pdf). [Kovačević and Tan](https://arxiv.org/abs/1612.08837) provide multiset substitution-distance context. The coordinate-matching reduction, exact layer packing for signed marginal error, and application to aligned projection volumes are the specific checkpoint. Exact priority remains unverified.
