# Scalar 6f: the two four-site support case is impossible

30 December 2026. Restricted ordinary-deck structural result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The [scalar 6f support theorem](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-SUPPORT.md) reduced both disjoint signed supports of f and g to cardinalities at most four, and in the both-four case forced actual four-cycles and a nonzero midpoint cross coefficient. An exact local binary-block compatibility check excludes the both-four case entirely. Hence the only unresolved scalar support sizes are (2,4) and (4,2), up to exchange. The nonscalar exceptional case is untouched. Arbitrary exterior; general reconstruction remains open. Direct self-audit only, no independent review or priority claim.

## 1. Conditions on a fixed eight-coordinate block

Use the notation and prior proof of [the 6f scalar support theorem](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-SUPPORT.md). Suppose both supp(f) and supp(g) have size four. Then e+j=a+n=4 and a e=n j, with all sizes positive, so a=j and n=e and e belongs to {1,2,3}. Each signed support has two positive signs and two negative signs because f and g annihilate ones. Independently reorder the four coordinates of each support so their sign vector is s=(1,1,-1,-1). These are harmless relabelings; the four types need not be contiguous after ordering.

Let I be the subset of the f support belonging to the pure f type, with |I|=e. Its complement is the f+k type. Let J be the subset of the g support belonging to the pure g type, with |J|=a=4-e; its complement is the h+g type. The signed discrepancy from these four f sites to the four g sites is exactly

    D_ij=-s_i s_j  if i belongs to I and j belongs to J,
    D_ij=+s_i s_j  if i does not belong to I and j does not belong to J,
    D_ij=0         otherwise.

These evaluations follow directly from D=f odot h-f odot g+k odot g. For every nonzero entry d of D, the old binary adjacency entry is (1-d)/2; for each zero entry the old bit is free. Write C for the resulting four-by-four old block, C'=C+D for the new block and M=2C+D for twice its midpoint.

The preceding theorem establishes F preserving span(f,g) and, in the both-four case, its off-diagonal x in the orthonormal basis (f/2,g/2) is nonzero. Because the supports are disjoint and their norm squares agree, this gives both of the exact equations

    M s = 2x s,       M^T s = 2x s,       2x != 0.

No assumption on the value of x beyond nonzero is needed for the present check.

Choose an h-k site v as the fixed omitted vertex as in the prior proof. At that omission the actual isomorphism of the two ordinary cards consists of one four-cycle on all f-support coordinates and one on all g-support coordinates, plus involutions outside those supports. Write P,Q for the two local four-cycles, mapping old sites to new sites. Neither support contains the omitted vertex. Rank saturation gives f and g respectively in the quarter-turn plane of the corresponding actual cycle; in these coordinates the condition is exactly P²s=-s and Q²s=-s (using permutation matrices). Thus the old/new cross block must satisfy

    C'_(P(i),Q(j))=C_(i,j).

This concerns only the displayed eight coordinates. It holds irrespective of the permutations of any other survivors, their number, or their adjacency patterns.

## 2. Exact finite compatibility calculation

The standalone [sixf-scalar-both-four-check.js](sixf-scalar-both-four-check.js) tests all of these conditions. It lists all 24 permutations on four coordinates, retains the four genuine four-cycles whose square negates s, and uses each independently on the two supports. For each e, enumerate all I,J of the stated positive sizes. For each cross discrepancy, enumerate every binary assignment at its zero entries, with all changed entries forced. Test the two midpoint equations by integer multiplication on the doubled midpoint M. The shared coefficient 2x is read from the first row (s_0=1), and it must be nonzero. The final test is exactly the displayed permutation conjugacy of C to C'. No degree, exterior size or unspecified internal graph restrictions are imposed.

The certificate gives:

| e | All binary cross profiles including masks | Pass shared nonzero midpoint | Pass actual cross-card conjugacy |
|---:|---:|---:|---:|
| 1 | 16384 | 192 | 0 |
| 2 | 9216 | 72 | 0 |
| 3 | 16384 | 192 | 0 |

The total counts can also be checked before the midpoint test. For e=1 or 3 there are 4*4=16 ways to choose I,J and ten zero entries, giving 16*2^10=16384; for e=2 there are 6*6=36 subsets and eight zero entries, giving 36*2^8=9216. Every old bit and all sign patterns are covered because the initial relabeling fixed only the two balanced signs, while the subset masks range over all positions. The four-cycle condition can equivalently be checked by the quarter-turn dot product s^T P s=0 for these balanced four-coordinate vectors; an initial implementation using that criterion and the prior allowed half-integer x values also gave no compatible cross permutation. The published version allows every nonzero shared midpoint coefficient and checks the square directly.

Since the necessary local conditions have no solution, no arbitrary exterior or internal support adjacencies can complete an ordinary-deck counterexample in the both-four case.

## 3. Scope and attribution

The scalar support bound already reconstructed both-two by a literal reflection permutation and excluded every larger support combination. We have now excluded both-four as well, leaving only the tiny/large scalar support pattern (2,4) or (4,2), and its relabeling possibilities. Neither that remaining scalar pattern nor the [exceptional nonscalar pencil](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md) is claimed closed.

The finite check is on fixed-size necessary signed blocks of arbitrary-order parents, not a search over graph orders. The use of nonzero x is justified by the prior scalar anticommutator and exact Gram off-diagonal m>0; it is not an assumed genericity condition. The permutations of both supports are actual ordinary-card motions, established before the finite test; no invariance of unspecified exterior vertices is assumed. Credit [Stanić's rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir's switching note](https://amessbee.github.io/reconstruct/), and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) potentially overlaps distinct-response subcases, full source inaccessible, no validity or priority determination. No exact prior local compatibility argument located in bounded review. Self-audited only, no independent review or formal verification; retain on research.