# Shared induced-shore constraints exclude 150 more nonscalar 6g profiles

30 December 2026. Restricted ordinary-deck structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The previous nonscalar 6g reduction left 360 possible midpoint profiles, all with two six-site shores of the same sign regime. A single unchanged induced adjacency on each shore must support **all** required full-support deleted-card permutations, not just one. Enforcing this simultaneous requirement rules out 150 of the 180 unbalanced/unbalanced profiles, including every three-full-type profile of that sign regime. Exactly 210 profiles remain in this relaxed necessary test: 180 balanced/balanced and 30 unbalanced/unbalanced, with arbitrary exterior. General 6g and reconstruction remain open. Self-audited only; no independent review or priority claim.

## 1. Fixed local adjacency, not merely its signed restriction

Use the [full-support profile reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md), the [six-shore motion theorem](RANK-FOUR-SIX-TYPE-F4-SIX-SHORE-CYCLES.md) and the [last eight-shore closure](RANK-FOUR-SIX-TYPE-F4-COUPLED-EIGHT-SHORE-CLOSURE.md). The only remaining shapes are 6b/6b and 6u/6u. Their actual signed row matrices X have one ordered pair for each of t_a=(1,0), t_b=(0,1), t_c=(-1,-1). For 6b each pair is (t_i,-t_i); for 6u both entries equal t_i. In both cases G=X^T X=[[4,2],[2,4]], and Q=I-2X G^-1 X^T.

Fix a target shore. Its ordinary induced adjacency H is unchanged between the parents, since D has only cross-shore entries. For every full-support deletion on the opposite shore, the actual card permutation restricts to an action P on the six target sites, either a six-cycle or two three-cycles. It satisfies QP symmetric, and commutes with H. Also HX=XF for the target midpoint restriction F. The key strengthening is that H is the **same graph at every opposite omission**. There might be several H with a given F, and the actions realizing the independently tested column count equations might commute with different such H. Those separate realizations cannot establish simultaneous feasibility.

Let G(F) be the set of all binary symmetric zero-diagonal six-by-six matrices H whose action on X is XF and which commute with at least one allowed full-support permutation. For H in this set let P(H) be its complete list of allowed permutations. At least one H in G(F) must make all the opposite full-support omission column equations feasible when their permutation choices are restricted to P(H). This is a necessary condition, not a sufficiency assertion.

## 2. Exact cross block and joint count feasibility

The cross signed coefficient matrix is B=[[1,-1],[0,1]]. At each changed entry with discrepancy d=±1, the old adjacency bit is (1-d)/2. At the three leading zero type blocks the midpoint annihilates both signed planes. In the balanced/balanced case each 2-by-2 zero block is constant (both row and column signed sums vanish). In the unbalanced/unbalanced case each such block has one 1 per row and per column: the other two type blocks contribute one signed copy of each of the other two representatives to the old row, and their sum equals minus the zero-block representative. Thus each zero block is a 2-by-2 permutation matrix. The same calculation applies to the columns. In either case there are exactly eight possible old cross blocks; the choices are independent of exterior order.

For each of these blocks and each pair of F matrices the [previous reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md) determines the full-support masks by the first three positive powers of the exact coordinate matrix

    A_K = [ F_L         -B G/2  ]
          [ -B^T G/2     F_R    ] .

For a given target shore, consider the binary alphabet c such that Qc is binary (22 columns). Each opposite-shore vertex is active, Qc != c, and every other vertex outside the target is neutral. For each allowed P, the action b=QP on the alphabet is an involution. At omission with old column c, the actual card's outside permutation gives

    n_i - n_(b i) = 1_(i=c) - 1_(b i=c).

Here n_i is the full multiplicity of column i. Active n_i are fixed by the cross block, neutral n_i are arbitrary nonnegative integers. For all required distinct opposite columns c, choose one P from P(H) and solve their simultaneous difference equations, using the same H throughout. Distinct columns suffice because we only need a necessary existence test, and an actual card isomorphism for each omitted vertex in particular supplies one witness for each distinct required column. Repeated columns are not assumed to have identical full card permutations.

The equation system admits an exact weighted union-find solution. Maintain potential differences between a vertex and its representative, and introduce a distinguished fixed-zero vertex. Every fixed active count is a difference to that vertex. An edge either joins two components, determining their relative offsets, or is a consistency check within a component. A component containing the fixed-zero vertex has no free offset, so reject if any count within it is negative. Every other component admits an arbitrarily large common integer offset, making all its counts nonnegative. This imposes no upper bound on degree, order, or number of neutral exterior columns.

Test the left and right shores independently, requiring a common H per shore and a single cross block in both tests. Their neutral multiplicities may be independently chosen: the actual exterior would need to realize both at once, so this is a relaxation. No false exclusion follows from that relaxation.

## 3. Exact certificate and counts

The accompanying [sixg-both-six-shared-shore-check.js](sixg-both-six-shared-shore-check.js) is standalone. It regenerates X, Q (scaled by 12), the binary alphabet, all six-site permutations with the required cycle type and QP symmetry, and all internal graphs. In contrast to the preceding certificate, this version directly enumerates all 2^15 simple internal graphs rather than generating edge-orbit unions. It retains each full H and its full allowed action list, verifies HX=XF on every row, and recomputes the known F catalogue and mask counts. All computations are exact small integers. For each cross block it checks the original relaxed count filter, the shared-H filter, and an optional degree filter below. The old counts and new counts are assertion-checked.

| Sign regime | Full types | Old count | Shared-H count |
|---|---:|---:|---:|
| 6b/6b | 2 | 96 | 96 |
| 6b/6b | 3 | 84 | 84 |
| 6u/6u | 2 | 96 | 30 |
| 6u/6u | 3 | 84 | 0 |

There are 16 full local H in the balanced shape and 46 in the unbalanced shape, with 8 and 32 allowed permutations, respectively. Both have 14 distinct F and 22 alphabet columns. Profile counts include ordered F pairs but not exterior realizations. Each surviving profile passes all eight cross-block choices in this certificate, so the after-filter joint (profile,cross block) counts are 768, 672, 240, 0, respectively.

The separate first implementation used permutation edge-orbit generation and relative-potential graph traversal. It obtained the same counts. The published version directly enumerates the 15 internal edges and uses weighted union-find. The two implementations are self-checks by the same researcher, not independent mathematical review.

For an additional check, the certificate can impose the six target degree equations from each actual full-support permutation. For an omitted old column c, new column Qc, and old/new identical full degree vector d,

    d_(P(i)) - d_i = (Qc)_(P(i)) - c_i.

All full degree-class indicators annihilate D by the degree-histogram argument in the [split eight-shore closure](RANK-FOUR-SIX-TYPE-F4-SPLIT-EIGHT-SHORE-CLOSURE.md). On a balanced six shore, the three signed two-site degree histograms must agree, so either each pair has equal degrees internally, or corresponding signed degrees agree across all three pairs. On an unbalanced six shore, the three unordered degree pairs are identical. The code tests the two balanced cases and the four possible alignments of unbalanced unordered pairs using the same difference solver. This additional necessary filter does not change the counts above. The main exclusion does not rely on this degree check.

## 4. Audit boundary and remaining work

A tempting stronger filter is invalid: one must not require the outside permutation to preserve the opposite signed shore itself. The local alphabet involution QP can exchange an active column with a neutral column. Thus a source vertex can be sent to an exterior vertex in a deleted-card isomorphism, and the source induced graph need not be preserved by a permutation of just its five surviving sites. A trial imposing such a restriction rejected all profiles, but that conclusion is **not sound and is not used**. The present proof only uses the invariance of the entire target shore from the full-support motion theorem, a common unchanged target H, and unrestricted outside neutral counts.

The earlier eight-shore exclusions remain unchanged. There are now at most 210 both-six profiles, including 30 unbalanced two-full-type profiles. No full reconstruction result follows from this relaxed test alone. The remaining unbalanced profiles and both balanced groups need further structural arguments; other rank-four signed-core cases also remain open. This is a uniform reduction over arbitrary graph order, not a finite-order conjecture search.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), [Shabbir's switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, full linked source unavailable), and [ProofAtlas low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes reconstruction for distinct walk sequences; this entire distinct-response 6g branch may be subsumed if that preprint is valid. Its abstract is accessible but the full manuscript has not been obtained; no validity or priority determination. Renewed primary-source searches found no exact earlier shared-H requirement or certificate; no novelty guarantee. No independent review/formal verification. Retain on research.
