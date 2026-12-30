# Joint exterior-mate consistency leaves twelve balanced 6g profiles

30 December 2026. Restricted ordinary-deck structural result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). After the [shared induced-shore reduction](RANK-FOUR-SIX-TYPE-F4-SHARED-INDUCED-SHORE-REDUCTION.md), 210 nonscalar 6g midpoint profiles remained. The two shores' column multiplicities cannot be chosen independently when an active source vertex in one deleted card is paired by its outside involution to a uniquely determined exterior vertex. Tracking the two neutral columns of each such exterior mate across all full-support deletions, on both shores, excludes 198 of the 210 profiles. **Every unbalanced/unbalanced case and every three-full-type case is now excluded.** The 12 remaining balanced/balanced profiles have unique pairs of induced shore graphs, two full types, and the same split irreducible quadratic pencil. The result is uniform over arbitrary exterior and graph order. General 6g and reconstruction remain open. Self-audited only; no independent review or priority claim.

## 1. Unique exterior mates forced by a deleted-card action

We use the [six-shore motion theorem](RANK-FOUR-SIX-TYPE-F4-SIX-SHORE-CYCLES.md), [profile reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md) and fixed-shore refinement cited above. Denote the two six-site shores by S (source) and R (target) for this argument; their internal adjacency matrices H_S,H_R are unchanged. Outside these shores is an arbitrary vertex set E. Each shore's signed reflection is Q, with its own signed row matrix X as in the preceding reduction. Its binary alphabet has 22 elements, 12 active and ten neutral. Active columns on R occur only at the six source vertices; every vertex of E has a neutral column on each shore. The previous exact cross-block result shows that all six actual active columns on either shore are pairwise distinct. In the balanced case the six signed discrepancy directions are distinct; in the unbalanced case the matching zero blocks distinguish the two columns of each type. The new certificate also checks distinctness directly.

Fix a full-support omission v in S. The actual card isomorphism U restricts on R to an allowed permutation P, either a six-cycle or two three-cycles, with QP symmetric and H_R invariant. Outside R it is an involution, call it V, on all surviving source and exterior vertices. Put b=QP on the R alphabet; it is an involution. If c_i is the old column on R of any surviving outside vertex i, card conjugacy says

    c_(V i) = b(c_i).

In particular for i in S minus v, if b(c_i) is active, V i is a source survivor with that unique active column. If b(c_i) is neutral, the mate V i is in E. The number of vertices of E with column b(c_i) equals exactly one. Indeed the survivor column-multiset equation

    n_j - 1_(j=c_v) = n_(b j) - 1_(b j=c_v)

at j=c_i implies n_(b c_i)=n_(c_i)=1: the two actual source columns are distinct, i survives, and b(c_i) is neutral. Neutral multiplicities are full multiplicities, since v is active. Thus this mate is uniquely identified in the entire full exterior by its R column, even across different card permutations. If b(c_v) is neutral, its multiplicity instead vanishes. This distinction is essential.

This does not assume that V preserves the opposite shore. Active columns can map to neutral, as explicitly noted in the previous refinement. We now retain that possibility rather than incorrectly excluding it.

## 2. Local necessary conditions on the mate's second column

Split the five surviving source vertices into retained vertices I and moved vertices M, according as b(c_i) is active or neutral. The former have an involution f on I, with c_(f i)=b(c_i). The latter have distinct exterior mates e_i=V i, i in M. Let p_i be the full old binary column of e_i into the six source sites S. Each p_i is neutral for the source reflection, so it belongs to the ten-element neutral alphabet; its omitted coordinate is not assumed known.

Card conjugacy outside R compares the same unchanged induced adjacency, since the original discrepancy only crosses the shores. It gives the following necessary equalities:

    H_S(i,j)=H_S(f i,f j)       for i,j in I,
    p_i(f j)=H_S(i,j)           for i in M, j in I,
    p_i(j)=p_j(i)               for i,j in M.

The first follows from comparing two retained vertices. The second compares a moved source vertex to a retained source vertex. The third compares i with e_j: V exchanges them with e_i and j, respectively, and the graph is undirected. In particular it does not require a source-only automorphism. We may ignore all other exterior edges, including the adjacency among e_i, which could only add restrictions.

For each fixed pair H_S,H_R and old core cross block, each allowed P at a full-support v therefore has a finite list of possibilities for the map

    b(c_i) -> p_i,   i in M,

enumerated over the at most five source survivors and their ten-element neutral alphabets. The domain is the target-neutral column of the forced unique exterior mate, the value its source-neutral column. The certificate enumerates all involutions f by permutations on I filtered for f²=I and the exact column and internal graph conditions, then enumerates neutral columns p_i satisfying the second and third equalities. No exterior-order assumption is involved. It checks every actual full-support site separately, so repeated omission conditions are not conflated.

## 3. Simultaneous consistency over both shores

For a single target R, select one permitted P and local mate assignment at every required full-support omission. The same H_R and H_S are used for every omission. Accumulate the exact multiplicity difference equations with all active counts fixed by the cross block, as in the previous weighted-potential solver. Also accumulate the ordinary target-degree equalities and degree-class compatibility from that prior proof (these are necessary conditions even if degree values themselves are not otherwise fixed).

Whenever two selected local assignments share a target-neutral column, they must agree on its source-neutral column. Section 1 guarantees that the exterior vertex of that target pattern is unique in the full parent, not just inside the local card. It is therefore the same vertex in both assignments. Store every consistent map with the fixed marginal multiplicities implied by the joint difference equations. Unfixed marginal multiplicities are left unspecified. In particular, no upper bound is placed on neutral columns whose counts are not forced by those equations.

Repeat with the roles of the shores reversed, taking a common old cross block and common pair of H matrices. Each exterior vertex really has a pair of neutral columns (p,q), one on each shore. Any consistent left-target map requires the corresponding pair; a right-target map requires the same type of pair in reverse order. Take the union J of all required pairs in their common left/right coordinate order. If the same pair is required in both directions, only one vertex is demanded; this weakens the necessary condition and cannot introduce a false exclusion. Distinct pairs are distinct vertices. For each left neutral column i and right neutral column j we must have

    |{ (i,k) in J }| <= n^L_i,
    |{ (k,j) in J }| <= n^R_j.

We check these inequalities whenever the marginal count is fixed, leaving all others unbounded. This is deliberately a relaxation: we do not assert that passing it realizes a full exterior, or that it satisfies other correlations between unfixed marginals. But every actual pair of deck mates supplies such a joint witness, so failure excludes a midpoint/column profile.

The joint synchronization missing from the earlier count reduction is exactly this uniqueness-based identification of the mate across different ordinary cards and across the two shore descriptions.

## 4. Exact enumeration results

The standalone [sixg-joint-exterior-mate-check.js](sixg-joint-exterior-mate-check.js) regenerates the preceding six-site catalogue, using all 15 internal edge bits, all admissible permutations, exact signed coordinate matrices and weighted integer union-find with fixed active counts. It compares the old count-only filter, shared-H filter, degree filter, a single-card local mate filter, and the joint consistency test. The local filter alone does not improve the shared-H counts. The completed joint test gives:

| Sign regime | Full-support types | After shared H | After joint mate test |
|---|---:|---:|---:|
| balanced/balanced | 2 | 96 | 12 |
| balanced/balanced | 3 | 84 | 0 |
| unbalanced/unbalanced | 2 | 30 | 0 |
| unbalanced/unbalanced | 3 | 0 | 0 |

The previous 210 candidates are thus reduced to 12. The surviving joint (ordered midpoint profile, old cross block) count is also 12. The exact program outputs every surviving F pair, full-support masks, old cross matrix and unique internal H pair; it verifies the following additional structure.

- Both shores are balanced. Exactly two of the three opposite types have full changed rational support on each shore.
- Each surviving midpoint profile has exactly one old cross block and exactly one pair of induced shore graphs passing the necessary joint test. In the old cross block all three zero type blocks are either all zero or all one. In the first case each cross row has degree two and the two induced shore degrees are respectively one and three, up to exchange. In the other case each cross row has degree four and the two induced degrees are two and four, up to exchange. Both H matrices are regular. These statements concern only the twelve core sites, not the degrees including exterior.
- In all 12 midpoint profiles the restricted four-dimensional adjacency has characteristic polynomial

    Z^4+2Z^3-7Z^2-8Z+15 = (Z^2+Z-3)(Z^2+Z-5).

  At the unique nonfull opposite type on each shore, the projected omitted direction generates a two-dimensional invariant plane. The two complementary planes split along the shores (one pure direction per shore); this is checked by proportionality of F_source applied to the projected omitted line. Exact two-coordinate solving and checking all four coordinates gives the visible quadratic as one of the factors above and the unseen quadratic as the other. The polynomials are coprime and irreducible over the rationals (discriminants 13 and 21). Thus both final pencil roots at each nonfull deletion have the irrational trace obstruction for rational residual skew of rank two.

The first exact implementation obtained the same 12 versus 0 count pattern before adding the full final-profile assertions. The published program then regenerated all profiles and verified the additional spectral and unique H-pair assertions exactly. A further exploratory degree check on the ext-mate degree variables did not remove any of the twelve profiles; it is not used to claim additional progress.

## 4a. The twelve profiles are one canonical signed core pair

The final profile list admits a further exact normalization, which does not constrain any exterior. Relabel the six sites of each shore in the order (a+,a−,b+,b−,c+,c−), with sites now numbered 0 through 5. One representative has left internal edges

    05, 14, 23

and right internal edges

    01, 02, 04, 13, 15, 24, 25, 34, 35.

Its old cross matrix (left rows, right columns) is

    0 1 1 0 0 0
    1 0 0 1 0 0
    0 0 0 1 1 0
    0 0 1 0 0 1
    1 0 0 0 0 1
    0 1 0 0 1 0

with the usual signed discrepancy X_L B X_R^T, B=[[1,-1],[0,1]]. The midpoint restrictions are F_L=[[1,1],[0,-1]], F_R=[[-2,0],[1,0]]. Full-support types are a,c on the left and b,c on the right; nonfull types are therefore left b and right a. In this representative the right internal graph has two sign triangles together with a perfect matching between them.

The updated certificate compares each surviving pair (H_L,H_R,C,D_cross) to this representative, allowing exchange of the shores, simultaneous complementation of both full parent graphs, and relabeling within each shore by a permutation of its three matched pairs with independent within-pair exchanges (48 possibilities). Complementation replaces H by J-I-H, C by J-C, and D by −D; interchanging shores transposes C and D. The test verifies equality of all entries of both internal H matrices, the old cross matrix C and the signed cross discrepancy D after the two relabelings. It outputs an explicit witness for each of the twelve cases. Every case is equivalent to the displayed representative. The additional normalization was directly run against the regenerated twelve-profile list.

Full graph complementation preserves equality of ordinary decks and isomorphism or nonisomorphism, and relabeling core vertices can be extended to any unknown exterior. Hence the remaining 6g question may be reduced to this **single canonical signed twelve-site core pair with arbitrary exterior**. This is not a claim that the full parents are already isomorphic, nor that the displayed twelve-site graphs themselves have equal decks.

## 5. Audit and outstanding scope

All local mate choices use only the actual full-support motion theorem on the target; outside motions are allowed to exchange source and exterior vertices. A source vertex that is omitted is explicitly excluded from both the retained and moved sets. The identity across cards relies on distinct *actual active columns*, checked for all cross blocks, not on distinct degrees or on a cardinality bound. The source neutral column includes the omitted coordinate, with every possible value allowed by neutral-plane orthogonality. The pair-count inequality is only a necessary condition and the unknown exterior multiplicities are never artificially truncated. Both directions use the same two H matrices and same cross block; their marginal count systems remain independent relaxations except for the explicit necessary joint inequalities.

The entire nonscalar unbalanced six/six 6g branch is excluded; the balanced twelve-profile branch is still open, as are other open signed cores and general Kelly–Ulam. The result is not numerical verification at a fixed graph order. It is an exact restriction on the finite signed core of any possible counterexample with arbitrarily many other vertices.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), [Shabbir's switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked manuscript unavailable), [Dufresne et al. 2604.16567](https://arxiv.org/abs/2604.16567), and [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes unrestricted-rank distinct-walk-response reconstruction, which would subsume these distinct-response 6g cases if valid. The indexed abstract is accessible but the linked full manuscript/Zenodo source is still unavailable in this review; the repository tab lists no source repository. No exact prior joint-mate argument located in bounded review, no validation or priority determination for Rutz, no novelty guarantee. Self-audited, no independent review or formal verification; retain on research.
