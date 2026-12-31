# Entire 5b reconstructed: all-two circuit closure

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four and aligned rank-four discrepancy of proper signed core F4:01246 (5b). This closes the remaining all-two circuit in the four-simple-root branch, with arbitrary graph order and exterior and all permissible leaf sizes. Together with the [scalar and cut reduction](RANK-FOUR-F4-5B-SPECTRAL-CUT-REDUCTION.md), [three-root closure](RANK-FOUR-F4-5B-THREE-ROOT-CLOSURE.md), [singleton closure](RANK-FOUR-F4-5B-FOUR-ROOT-PROFILE-REDUCTION.md) and [unequal-circuit closure](RANK-FOUR-F4-5B-UNEQUAL-CIRCUIT-EXTENSION.md), the entire 5b type reconstructs. General corank four and Kelly–Ulam remain open. Written self-audit, exact local structural certificate, no independent review/formal verification or priority claim.

## 1. Six supported sites and the two sign patterns

Use the last family in the [four-root reduction](RANK-FOUR-F4-5B-FOUR-ROOT-PROFILE-REDUCTION.md): a,b,c,d each have two sites, and e is a balanced leaf of size 2,4 or 6. The signed totals of the four two-site types are common S. Simultaneously reverse all five columns if necessary so S=0 or 2. Write U=+1 or -1 for the scalar governing the unchanged ad,bc pairs, and R=-1/U for the leaf parameter. Intra-type edges are the same flag T on all four types: the signed diagonal row identity of that reduction fixes the flag from alpha,U,S, independently of the type. Every intertype incidence is extreme. Between a,c,d the signs governing old equality/opposition for ac,ad,cd are respectively (+1,U,-1), and in the new graph (-1,U,+1). A pair of sites is adjacent exactly when the product of its actual signs equals the indicated sign. The old incidence of a positive b site to a,c,d has signs (-1,U,+1), the new (+1,U,-1).

Choose a positive b site v and the other b site w. At deletion v the supported types of the exact rank-two orthogonal conjugator are a,c,d with span L=span(c-d,a-d). All six sites have unique full responses. The card permutation P has skew rank exactly four, since all six change, and saturation puts L in the skew image. Hence all six belong to its union of non-involutory cycles, which has at most eight sites. There are at most two additional sites in that union; elsewhere P acts involutively. The row directions before actual signs in L are (0,1),(1,0),(-1,-1) on a,c,d respectively, zero elsewhere.

For every cycle, the range of P-P^T is perpendicular to the constant vector restricted to that cycle, and for an even cycle also to the alternating-sign vector. Thus the signed L-row sum vanishes on each cycle, and for an even cycle on each alternating subset separately. In a four-cycle specifically opposite positions must carry opposite L rows.

## 2. Homogeneous signs S=2

Every circuit site is positive. No nonzero L row has its negative among these six sites. No four-cycle can carry any nonzero row. Skew rank four and six nonzero supported sites therefore force a single six-cycle or two triangles, with no additional sites. Let B denote all vertices outside those six and outside v, so P preserves B and J=P_B is an involution.

The induced old graph on the six sites for U=+1 has full a-c and a-d blocks, no c-d edges, and within-type T edges; the new has full a-d and c-d blocks, no a-c edges. The two old a sites have induced degree 4+T and the others 2+T; the two new d sites have degree 4+T, so P maps the entire old a pair to the new d pair. The old v row on the six selects c,d, the new a,c; hence P matches that incident row. For U=-1 the old six-site graph has only a-c intertype edges, new only c-d, and same T within each. P maps the old d pair of degree T to the new a pair of degree T. Old v selects d, new v selects a; again incident row matches.

The other b site w has exactly the same old and new patterns on these six as v, so its image under P must have the new v row profile there. Among B this identifies w uniquely. Every exterior has equal *counts* of neighbors on each of a,c,d, since their differences belong to K. But the new v profile selects two entire types and excludes one (U=+1) or one entire type and excludes two (U=-1), so no exterior can match it. Nor can a leaf site: for U=+1 the primed positive leaf selects c,d and the negative leaf selects a, whereas v selects a,c; for U=-1 the positive leaf selects c and negative leaf a,d, whereas v selects a. Thus J fixes w.

Remove w from B and call the remaining set B0; J still preserves it and acts involutively. Write H_a,H_b,H_c,H_d for the sums of the two old circuit adjacency rows on B0 at each type, and prime for new. On exterior all four sums agree. On leaf the respective profiles per site are (+1,R,-1,-R) in the old and (-1,R,+1,-R) in the new. Thus H'_a=H_a-2e_{B0}, H'_c=H_c+2e_{B0}, H'_b=H_b,H'_d=H_d.

If U=+1,R=-1, then H_a=H_d and H_b=H_c, while H'_a=H_c,H'_c=H_a. From the actual P mapping the a pair to d and the other four sites to a,c,

    J H_a=H_d=H_a,
    J(H_c+H_d)=H'_a+H'_c=H_c+H_a.

Subtracting yields J H_b=H_b. If U=-1,R=+1, then H_a=H_b,H_c=H_d, while H'_a=H_d,H'_c=H_a. By the whole-pair mapping d to a,

    J H_d=H'_a=H_d,
    J(H_a+H_c)=H'_c+H'_d=H_a+H_d,

so again J H_b=H_b. In both cases the old w row on B0 is unchanged and J-invariant by the card isomorphism fixing w. Subtracting it from H_b proves the old v row on B0 is also J-invariant, hence transported to its unchanged new row. The v-w edge is unchanged T and w is fixed. We already verified incident adjacency on all six support sites. Extend P by fixing v; it is a full isomorphism.

## 3. Balanced signs S=0: finite structural cycle certificate

Each type has a positive and negative site; v=b+, w=b-. Order the six supported sites as

    0=a+, 1=a-, 2=c+, 3=c-, 4=d+, 5=d-.

Let C be the number of additional sites in the non-involutory union (0,1,2). With skew rank four and all six support sites in that union, the only configurations are: C=0 a six-cycle or two triangles; C=1 a triangle and four-cycle; C=2 two four-cycles. The six supported rows and C zero rows must satisfy the exact cycle-sum conditions of section 1. These give exactly 16,12,12 permutations respectively, before testing adjacency.

Each additional site has one of the following exact old/new profiles on the six supported sites:

- A leaf site of either sign: old governing signs (1,-1,U) across a,c,d, new (-1,1,U). Select an edge where the product of the leaf sign with a site's actual sign equals its governing sign.
- An exterior site: its three signed neighbor sums on a,c,d agree (because a-c,c-d belong to K and A preserves K). They are -1,0,+1. If +1 or -1, it selects exactly all three sites of that sign. If zero, it selects independently both or neither site on each type. These ten profiles are unchanged in the new graph.
- The other b site w: its sign is -1 and its old/new intertype profiles are the b governing signs of section 1. At most one additional site can be w.

The mutual adjacency of two additional sites is unchanged, because no discrepancy edge connects two of these outside sites, and we allow either binary value. Thus all actual assignments are contained in this finite structural test, even though some tested profiles may not occur in any full graph. We need no size bound on leaf or exterior for this enumeration.

The [standalone exact certificate](fiveb-alltwo-card-cycle-check.js) loops over these permutations and profile assignments and asks whether all edges and nonedges in the union match under P. A second direct implementation generated permutations by cycle partitions and exterior columns by their six binary bits, constrained by equal signed sum; all tested case sets and counts agreed. The table of passing counts is

| U | T | C=0 | C=1 | C=2 |
|---|---|---:|---:|---:|
| +1 | 0 | 2 | 0 | 0 |
| +1 | 1 | 2 | 2 | 0 |
| -1 | 0 | 2 | 2 | 0 |
| -1 | 1 | 2 | 0 | 0 |

For C=0 the passing permutations (vectors of images in the listed index order) are independent of T:

    U=+1: [4,5,0,1,2,3] or [5,4,1,0,3,2].
    U=-1: [2,3,4,5,0,1] or [3,2,5,4,1,0].

The first in each line is two sign-preserving triangles, and the second a sign-flipping six-cycle. For C=1 the passing additional site is always w (index 6), and the only permutations are

    U=+1,T=1: [1,6,5,4,2,3,0] or [3,2,0,1,6,4,5].
    U=-1,T=0: [2,3,1,0,5,6,4] or [6,0,4,5,3,2,1].

These are exact finite cycle-incidence conditions, not tests of graph orders or spectra. All survivor sites outside the cycle union remain unrestricted, except that P acts as an involution. The following omitted-row argument handles them.

## 4. Two triangles reconstruct; the sign-flipping six-cycle is impossible

First the six-cycle cases from the table are impossible. Their site map has exactly the same type transfer as the two triangles, but reverses every actual sign. By direct comparison of the b intertype signs, the old w row on the six sites is mapped to the new v row. No survivor outside the cycle union has that profile. In each of the two U modes the new positive b profile picks one sign per type, namely (+,+,-) for U=+1 or (+,-,-) for U=-1. Neither is constant in sign across all three types, so no exterior can match (the only exterior profiles selecting one site per type have all three signs equal). The primed leaf profiles are (-1,+1,U) and their negatives, neither equals the new v profile. The new w profile is the negative of v, also distinct. These exhaust the survivors in B. Contradiction to existence of the actual P.

For the two sign-preserving triangles the old v row on the six is mapped to its new row: the old-to-new type transfer is a→d,c→a,d→c when U=+1, and a→c,c→d,d→a when U=-1. The old w row, having the opposite sign profile, maps to the new w row. In B only w has that profile by the same exterior/leaf check with every sign reversed. Thus J=P_B fixes w. Let B0=B minus w. Write h_i for the old adjacency row on B0 at site i, viewed as a column, and define H_a=h_{a+}-h_{a-}, similarly H_b,H_c,H_d. Here H_b=h_v-h_w. On every exterior coordinate these signed differences coincide, since all pair-type differences lie in K and A preserves K. On leaf the differences are respectively e_{B0}, R e_{B0}, -e_{B0}, -R e_{B0}. Consequently if U=+1 then H_b=H_c, H_a=H_d=H_c+2e_{B0}, and H'_a=H_c,H'_c=H_a. If U=-1 then H_b=H_a, H_c=H_d=H_a-2e_{B0}, and H'_a=H_d,H'_c=H_a.

For U=+1 the sign-preserving transfer c→a gives J H_c=H'_a=H_c=H_b. For U=-1 the transfer a→c gives J H_a=H'_c=H_a=H_b. Since J fixes w it fixes the unchanged h_w. From H_b=h_v-h_w, it also fixes the unchanged h_v on B0. The v-w edge T is unchanged, and the v row on all six support sites was checked. Thus extending P by fixing v gives a full isomorphism.

## 5. Collar triangle profiles reconstruct or are impossible

The C=1 cases have exactly one additional site w, and the triangle contains w and either the a pair or the d pair. In every listed case the old v incident row on the seven sites maps exactly to the new row. This follows directly from the given image vectors and the old/new b signs of section 1 (with the v-w edge always T); for clarity the selected old and new index sets are

    U=+1,T=1: old {1,2,4,6}, new {0,2,5,6};
    U=-1,T=0: old {1,3,4}, new {0,3,5}.

Both image vectors in each line send the corresponding old set to the new one.

Let B be all remaining survivors, hence precisely leaf and exterior. Its permutation J has J²=I. Write h_i for the old row vectors restricted to B, e_B the nonzero signed leaf column, and H_b=h_v-h_w. On B the exact primed rows satisfy

    h'_{a+}=h_{a+}-e_B, h'_{a-}=h_{a-}+e_B,
    h'_w=h_w, h'_v=h_v, h'_{d+}=h_{d+}, h'_{d-}=h_{d-}.

Let H_a=h_{a+}-h_{a-}, H_d=h_{d+}-h_{d-}. Their signed exterior sums agree with H_b, and on leaf H_a=e_B,H_b=R e_B,H_d=-R e_B. Thus H_a=H_b+(1-R)e_B across B.

If the triangle contains d+,d-,w, all three rows are unchanged between parents. From the actual triangle permutation of these rows and J²=I it follows that they are all equal: applying J twice sends a row to its second successor, so every row equals its second successor, and this is transitive on the triangle. But H_d on the nonempty leaf is -R e_B, nonzero. Impossible.

If the triangle contains a+,a-,w, in U=+1 its orientation is a+→a-→w→a+. The actual row transport gives

    J h_{a+}=h_{a-}+e_B, J h_{a-}=h_w,
    J h_w=h_{a+}-e_B.

From J² h_{a-}=h_{a-} we get H_a=e_B; hence J h_{a+}=h_{a+}, and h_w=h_{a+}-J e_B. As R=-1, H_b=H_a-2e_B=-e_B, giving

    h_v=h_{a+}-J e_B-e_B.

The right-hand side is J-invariant. For U=-1 the orientation is a+→w→a-→a+, whence

    J h_{a+}=h_w, J h_w=h_{a-}+e_B,
    J h_{a-}=h_{a+}-e_B.

Now J² h_{a+}=h_{a+} gives H_a=e_B, so J h_{a-}=h_{a-} and h_w=h_{a-}+J e_B. As R=+1, H_b=H_a=e_B, giving

    h_v=h_{a-}+J e_B+e_B.

Again J-invariant. This verifies the omitted v row on B in every surviving case, without requiring J to fix the leaf or exterior. The row on the seven cycle sites already matches by the explicit sets above. Extend P fixing v to obtain a full isomorphism.

## 6. Conclusion, audit and attribution

Both sign patterns of the all-two four-root family reconstruct. The argument at S=2 uses induced degrees to force whole-pair transfer and does not assume twins in the full graph. In the balanced case the finite check enumerates a forced bounded cycle union, allowing all exterior profile columns and both possible additional-site edge flags, not full graphs or a numeric graph-order case. The row equalities on untouched exterior use only K-invariance and signed total differences. The outside permutation can be arbitrary involutory; the last triangle argument explicitly keeps J e_B rather than assuming leaf preservation. Every extending permutation is the actual card isomorphism, not just a rational-pair matching, and every omitted incident edge and nonedge is verified. No global distinct-response assumption or independent review.

Together with the earlier spectral branch proofs, this closes the entire proper 5b core. Seven of eight proper five-type cores, all eleven six-type and every larger proper connected rank-four core are now reconstructed/excluded under the common ordinary walk corank-four hypothesis. The remaining nonscalar 5c, smaller connected/disconnected cores and rank-two discrepancy at corank four require separate work. General Kelly–Ulam remains open.

Credit [Stanić, classification Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488) rooted generalized cospectrality and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank routes (retained proof inaccessible). Renewed Dec 31 direct primary-source search found [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), proposed distinct-full-response theorem without corank restriction, manuscript still inaccessible locally. Possible overlap; no priority or validity claim. Keep on research pending consolidated independent mathematical review.
