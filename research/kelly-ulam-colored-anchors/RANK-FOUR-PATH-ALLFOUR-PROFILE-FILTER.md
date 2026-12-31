# Connected four-type path: exact paired-card filter with an eight-site shore

31 December 2026. Restricted necessary-profile theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At walk corank four and full-rank aligned discrepancy in the connected four-type path, suppose at least one shore consists of two four-site signed types. All-four candidates reduce to two integer midpoint profiles (interchanging the shores exchanges them). A mixed source facing an all-four shore reduces to 100 or 96 profiles, depending on which source type is tiny. These are necessary conditions only; actual exterior extension is open. Arbitrary parent order.

## 1. Qualified eight-site omissions

Use [the path shore bound](RANK-FOUR-PATH-SHORE-BOUND.md) and the midpoint reflection. Order the types as source internal u, source endpoint v, target internal t, target endpoint s. Their sizes are respectively m,n,p,q, all two or four, and p=q=4. In these signs

    D=u odot (t+s)+v odot t.

A nonzero cross block changes every vertex pair in that block. The absent endpoint-to-endpoint block has zero signed matrix coefficient in both parents by the midpoint reduction; its entries need not be zero. All target sites have unique full walk response. At an omission in either source type, say it is **full** if the cross resolvent difference on K is nonzero on both target directions, equivalently if the resolvent of the old restriction to K has nonzero cross entries from that source into both target signed directions. Such an omission changes all eight target sites.

For a full omission with b=0 unseen simple invisible roots, or with b=1 and other source type of size four, the [qualified eight-site analysis](RANK-FOUR-UNBALANCED-C4-ALLFOUR-CLOSURE.md), section 1, applies: the actual matching P is exactly two four-cycles on the target sites with a symmetric commuting residual Q_R P, and involutions elsewhere. The argument depends only on the support of all eight changed sites, the skew bound, and the unseen eigenvector having nonzero source and target projections. For b=1 and other source four, rank-six saturation would force three four-cycles with the unseen residual skew range perpendicular to the target plane, a contradiction. At rank four any residual skew would be on the target alone, again contradicting its nonzero source projection. This does not qualify a full b=1 omission when the other source type is tiny, nor a high omission. The exact table below uses only these qualified cases.

## 2. Exact signed coefficient and cross-column domains

In the unnormalized signed basis, write the two midpoint blocks L=(a,b,c,d) and R=(e,g,h,k) in row-major order. The old restriction is

    A_K = [[a, b, -p/2, -q/2],
           [c, d, -p/2, 0],
           [-m/2, -n/2, e, g],
           [-m/2, 0, h, k]].

The integer coefficient ranges on a shore of sizes m,n are a in [-m/2,m/2-1], d in [-n/2,n/2-1], b in [-n/2,n/2], c in [-m/2,m/2], with m*b=n*c. These are necessary signed binary neighbor bounds; no sufficiency is asserted.

Compute the exact number of distinct invisible roots by the rank of (I,A_K,A_K^2,A_K^3), and the visible count from each basis direction by its Krylov rank. The operator is diagonalizable because it is symmetric in the signed-basis Gram metric. Each invisible eigenspace projects injectively onto either shore because the cross block is invertible. Every doubled root is visible at every active omission. Thus the difference between distinct-root count and visible-root count is exactly the number b of unseen simple roots. A source direction i has a full row exactly when for each opposite target coordinate j at least one of (A_K^r)_(j,i), 0<=r<=3, is nonzero. The equivalence follows from the resolvent expansion and Cayley–Hamilton; no leading-order-only condition is used.

Internal source columns on the eight target sites have forced word (1-sign*(t+s))/2. Endpoint source columns have forced values on t, and on s an arbitrary four-entry binary word balanced against the s line. There are six such neutral words (zero, all-one, and the four opposite-sign pairs). The source-endpoint and target-endpoint signed balance in the absent discrepancy block requires the total of the two sign classes of source columns to coincide at each s site. The exact ordered domain therefore has six configurations if the source endpoint is tiny, or 90 if it has four sites. The source ordering is plus sites then minus sites, internal then endpoint. The reverse domain is the transpose of precisely the same incidence matrix. This avoids treating the unchanged endpoint block as empty.

## 3. Paired motion filter and output

[The exact verifier](four-type-path-paired-profile-filter.js) reuses the previously checked [5c paired-column routines](fivec-paired-column-count-filter.js), including the eight-site quarter-turn, invariant induced-graph and full degree-order tests. For each qualifying omission it demands the same target induced graph and common target degree ordering. The binary column multiset of all surviving source sites and arbitrary exterior sites must be invariant under the action Q_R P. Exterior sites have only neutral columns and their unknown **full** multiplicities are constrained by union-find equalities and fixed nonnegative counts. Only the actual omitted source column is subtracted. These constraints are necessary; the code does not assert they suffice for graph isomorphism.

Qualify only full low source rows as in section 1, and when both shores are all-four apply the same test in the reverse direction on the transposed incidence matrix. For any coefficient tuple with no qualifying row on a direction the test on that direction is vacuous. All arithmetic of the four-dimensional rank tests is exact BigInt elimination. The direct run gave 7,968 cached distinct side feasibility checks and the following complete counts:

| (m,n) source | (p,q) target | initial tuples | retained |
|---|---|---:|---:|
| (4,4) | (4,4) | 6,400 | 2 |
| (2,4) | (4,4) | 1,920 | 100 |
| (4,2) | (4,4) | 1,920 | 96 |

The only all-four midpoint pairs are

    L=(-2,1,1,0), R=(1,-1,-1,-1),
    L=(1,-1,-1,-1), R=(-2,1,1,0).

Both have four distinct invisible roots; the internal types have b=0 and full cross response, the endpoints have b=2 and identically zero cross response between them. They therefore have complementary two-dimensional endpoint cyclic planes, as in the mixed endpoint reduction, though their coefficients depend on the different sizes. Fifty of the 90 ordered endpoint incidence configurations are still feasible at the first coefficient pair if only this filter is used.

The 100 and 96 mixed-source profiles are fully listed in the verifier output rather than identified as solutions. All-four path and mixed-versus-all-four path cases remain open after this filter. The separate both-mixed analysis reduced its nonadjacent-large profile to the split pencils and exterior partner conditions. No claim of general resolution or independent review.

## 4. Audit and boundaries

Every used eight-site motion is analytically qualified. The absent cross block is explicitly enumerated with both signed balances; the reverse test is not an independent rechoice of that block. A repeated column word within one signed class may use the same necessary constraint in the table; active cross patterns distinguish the two types and signs, so deduplicating words does not merge distinct omitted discrepancy vectors. Degree patterns are common across representative types and signs. The input rank uses the integer matrix at actual even sizes, not rounded orthonormal coefficients. The constraints are finite structural support/multiplicity reductions, not bounded-order enumeration of graphs. No finite exterior order is imposed.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier eight-site and paired-column proof framework, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank work (retained proof inaccessible). The [Rutz proposal](https://aixiv.online/abs/2612.12018) on distinct walk sequences has possible overlap with the all-four branch; full text inaccessible in this bounded source check, no priority or correctness claim. Written self-audit and directly executed exact local verifier only. Retain on research.
