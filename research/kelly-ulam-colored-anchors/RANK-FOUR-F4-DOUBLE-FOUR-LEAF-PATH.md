# Double four-leaf path restrictions in nonscalar 5f

29 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and rank-four discrepancy of F4 type 5f, assume the two mixed sites are singletons, both pure leaves have four sites, and the midpoint couples those leaves. Every pure k omission then has exactly two four-cycles on the eight leaf sites, and the only nonzero midpoint leaf coupling coefficients are ±1/4 (rather than ±1/2). The induced graph and degree distributions satisfy additional restrictions below. This is not a full closure. Arbitrary exterior and graph order; self-audited, no independent review or priority claim.

## 1. Every pure-k omission saturates the two-reflection bound

Use the [leaf support bound](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md) and [mixed-singleton eigenline](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md). The common invisible space K=span(f,g,l,k) has four mutually perpendicular signed columns, with l support two, f and g each support four, and k including the two l sites and a nonempty pure k type. The midpoint F preserves the two perpendicular shores L=span(f,g), R=span(l,k), and is diagonal on R. The full aligned discrepancy is D=A'-A=f odot l+g odot k (odot denotes the symmetric dyad). Assume the f-g midpoint coefficient beta is nonzero.

The normalized invisible matrix of A in order (l,f,g,k) is irreducible symmetric tridiagonal: the l-f and g-k cross terms come from -D/2, and the f-g term comes from beta. Every invisible root is simple, and every eigenvector has nonzero endpoint k coordinate by recurrence. At every pure k omission v the projection of e_v onto K is a nonzero multiple of this endpoint, so all four invisible roots are visible.

Use the original orthogonal conjugator q negating L and fixing R and K-perpendicular. It fixes v, and an actual matched card permutation U factors as qB, where B commutes with the old card and fixes its walk space. The apex dimension bound implies B symmetric at this omission. Consequently skew rank U is at most four.

The difference T of the aligned full resolvents has only cross blocks between L and R, since A'=qAq. At v its column is of the form t_f(z) f+t_g(z) g, with both rational coefficients nonzero. The leading Laurent term of t_g is of order z^(-2), from the nonzero discrepancy g k_v; the leading term of t_f is of order z^(-3), from the nonzero length-two path f-g-k in the invisible matrix. Both four-site leaves have individually unique full walk responses: no vector e_i-e_j supported on two sites can have a nonzero component of f or g in K. Therefore the eight changed paired points belong to actual non-involutory cycles.

The bound of at most twice skew rank on their total union is saturated. U has exactly two actual four-cycles, on the eight leaf sites, and all other survivor cycles have length at most two. Its skew range N has dimension four and contains L by saturation in

    U-U^T=(q-I)B-B^T(q-I).

On N, U is a quarter-turn J with J²=-I and J^T=-J. Since q preserves N and B=qU is symmetric, qJ+Jq=0. In particular J sends L into N intersect L-perpendicular. Denote U's restriction as a permutation of the eight leaf sites by C. Thus C f and C g are perpendicular to L.

## 2. Precisely two cycle patterns, and a nonmaximal coupling

On each actual four-cycle the vectors in N have opposite coordinates that are negatives. Because f,g are both in N and have disjoint supports, opposite sites belong to the same leaf and have opposite signs there. Each cycle is either entirely on one leaf, or alternates between the leaves. Since both leaves have four sites, the two cycles are either both pure (one on each leaf) or both alternating. In the pure pattern C preserves both leaf supports; in the alternating pattern C exchanges them. In either case C f and C g are balanced four-site signed vectors, supported each on a whole leaf, and perpendicular to the respective original signed leaf vector.

Let S=supp f union supp g, and H=A[S,S]. The discrepancy never changes an edge within S, so the true card permutation C is an automorphism of H. The column actions on this induced graph have the form

    H f = a f+b g,
    H g = b f+c g,

where b=4 beta, and f,g now denote their restrictions to S. This follows by projecting the full actions onto the disjoint leaf supports. Since the graph is simple and each signed leaf has two positive and two negative sites, evaluating the cross-block action on any site yields b in {-2,-1,0,1,2}; b is nonzero by hypothesis. The two diagonal coefficients a,c are likewise integers.

We show |b| cannot equal two. If b=2 or -2, each row of the binary cross block from f to g achieves an extreme signed sum of two, so the entire cross block has the form

    X=(1 1^T + sign(b) f g^T)/2

with the four-site vectors used in the relevant row/column positions. It annihilates every balanced vector orthogonal to the respective signed leaf vector, as does its transpose in the reverse direction. But C commutes with H; hence

    H (C f)=a (C f)+b (C g),
    H (C g)=b (C f)+c (C g).

The two vectors C f and C g are supported on opposite leaves, are balanced, and are perpendicular to the signed vector on their own support. The cross block must therefore send one to a nonzero multiple of the other, contradicting annihilation. Thus b=±1, i.e.

    beta = ±1/4.

This excludes the two extreme midpoint couplings for all exterior sizes. Moreover every row and column of the cross block has one or three ones: its signed imbalance is b times a sign and hence odd. In the pure cycle pattern, C acts transitively on each separate leaf, so the cross-block row degrees and column degrees are constant; their common value is one or three. The block is therefore a permutation matrix or its binary complement. The induced graphs on the separate leaves are circulant and their signed diagonal eigenvalues a,c are 0 or -1 (opposite-site edges with negative sign; the two neighboring signs sum to zero).

In the alternating pattern, each of the separate induced four-site graphs has two orthogonal balanced sign eigenvectors: the original f or g and the C image of the other. For example on f the first has eigenvalue a, and the second has eigenvalue c, from the displayed action of H and the two disjoint supports. Such a simple four-site graph is regular. To see this, normalize the two sign vectors and complete them to an orthonormal basis by the constant vector and the third balanced sign vector. The first two eigenvectors leave the last two-dimensional plane invariant by symmetry. In the diagonal adjacency entries, all four squared basis components are constant, while the only possible cross term comes from the constant vector and third balanced sign vector and has different signs at its positive and negative sites. The zero diagonal forces this cross coefficient to vanish. Thus the constant vector is an eigenvector, proving regularity. The two induced graphs are isomorphic under C's exchange of leaves, and their possible a,c must both occur among the balanced eigenvalues of the same regular four-site graph (empty, matching, four-cycle, or complete).

## 3. Degree distinction between the cycle patterns

The original ordinary-deck alignment gives D I_d=0 for every full degree-class indicator I_d, by subtracting matched card degree histograms as in [the tiny-f closure](RANK-FOUR-F4-TINY-F-LEAF-COUPLED-CLOSURE.md), section 3. Rows on the opposite shore span both f and g evaluations, so f^T I_d=g^T I_d=0. Each leaf's positive and negative sites balance separately at every full degree.

At a pure k omission v, the adjacency to every g vertex changes, with signed discrepancy k_v g_i; every f adjacency to v remains the same. Suppose the two cycles are pure. The g cycle has opposite signs at opposite positions. Consecutive full degrees differ by at most one, from the matched card degree relation. The four g sites can involve at most two distinct full degrees by their balanced sign counts. They cannot all have the same degree: then the card relation at each arrow would force the next sign to be the negative of the current one, hence opposite cycle positions would have equal signs. Thus g has exactly two adjacent full degree values, each attained by one site of each sign. The f sites all have equal degree in the old card (its aligned degree entries agree with those of the new card on f); their full degrees differ by at most one.

Suppose instead the two cycles alternate. On either cycle let p,p' be its opposite f sites, with f signs s,-s, and let r,r' be its opposite g sites, with g signs t,-t. The difference of the paired-point second coordinate at the fixed omission is a common nonzero rational factor times lambda_i T_{vi}. Summing around this actual matching cycle gives zero; equivalently

    s t_f(z)(lambda_p-lambda_p')
      + t t_g(z)(lambda_r-lambda_r')=0.

Here lambda_i is the full ones-resolvent response, leading 1/z and with full degree as its z^(-2) coefficient. The leading orders t_f=z^(-3) times a nonzero constant plus higher terms, t_g=z^(-2) times a nonzero constant plus higher terms, force equality of the full degrees of r,r' by the z^(-4) coefficient. Thus **opposite g positions on every alternating cycle have equal full degree**, whereas in a pure g cycle the opposite positions have different degree levels. For the latter assertion, if an opposite pair had the same degree, the other opposite pair would have the other degree and every arrow would change degree. An arrow changing degree forces the two endpoint signs (after multiplication by k_v) to be equal, from the old/new omitted adjacency bits. All four signs would then be equal, impossible. We have not proved that the same cycle pattern occurs at different pure k omissions.

## 4. Audit and status

The original aligned deck is used throughout; no literal realignment involving the repeated mixed pair is needed, and its full diagonal functions need not be identical. The simple invisible roots and visibility at pure k are consequences only of the nonzero path edges. Eight unique changed sites force actual, not compressed, four-cycles; support saturation places L in the skew range, and symmetry of B gives the orthogonality of its rotated copy. The binary extreme-row argument and induced automorphism are exact. The degree equality in an alternating cycle uses a Laurent coefficient of the exact rational fixed-line matching identity, not an independent-matching assumption. No restriction on exterior links or graph order is imposed. The zero-coupling case and other nonscalar branches remain open.

Primary classification [Stanić Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). Earlier [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited, full retained argument unavailable. Renewed source search finds [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct-walk proposal, still no full manuscript inspected; this branch includes the repeated mixed pair and lies outside that advertised scope. No validity or priority conclusion. General Kelly–Ulam remains open; keep this structural reduction on research pending independent review.
