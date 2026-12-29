# Sharp leaf-side support reduction for the F4 cores 6e and 5f

29 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At ordinary walk corank four and full-rank aligned discrepancy, the open F4 reflection cores 6e and 5f have the following necessary sizes on their two disjoint pure leaf supports. If both supports have at least four sites, both have exactly four. If one has two sites, the other has at most eight. The two-by-two leaf case already reconstructs. In the common scalar quadratic-pencil case only the two-by-four leaf sizes can still remain nontrivial. These bounds are independent of the graph order and unchanged exterior, and substantially reduce the earlier sixteen-site bounds. Neither core is fully resolved. Self-audited; no independent review, formal verification or priority claim.

## 1. Setup

Use the [F4 midpoint cubic theorem](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md), section 4, and the [signed-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md). The representatives are

    6e: k,h-k,h,h+g,h+k,f;
    5f: k,h-k,h+g,h+k,f.

Put l=h-g. The common invisible space K is the orthogonal direct sum of two two-dimensional planes with disjoint coordinate supports:

    L=span(f,g), R=span(l,k).

Here f and g are signed columns supported on two different pure leaf types (g is the old h+g type in these coordinates); they are perpendicular, and their nonzero entries are ±1. The R row types are k,l-k,l,l+k in 6e, and k,l-k,l+k in 5f. All displayed types are nonempty. The midpoint F=(A+A')/2 preserves both shores, and

    D=A'-A=f odot l+k odot g

has invertible cross block; odot denotes the symmetric dyad. Negating either shore gives a full regular orthogonal conjugation from A to A'. In particular the cross block of A restricted to K is exactly -D/2, invertible as a map between shores. Each leaf cardinality is a positive even integer, since f and g separately annihilate ones; if both are two then the reflection on L is the product of two literal disjoint transpositions and reconstructs. We address larger supports.

At an omitted site v of either mixed type l+k or l-k, its leading rational discrepancy column D e_v changes all sites on L. Every site on a leaf of size at least four has a distinct full walk response from every other site: equality of responses would give e_i-e_j in K, which is impossible for a vertex of a pure leaf of that size, since any nonzero L component there is nonzero on the entire leaf. The opposite shore and exterior cannot remove other entries of that component. This remains true when the other leaf has size two and may carry repeated responses.

Let u=P_K e_v in R. The projections of each invisible eigenspace of A onto both shores are injective by the invertible cross block, so each has dimension at most two, and a doubled eigenspace is visible at every active v (its projection spans R). Also u sees at least two distinct invisible roots because a vector in one shore cannot be an eigenvector. Write b(v) for the number of unseen simple invisible roots at v; hence b(v)<=2.

The actual survivor permutation U matching the cards factors U=q B, with q negating L (rank(q-I)=2) and B orthogonal commuting with the old card and fixing its walk space. The earlier apex zero-extension bound yields rank(B-B^T)<=2 b(v): an unseen simple invisible eigenspace can contribute at most two card-invisible dimensions, while a visible original eigenspace loses one dimension and other roots contribute at most one. Thus

    rank(U-U^T) <= 4 + 2 b(v) <= 8

by the exact expansion of the skew part. Each changed site with unique response belongs to an actual non-involutory cycle (the paired-point fixed-line intersection argument), and the total union of such cycles has size at most twice the skew rank. At equality in that length bound all cycles are four-cycles.

## 2. Ten distinct changed leaf sites force two unseen simple roots

Suppose at least ten sites of L with individually unique responses are changed at a mixed omission. We prove b(v)=2.

If b(v)<=1 then the skew rank is at most six, and the ten sites require rank at least six since real skew rank is even. It must be six, and saturation in the rank expansion

    U-U^T=(q-I)B-B^T(q-I)+(B-B^T)

forces rank(B-B^T)=2, and the range N of U-U^T contains both range(q-I)=L and range(B-B^T). The latter is the whole two-dimensional invisible card eigenspace at the unique unseen simple root theta, including the survivor restriction of a nonzero original invisible eigenvector phi at theta with phi_v=0. Its R component is nonzero by the invertible cross block; since it annihilates ones on its disjoint shore, its support on R has at least two sites, none omitted. They are disjoint from the ten changed L sites. All these sites belong to the non-involutory cycle union because phi is in N. Hence that union contains at least twelve sites, its maximum at rank six. Equality gives exactly three actual four-cycles.

As in [the eight-shore saturation theorem](RANK-FOUR-SIX-TYPE-F4-EIGHT-SHORE-CYCLES.md), this equality is impossible. For completeness, on the six-dimensional N, U is a quarter-turn J, J²=-I, J^T=-J. Since L is contained in N, q preserves N and negates L there. On N=L+S with dim S=4,

    B-B^T=qJ+Jq=diag(-2J_LL,2J_SS).

The compression J_SS has kernel dimension at most two, since J is invertible and sends its kernel into L. Therefore rank(J_SS)>=2. Since the entire skew rank of B is two, J_LL=0 and the range of B-B^T lies in S: N is an invariant subspace for B and B^T, and the rank-two block in N already accounts for its entire range. But phi has nonzero L projection by the invertible cross block. Contradiction. Thus b(v)=2.

This reasoning needs only two R support sites for a nonzero invisible projection. It works for both core templates and permits the repeated pair on the other leaf.

## 3. Two mixed types with two unseen roots force equal leaf sizes

If both leaves have size at least four and their total exceeds eight, every site on L has a unique response, and the number is even, hence at least ten. Section 2 applies to every omitted site of either mixed type. Likewise if one leaf has two sites and the other at least ten, its large leaf alone supplies ten distinct changed sites, so again section 2 applies at both mixed types.

Choose one v_+ of type l+k and one v_- of type l-k, absorbing their actual row signs into the respective basis vectors. The projected vectors u_+,u_- in R have evaluations

    (l^T u_+, k^T u_+)=(1,1),
    (l^T u_-, k^T u_-)=(1,-1)

after harmless multiplication by the sign of the site. They are independent. With b(v_+)=b(v_-)=2, the four-dimensional invisible space has four distinct simple eigenvalues: there are two unseen simple roots and at least two visible roots at each omission. Each u sees exactly two roots. Every eigenvector has nonzero projection on R, so it has nonzero inner product with at least one of the independent u_+,u_-. The two sets of visible roots thus cover all four, and as each has size two they are disjoint.

Let V_+,V_- be the corresponding two-dimensional orthogonal invariant planes, containing respectively u_+,u_-. In particular u_+ and u_- are perpendicular and form an orthogonal basis of R. The R component of A u_+ is a multiple of u_+: it is perpendicular to u_- because A u_+ lies in V_+ and u_- lies in V_-. Subtract that multiple of u_+ from A u_+; its L component is -D u_+/2=-(f+g)/2, and belongs to V_+. Similarly f-g belongs to V_-. Orthogonality yields

    0=<f+g,f-g>=||f||²-||g||².

Therefore the two leaf sizes are equal. The scenario with one leaf size two and the other at least ten is impossible.

In 5f, there is an additional contradiction even before considering leaf sizes. Orthogonality of u_+ and u_- means

    0=(1,1) G^(-1) (1,-1)^T
      =(||k||²-||l||²)/det G,

where G is the Gram matrix of the basis (l,k). But in 5f the pure k type is nonempty and the pure l type is absent, while both mixed types contribute equally to both norms. Thus ||k||²>||l||². Consequently in 5f the two mixed omissions cannot both have b=2. This independently gives the asserted bounds for that template.

## 4. Equal large leaves are impossible in 6e as well

It remains to rule out the larger equal leaf sizes. If both leaf sizes are greater than or equal to four and their total exceeds eight, equal even sizes force both at least six. We have the two-visible-root structure just derived. For v_+ in the mixed plus type, the full rational resolvent discrepancy T e_v is a scalar rational function times f+g (including the actual sign of v_+). Indeed decompose u_+ into its projections at its two visible eigenvalues. Their L components sum to zero because u_+ lies in R. Reflection on L gives the resolvent difference as -2 times the sum of these L components divided by their respective z-theta denominators. It has fixed direction, and its leading coefficient is D e_v, which is a sign times f+g. Thus the exact changed support is both whole leaves.

We use the [signed-cycle restriction principle](RANK-FOUR-SIX-TYPE-F5-CLOSURE.md), section 1, in its elementary form. At v, the old and new paired points differ by a common nonzero rational factor times the entries s_i of f+g in the first coordinate, and times s_i lambda_i in the second (up to fixed nonzero factors common to the omission). For any compressed matching cycle of changed sites, sum both coordinate differences around the cycle. In particular sum s_i lambda_i=0. The Laurent coefficients of the full walk response lambda_i are exactly the walk vectors; hence the signed vector equal to s_i on that cycle's sites and zero elsewhere belongs to K. It is supported entirely on L, so belongs to span(f,g). As f,g have disjoint supports and every entry within each leaf is nonzero, the cycle contains either the whole f leaf, the whole g leaf, or both. A proper nonempty subset of one leaf cannot occur.

Write the common size as m, an even integer at least six. The compressed changed permutation either has one cycle of length 2m, or two cycles of length m. Restoring unchanged sites can only lengthen the actual cycles. One cycle of length at least 12 contributes skew rank at least 10, greater than the upper bound eight. Two cycles of length at least eight each do so as well (each contributes at least six). For m=6, two compressed six-cycles each contribute at least four, hence the actual skew rank must be eight. Each actual cycle must have exactly six sites: increasing length to seven would increase its skew rank to six, exceeding the total budget. There is no room for another non-involutory cycle. Thus N is supported solely on L.

But equality in the rank upper bound 2+2+4=8 implies rank(B-B^T)=4 and its range lies in N. Both unseen simple roots must contribute their full two-dimensional card-invisible spaces. In particular the range contains an original nonzero unseen invisible eigenvector restricted to the survivors, with nonzero projection onto R by the invertible cross block. This is incompatible with N supported solely on L. Hence the last equal sizes six are impossible too.

Combining sections 2–4, if both leaf sizes are at least four, their total cannot exceed eight and each is four. If one leaf is two, the other is at most eight. If both are two, the literal transpositions reconstruct as observed initially.

## 5. Scalar-pencil refinement

If the full resolvent difference is T=D/p for a common monic quadratic p, use the established [scalar double-conjugator saturation lemma](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2. For an active matched deletion it gives skew rank at most four, and if equal to four the entire zero-at-v subspace K_v of K lies in N. This lemma requires rank-four D, the common scalar quadratic and actual deck equality; no assertion that D² is scalar is used.

At a mixed omission v, all L sites change. If both leaves have size at least four, all eight or more have unique responses. Skew rank four is forced, but the support union of K_v includes all L sites (since L is supported away from v) and at least one R site (the nonzero line in R vanishing at this v). That exceeds the eight-site bound at skew rank four. Similarly, if one leaf is two and the other at least six, the latter's unique responses force skew rank four, and K_v includes all L sites (at least eight) plus an R site, again impossible. Thus only leaf size patterns (2,2),(2,4),(4,2) can occur in a scalar branch, and (2,2) already reconstructs. This is a support reduction, not closure of the (2,4) scalar pattern.

## 6. Audit and source limits

The mixed-omission argument counts only genuinely changed sites of unique full response, even when the other leaf has two sites. Rank saturation at six uses the unseen original eigenvector, whose nonzero component on the omitted shore is supported on at least two surviving vertices because it is perpendicular to ones and vanishes at the deletion. The quarter-turn compression is invoked only after the twelve-site equality forces actual four-cycles. The two-visible-root separation uses both independent mixed projections, and disjoint root sets follow from injectivity onto R for the four simple roots; the actual leaf vectors enter the invariant planes only after subtracting the R component using orthogonality. The scalar-row signed restriction follows by summing rational points and uses the exact response identity, not merely degree balance. The m=6 saturation does not assume all full graph eigenvalues simple, only the already-proved four simple invisible roots. Exterior size and adjacency remain arbitrary.

Attribution: underlying [Stanić rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), previous [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) with retained argument inaccessible, earlier ordinary-deck and root bounds cited in the linked proofs. Renewed primary-source comparison Dec 29 includes [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579), [Zhu–Yue 2609.36895](https://arxiv.org/abs/2609.36895), and [Wang–Wen–Guo 2408.02488](https://arxiv.org/abs/2408.02488); they concern walk equivalence or rooted generalized cospectrality, not this exact ordinary-deck support theorem. No accepted general resolution or identical argument located in the bounded review. No priority guarantee or independent review; both cores remain open. Keep on research.
