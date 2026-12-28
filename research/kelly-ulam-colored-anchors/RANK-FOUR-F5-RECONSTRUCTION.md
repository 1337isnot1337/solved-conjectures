# Exclusion of the full maximal F5 discrepancy by a one-vertex spectral dimension obstruction

28 December 2026. Restricted theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643): two finite simple graphs with a matched ordinary vertex-deleted deck, full ordinary walk corank four, and rank-four aligned adjacency difference cannot have Stanić's full maximal signed projective F5 core. Arbitrary nonempty signed blowup classes and arbitrary unchanged exterior are allowed. The argument closes all remaining four-site leaf branches of the preceding F5 reductions. This is a self-audited restricted result, not a resolution of general corank four or Kelly–Ulam. No independent review, formal verification, or priority claim.

## 1. Prior reductions and notation

The [pencil reduction](RANK-FOUR-F4-F5-PENCILS.md), [decoupling](RANK-FOUR-F5-DECOUPLING.md), [active-core bound](RANK-FOUR-F5-ACTIVE-CORE-BOUND.md), and [two-site leaf exclusion](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md) leave exactly the following possibility. The aligned A,A' have common invisible space K of dimension four, spanned by perpendicular signed columns f,h,k,g with row types

    g,k,h-k,h-g,h,h+g,h+k,f.

Write X=supp f, Z=supp g, J=supp k. These are pairwise disjoint four-site sets. Write H=|supp h|, either six or eight. There are two pure g sites and two pure k sites, on which h vanishes, and four mixed singleton sites S, two in each of Z,J. The difference and resolvent difference are

    D=f odot h+k odot g,
    T=f odot h/p+k odot g/q, p!=q,

where odot denotes the symmetric dyad and p,q are monic quadratics, each with two distinct real roots, with at most one shared root. The two perpendicular coordinate planes P=span(f,h), Q=span(k,g) are invariant in both graphs. In A their complete action is

    A f=r_f f-2h, A h=r_h h-(H/2)f,
    A g=r_g g-2k, A k=r_k k-2g,

and in A' every off-diagonal coupling has the opposite sign. Their characteristic polynomials are p=(z-r_f)(z-r_h)-H and q=(z-r_g)(z-r_k)-4.

By [arm synchronization](RANK-FOUR-F5-ARM-SYNCHRONIZATION.md), each of X,Z,J has one of each sign at two adjacent full degree levels. Let u_f,u_g,u_k be their degree contrasts, -1 lower, +1 higher, zero off the support. In particular u_f perpendicular K. At each omission v in h±k, an actual old-to-new card permutation U_v acts on X union Z by either a pure four-cycle on each support or two mixed four-cycles exchanging the supports; elsewhere it is involutory. At each v in h±g, replace Z by J and interchange g,k. Within an arm the pure/mixed status is the same at both omissions. The opposite matching on each support pairs opposite signs at different degrees. The existing proof also gives the following identities:

* In a mixed k arm, U_v g=k_v u_f, U_v f=h_v u_g.
* In a pure k arm, U_v f=h_v u_f and U_v g=k_v u_g. Indeed on each pure support the full degree relation d_{Ui}=d_i+(s_i+s_{Ui})/2, with s_i=h_v f_i or k_v g_i, forces the unique direction: the upper site of changed sign + must map to the upper site of changed sign -, since mapping to + would increase its degree beyond the two available degrees. Together with the forced opposite matching this sends the two old changed signs + to the higher pair and the two signs - to the lower pair.
* In either case U_v² negates f,g while preserving their supports individually, and U_v^T=-U_v on the two four-cycle skew planes. For the other arm the corresponding statements use k instead of g.
* If both arms are mixed, r_g=r_k. If the k arm is mixed and the g arm pure, r_g=r_f (and symmetrically in the other order). These are the induced four-site degree-contrast eigenline conclusions of arm synchronization, not assumptions about exterior degrees.

The earlier reductions include the repeated-response branch |supp f|=2, now excluded. All identities below are applied only at actual matched cards.

## 2. A general spectral dimension lemma for an added vertex

Let b be any real column perpendicular to K, and let E,E' be the symmetric extensions of A,A' on V union {o} with common o-column b and diagonal zero. We only use this lemma when b has been proved binary, so they are simple graph adjacencies. Lift old vectors by zero at o. K remains invariant and orthogonal to extended ones. On its extended orthogonal complement E and E' coincide because their difference is the old D extended by zero.

For any real eigenvalue theta, let the invisible theta-eigenspace of E consist of its theta-eigenvectors orthogonal to extended ones. Its intersection with the hyperplane x_o=0 is exactly the lifted invisible theta-eigenspace of A: restriction of an invisible theta-eigenvector with x_o=0 gives an invisible eigenvector of A, and every such eigenvector lies in K, is perpendicular to b, and hence lifts. Therefore its dimension is at most the old invisible multiplicity at theta plus one. This bound requires no simplicity of the full adjacency spectrum or of the extended main spectrum. The same assertion holds for E'.

More specifically, suppose an added two-dimensional invisible plane Q_new perpendicular to K has q as characteristic polynomial in both extensions, and put Q_tot=Q+Q_new. The invisible spectral space at the roots of p, orthogonal to Q_tot, has dimension at most four. At each p-only root the old invisible multiplicity is one, giving at most two; at a shared p,q root it is two, giving at most three, of which two directions belong to Q_tot. This space is the same for E and E': it is the direct sum of P and the invisible eigenspaces at those roots within the extended K-perpendicular space orthogonal to Q_new, where the two matrices coincide. Interchanging p,P with q,Q gives the analogous fact for an added p-plane P_new and P_tot. All these dimension statements refer only to invisible eigenspaces.

## 3. The both-mixed branch is impossible

Use [the common vertex extension](RANK-FOUR-F5-COMMON-VERTEX-EXTENSION.md), sections 1–4 and the first paragraph of section 5. In the both-mixed branch it constructs a signed three-site vector c perpendicular to K, with support C outside X,Z,J, and a common binary column b perpendicular to K. With t=c+e_o and T_0=C union {o}, the extensions E,E' have a second invisible q-plane Q_new=span(u_f,t), perpendicular to the old K. At each v in S there is a genuine extension isomorphism P_v:E→E', swapping o,v and using U_v elsewhere. In the k arm,

    P_v g=k_v u_f, P_v k=k_v t,
    P_v u_f=-k_v g, P_v t=k_v k,

with the analogous equations for the g arm. Thus each P_v maps Q_tot=Q+Q_new onto itself.

Let M_p be the common invisible p-spectral space perpendicular to Q_tot from section 2; its dimension is at most four. It contains f,h. As P_v conjugates E to E', fixes extended ones as a permutation, and preserves Q_tot, it sends M_p to itself. At a k-arm omission it sends f to h_v u_g. At a g-arm omission it sends f to h_v u_k. Hence u_g,u_k also belong to M_p.

Take v in the k arm and w in the g arm. The automorphism B=P_v^{-1}P_w of E preserves M_p; it maps X to T_0, because P_w sends X to J and P_v exchanges J and T_0. (The latter exchange follows from P_v k=k_v t and P_v t=k_v k.) The four signed columns

    f, u_g, u_k, Bf

are therefore independent, with disjoint four-site supports X,Z,J,T_0. They belong to M_p and exhaust its maximum dimension. But h also belongs to M_p. Its restriction to Z is nonzero on the two mixed g sites and zero on the two pure g sites. It cannot be proportional to u_g on Z, since u_g is nonzero at all four sites. This contradicts the asserted basis of M_p. The argument includes the possible shared spectral root by the precise dimension lemma; it does not require the previously derived extension automorphism group order.

## 4. One pure and one mixed arm are impossible

By exchanging k,g suppose the k arm is mixed and the g arm pure. Take a k-arm omission v. The identity A g=r_g g-2k restricts without a row deletion term since g_v=0. Applying U_v g=k_v u_f gives

    A' u_f=r_g u_f-2c,  c=k_v U_v k_{-v},

where c_v=0. The full identity at v holds because the new row at v on X is (1+h_v f)/2, and u_f is perpendicular to f and the constant vector there. Here c has exactly three nonzero entries because k has four and k_v!=0.

Now take a g-arm omission w with the pure restriction. Using A f=r_f f-2h and f_w=0, together with U_w f=h_w u_f, gives instead

    A' u_f=r_f u_f-2d,  d=h_w U_w h_{-w},

where d_w=0; the same full row check holds at w. The support size of d is H-1, at least five. Arm synchronization forces r_g=r_f in this mixed/pure situation. The two full vector identities would therefore give c=d, impossible by their distinct support sizes. This excludes either asymmetric pure/mixed choice without an extension or any assumption on the collars.

## 5. The both-pure branch yields the complementary extension

Suppose both arms are pure. At each of the four v in S, U_v f=h_v u_f. As in section 4 the full identity

    A' u_f=r_f u_f-2c,  c=h_v U_v h_{-v}

holds (c_v=0). Thus c is the same for all four omissions. It is perpendicular to K since u_f is, its support is disjoint from X, its squared norm is H-1, and its sum is -1 because h is balanced. In particular D c=D u_f=0.

For every v, U_v^T h_{-v}=U_v h_{-v}. To check this exactly, in the k arm the two mixed g sites are opposite in the pure Z four-cycle and have equal h signs by arm synchronization. Thus the restriction of h to Z is fixed by U_v². It is zero on X and on every other changed site except this opposite pair. On the complementary survivor set U_v is involutory. The g arm is identical with k,g exchanged. Consequently U_v² h_{-v}=h_{-v} and the claimed transpose equality holds.

Define

    b=r_h c-(H/2)u_f-A c.

For the old row a_v at v restricted to survivors, A_v h_{-v}=r_h h_{-v}-(H/2)f-h_v a_v. Applying the actual card permutation and multiplying by h_v gives

    A'_v c_{-v}=r_h c_{-v}-(H/2)u_f-U_v a_v.

Using c_v=0 and A' c=A c proves b_{-v}=U_v a_v. On reversing the isomorphism, use A'_v h_{-v}=r_h h_{-v}+(H/2)f-h_v a'_v, U_v^T h_{-v}=U_v h_{-v}, and U_v^T f=-h_v u_f. This gives b_{-v}=U_v^T a'_v as well. Hence b is binary everywhere (there are distinct omissions) and perpendicular to K by its defining formula.

Adjoin o with common neighborhood b in both graphs. Again P_v swapping v,o and using U_v elsewhere is a full isomorphism E→E'. On survivors and former v edges use the card and b equations. On former o edges, U_v b_{-v}=U_v² a_v=a'_v, since the square negates f and the other signed changed-support column while preserving the supports, so complements exactly the two checkerboard rows; on the collar the square is identity and the old/new row unchanged. The edge vo is fixed.

Let t=c+e_o. Since c^T A c=h_{-v}^T A_v h_{-v}=(H-2)r_h (use the old full invariant equation and subtract the incident quadratic contribution 2h_v(Ah)_v=2r_h), we have b·c=r_h. Also b·u_f=-2: the old checkerboard row on X is (1-h_v f)/2, and U_v transforms it into (1-u_f)/2, the lower-pair indicator; alternatively insert A u_f=r_f u_f-2c in the defining formula for b. Therefore in both extensions

    E u_f=r_f u_f-2t, E t=r_h t-(H/2)u_f.

The two columns u_f,t are balanced, perpendicular, of squared norms four and H respectively, and perpendicular to old K. They form an added invisible plane P_new with characteristic polynomial p.

For every v, the full permutation P_v maps f to h_v u_f and h to h_v t, and maps u_f to -h_v f and t to h_v h. The first pair follows from the earlier identities and v mapped to o. For the second pair use U_v² f=-f and U_v² h_{-v}=h_{-v}, plus the swap of v,o. Thus P_tot=P+P_new is preserved by every P_v.

## 6. The both-pure branch violates the q-space dimension bound

By section 2, the common invisible q-spectral space M_q perpendicular to P_tot has dimension at most four. It contains g,k. Every P_v transports M_q to itself. At a k-arm omission v the pure Z cycle sends g to k_v u_g; at a g-arm omission w the pure J cycle sends k to g_w u_k. Thus u_g,u_k are also in M_q. The four independent vectors g,u_g,k,u_k (on two disjoint supports, with independent sign and degree-contrast columns on each) must span M_q.

All four of them vanish at o. But for a k-arm omission v, P_v k lies in M_q and has o-coordinate k_v!=0, since P_v swaps v and o and k is nonzero at that omitted mixed k site. This is impossible. Equivalently, the four independent columns vanishing at o already violate the exact identification of the zero-at-o invisible spectral space with the original q-plane. This contradiction closes the final residual F5 case.

## 7. Scope, attribution and audit

Combining sections 3,4,6 with the previous F5 scalar, mixed-pencil and repeated-leaf exclusions gives full exclusion of a rank-four aligned discrepancy of maximal signed F5 type in ordinary walk corank four, with no bound on graph order or unchanged collar size. The proof uses no independent separation of distinct rational response sums, no assumption of simple *full* adjacency spectrum, and no matching of cards after an unsafe leaf realignment. The dimension count is on actual invisible eigenvectors of real symmetric extensions, with exact zero-coordinate restriction; it permits a shared p,q root. The common spectral spaces are justified by equality of the extensions on old K-perpendicular and the invariant old planes, not by claiming arbitrary isospectral graphs share eigenvectors. All transported columns use actual card or full extension permutations. Binary neighborhoods are derived from the incident rows before the extension is treated as a graph. For both mixed only the old common extension construction is required, not its automorphism-group classification. For both pure the transpose identity depends on equal h signs at opposite mixed sites, already proved in arm synchronization. Both cases use the full row check at omitted sites for the transported f/g identity.

Stanić's [accepted manuscript](https://amc-journal.eu/index.php/amc/article/download/3666/2272), Theorem 4.3 and Figure 1 (DOI 10.26493/1855-3974.3666.43a), supplies the signed-core classification. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records earlier spectral-frame and audit-sensitive low-corank efforts; its retained full proof remains unavailable. Fresh Dec 28 searches also found Farrugia [arXiv:2612.33579](https://arxiv.org/abs/2612.33579) and Zhu–Yue [arXiv:2609.36895](https://arxiv.org/abs/2609.36895) on walk-matrix equivalence at corank two, not this ordinary-deck theorem, and the general conjecture continues to be open in the current research records. There is no claim of exhaustive priority, independent review or formal verification. Remaining smaller/proper signed cores, disconnected discrepancies, rank-two corank-four branch, and universal reconstruction remain open. Keep on research pending consolidated review and repository publication procedure.
