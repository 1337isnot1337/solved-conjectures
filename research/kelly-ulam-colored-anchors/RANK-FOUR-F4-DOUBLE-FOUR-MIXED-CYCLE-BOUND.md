# Double-four F4 mixed cycle saturation and coupling bound

30 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining corank-four/rank-four discrepancy F4 cores 6e and 5f where both pure leaves have four sites, every mixed omission with at most one unseen simple invisible root has exactly two actual four-cycles on the eight leaf sites and an involution elsewhere. At such mixed omissions both leaves have two adjacent full degrees. If both mixed row types have such an omission, the midpoint coupling between leaves must vanish. Furthermore in every remaining double-four branch, the integer signed cross-leaf coupling has magnitude at most one, including the exceptional 6e case where both mixed types see only two invisible roots. These conclusions are uniform in graph order and exterior. This is not full closure; self-audited, independent review and priority remain unverified.

## 1. Mixed omission bounds and unseen support

Use the [leaf four-site bound](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md). The invisible space has disjoint-support shores L=span(f,g), R=span(l,k), midpoint F preserves them, and

    D=A'-A=f odot l+g odot k.

The pure f and g leaves each have four sites with two positive and two negative signs. Let S their eight-site union. Every site in S has a unique full walk response (a difference e_i-e_j cannot belong to K with a nonzero component supported on an entire four-site leaf). At a mixed omission v of type l+k or l-k the aligned resolvent difference already has nonzero leading adjacency coefficient at every site of S. The rational paired-point argument forces all eight sites into actual non-involutory cycles of any card permutation U. See [leaf-pair support reduction](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), section 1.

Factor U=qB, with q the reflection negating L, B commuting with the old card and fixing its walk space. Let b(v) count unseen simple full invisible roots. The cross block is invertible, so each invisible eigenspace projects injectively into each shore, a doubled eigenspace is seen at v, and at least two distinct roots are visible. Consequently b(v)<=2, and the established apex bound gives

    rank(B-B^T)<=2 b(v),
    rank(U-U^T)<=4+2 b(v).

For b(v)<=1, if rank(B-B^T)=2, its range is the entire two-dimensional invisible card eigenspace of the unique unseen simple root. It contains a nonzero original invisible eigenvector phi with phi_v=0, restricted to the survivors. Both L and R components of phi are nonzero. Furthermore the R component has at least three nonzero sites: in 6e vanishing on one mixed type leaves the other three types nonzero; in 5f it leaves the other mixed type and pure k, the latter a nonempty even-size support because l and k are both balanced. These three or more R sites all survive deletion.

## 2. Skew rank six is impossible when b(v)<=1

The eight changed sites force skew rank U at least four, since a non-involutory cycle of length ell contributes 2 floor((ell-1)/2) to real skew rank and at most twice this rank in sites. Suppose rank U's skew part is six. Equality in

    U-U^T=(q-I)B-B^T(q-I)+(B-B^T)

forces b(v)=1, rank(B-B^T)=2, and the skew range N of U to contain both L and the full skew range of B. Thus it contains phi and also phi_R=phi minus its L projection. The union of non-involutory cycles contains all eight S sites and at least three R sites of phi_R, hence at least eleven sites. Its maximum at rank six is twelve.

If there are twelve sites, the cycles are precisely three four-cycles. If there are eleven, they must be two four-cycles and one three-cycle: the possible three rank-two cycles have lengths 3 or 4, whereas a rank-four cycle plus a rank-two one covers at most ten sites, and a rank-six cycle at most eight.

In the eleven-site case all cycle sites are exactly S plus the three nonzero R sites of phi_R. The sum of the entries of any vector in N is zero on every actual cycle, since N is the range of U-U^T. In particular each of f,g has an even number of nonzero entries on the three-cycle (its own signs sum to zero there). The three-cycle cannot then have three leaf sites, or one. If it has two leaf sites it has just one R site, which is a nonzero entry of phi_R; the cycle sum of phi_R cannot vanish. Hence the three-cycle lies entirely on those three R sites. The eight leaf sites occupy precisely the two four-cycles.

In both cases, let M=(U+U^T)/2 and J=(U-U^T)/2 restricted to N. The skew matrix J is invertible on N. In the twelve-site case M=0 on N; in the eleven-site case it is zero on the two four-cycle skew planes and -I/2 on the three-cycle skew plane. Since L is contained in the two four-cycle planes in the latter case, the reflection q preserves N and commutes with M on N in either case. Therefore on the orthogonal splitting N=L+T, dim T=4,

    B-B^T=qJ+Jq
          =diag(-2 J_LL, 2 J_TT).

Here q and U preserve N and its perpendicular complement, so their product B does as well. The compression J_TT has kernel dimension at most two: J maps its kernel injectively into L. Hence rank(J_TT)>=2. The full skew rank of B equals two, forcing J_LL=0 and the whole skew range of B to lie in T. This contradicts that range containing phi with nonzero L projection. Thus skew rank six cannot occur.

## 3. Exact double quarter-turn structure

It follows rank(U-U^T)=4; all eight changed sites fill its maximum cycle union, so there are two actual four-cycles, precisely on S, and an involution outside S. Both q and U preserve the coordinate spaces on S and on its complement. On the complement q is identity and U is symmetric, hence B has zero skew there. If rank(B-B^T)=2 its range would contain phi with nonzero R projection, impossible for a vector supported entirely on S. Thus B is symmetric.

Rank saturation in the two rank-two terms involving q-I now puts L inside N; on N, U is a quarter-turn and qU is symmetric. Consequently U maps L into N intersect L-perpendicular. Write C for its restriction to S. Opposite entries of any vector in N on a four-cycle are negatives. Since f and g are disjoint-support sign vectors, opposite sites of each cycle belong to the same leaf and have opposite signs. Thus either the two cycles are pure (each entirely on its own leaf), or both alternate between the leaves. The rotated images C f,C g are signed balanced four-site vectors, on separate leaves and perpendicular to the original signed direction on each respective support.

These conclusions also hold at any R omission whose resolvent discrepancy changes all eight S sites and for which b(v)=0, directly from the rank-four budget and saturation. In that case no unseen support argument is needed.

## 4. Full degree constraints at mixed omissions

Let d be the full degree vector restricted to S, and put sigma_f=l_v and sigma_g=k_v at a mixed omission (both ±1). Define s=sigma_f f+sigma_g g on S. The old omitted incidence on S is (ones-s)/2; the new incidence is its complement. The exact card degree relation is

    (C-I)d=-(Cs+s)/2.

Since f,g in the skew range satisfy C²=-I, it follows

    d = (Cs)/2 + a vector constant on each four-cycle.

In the pure-cycle pattern, each leaf thus has exactly two adjacent integer degrees, both attained by one positive and one negative original leaf site (rotated signed directions perpendicular the original signs).

In the alternating pattern each cycle has one positive and one negative f site and likewise g, and Cs has opposite signs on opposite positions. Each cycle therefore contributes to each leaf one site of a lower and one of a higher adjacent degree. The constants on the two cycles must be equal. Indeed the full ordinary-deck degree-class identity D I_d=0 gives f^T I_d=g^T I_d=0 at every degree level, since opposite-shore rows span the dual evaluations of both leaves. If the constants differed, the unique smallest degree on each leaf would occur at only one site of that leaf (one cycle contributes its two distinct levels), violating its separate signed degree balance. Thus all eight sites have the same two adjacent degree levels in the alternating pattern.

Define fixed balanced sign vectors on the respective leaves by

    z_f=2(d_f-mean(d_f) ones_f),  z_g=2(d_g-mean(d_g) ones_g).

These do not depend on the mixed omission. In a pure pattern C f=sigma_f z_f and C g=sigma_g z_g. In an alternating pattern C f=sigma_f z_g and C g=sigma_g z_f, by the degree equation and equal constants just proven.

## 5. Coupling restrictions

Let H=A[S,S], unchanged between the parents. Because C is the restriction of a true card permutation preserving S, C commutes with H. The midpoint leaf block and absence of an internal discrepancy give

    H f=a f+m g,   H g=m f+c g,

with integer a,c,m and m in {-2,-1,0,1,2}; in particular |m|<=2 follows from any signed sum of a binary row against the other four-site leaf. When |m|=2 the binary cross block attains the extreme signed sums on every row and equals (ones ones^T+sign(m) f g^T)/2 in the appropriate leaf bases. It and its transpose annihilate every balanced vector perpendicular to the respective signed leaf vector. However C commutes with H, so H(Cf)=a Cf+m Cg and H(Cg)=m Cf+c Cg. Since Cf,Cg are on distinct leaf supports, perpendicular to their old leaf directions and balanced, the cross coupling m must vanish if that extreme block applies, a contradiction. Thus |m|<=1 whenever the double quarter-turn structure occurs.

At a mixed omission with b(v)<=1, the full degree directions allow a further necessary condition, even if the cycle pattern varies with v. In the pure pattern H z_f=a z_f+m sigma_f sigma_g z_g, and in the alternating pattern H z_f=c z_f+m sigma_f sigma_g z_g, obtained by commuting H with C and using the fixed degree directions. In both cases the g-support projection of H z_f is exactly m sigma_f sigma_g z_g. If one qualifying mixed plus type and one qualifying mixed minus type occur, this is the same fixed vector H z_f projected onto the same g support, but with opposite sign of sigma_f sigma_g. Since z_g nonzero, m=0. Therefore a nonzero midpoint leaf coupling forces at least one of the mixed types to have b(v)=2.

## 6. Exceptional both-high mixed case

In 5f both mixed types cannot have b(v)=2: the [two-root separation](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), section 3, would make their projected omitted directions u_+,u_- orthogonal, requiring ||l||²=||k||², whereas pure k is nonempty and pure l absent. Thus at least one qualifying mixed type exists and |m|<=1 from section 5.

In 6e suppose both mixed types have b(v)=2. The same two-root separation gives four simple invisible roots and orthogonal invariant planes V_+,V_-, with disjoint root pairs and each containing u_± and f±g. Hence these planes are exactly span(u_±,f±g) and their R directions form an orthogonal basis of R. It follows also that ||l||²=||k||² and that a=c: the midpoint L block preserves each line f±g because the full invariant planes do, and the two leaves have equal norms.

At a pure l or pure k omission, its projected R direction has nonzero component along both u_+,u_-: the inverse Gram inner products are nonzero as in the [unequal-leaf quarter-turn theorem](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md), section 4. Since u_± see both roots in their own plane, all four roots are seen by this pure omission, giving b(v)=0.

On each invariant plane the two-dimensional resolvent difference equals the restriction of D divided by that plane's monic quadratic characteristic polynomial p_±. This follows directly from the two-by-two resolvent formula and conjugacy by reflection of the L line. The two root sets are disjoint, so p_+ and p_- are distinct. For pure l v, the full discrepancy row is

    T e_v = (l_v/2) [(f+g)/p_+ + (f-g)/p_-].

Both coefficient functions on f,g are nonzero, since the p's distinct and monic. A pure k omission analogously has the minus sign between the terms, and also changes both complete leaves. Thus every pure l/k omission here has b(v)=0 and eight changed sites. The section 3 rank-four double quarter-turn structure holds and section 5 extreme-cross-block contradiction gives |m|<=1 also in this exceptional both-high mixed case. This proves the uniform coupling bound for all double-four branches, though the mixed degree constraint itself is asserted only at mixed omissions with b<=1.

## 7. Audit and status

The rank-six exclusion uses actual cycle lengths, not a compressed permutation. The eleven-site case retains the separate signed cycle sums of each leaf and of the unseen eigenvector's R projection; this rules out a triangle mixing leaf and R sites. Commuting q with the symmetric rotation part is justified separately for both cycle patterns, and the compression rank uses invertibility only on the skew range. At rank four the unseen eigenspace argument forces B symmetric even when one root is unseen, before saturation places L in N. The degree equation uses complementary old/new incidence at both mixed leaves and does not assume a single degree on either leaf. Its alternating-pattern constants use the proven full signed degree balance. The fixed-degree cross coupling comparison is valid even if different mixed row types have different pure/alternating cycle patterns. The exceptional both-high case invokes the exact two-root invariant planes; all roots seen at pure omissions and nonzero resolvent coefficients were checked rather than inferred from the leading adjacency at both leaves.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited (retained proof unavailable). Renewed prior-art search reconfirmed [Oliveira–Thatte arXiv:1301.4121](https://arxiv.org/abs/1301.4121) and [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct-walk proposal; Rutz full proof still inaccessible, and no validation or priority conclusion follows. No exact earlier mixed-cycle saturation theorem located in bounded search. The scope is arbitrary graph order/exterior for just the double-four F4 cores; neither their nonscalar remainder nor general Kelly–Ulam is solved. Retain on research pending independent review.
