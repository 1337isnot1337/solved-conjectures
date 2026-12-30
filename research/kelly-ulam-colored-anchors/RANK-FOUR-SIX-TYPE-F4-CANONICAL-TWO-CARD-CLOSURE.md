# Two nonfull omissions close the entire proper six-type core 6g

30 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the full-rank discrepancy at common all-ones walk corank four, the proper connected signed core 6g (F4:013467 in the [signed-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md)) is impossible for nonisomorphic ordinary-deck mates. The remaining canonical core from the [joint exterior-mate reduction](RANK-FOUR-SIX-TYPE-F4-JOINT-EXTERIOR-MATE-REDUCTION.md) forces opposite six-cycle actions at two omissions. Each maps the same original unseen quadratic plane to card-invisible vectors. The sums of the two images are negatives of the original vectors, so their separate missing-coordinate residuals must vanish. One resulting full invisible vector has nonzero exterior support, contradicting the full-rank core hypothesis. **This closes the whole 6g branch, not the full corank-four theorem or general reconstruction.** The argument is uniform in exterior size and attachments. Self-audited only, no independent review/formal verification or priority claim.

## 1. Canonical core and invisible planes

Use [the scalar closure](RANK-FOUR-SIX-TYPE-F4-BIPARTITE-SCALAR-CLOSURE.md), [nonscalar shore bound](RANK-FOUR-SIX-TYPE-F4-NONSCALAR-SHORE-BOUND.md), [split eight-shore closure](RANK-FOUR-SIX-TYPE-F4-SPLIT-EIGHT-SHORE-CLOSURE.md), [coupled eight-shore closure](RANK-FOUR-SIX-TYPE-F4-COUPLED-EIGHT-SHORE-CLOSURE.md), and the joint exterior-mate reduction. The only surviving nonscalar case is equivalent under complementation, shore exchange and relabeling to the following signed twelve-site core with arbitrary exterior.

Label each shore in the order (a+,a−,b+,b−,c+,c−), locally numbered 0 through 5. Write L_i,R_i for their full vertices. Their unchanged induced adjacency matrices H_L,H_R have edge lists

    L: 05,14,23
    R: 01,02,04,13,15,24,25,34,35.

The old cross block C has rows

    011000
    100100
    000110
    001001
    100001
    010010.

Let A,A' be the old and new full adjacencies after common walk alignment, and K their common invisible space (orthogonal complement of span of all all-ones walk vectors). Here dim K=4, D=A'-A has rank four, and K=im D is the direct sum of the two signed invisible shore planes. It is supported entirely on the twelve displayed vertices. The signed discrepancy is D_cross=X B X^T, where X has rows (1,0),(-1,0),(0,1),(0,-1),(-1,-1),(1,1) and B=[[1,-1],[0,1]].

Define full vectors u,w on L and s,t on R, zero off their indicated shores, by

    u=(-1,1,2,-2,-1,1),       w=(1,-1,0,0,-1,1),
    s=(0,0,1,-1,-1,1),       t=(2,-2,-1,1,-1,1).

Their squared norms are 12,4,4,12 respectively, and within each shore they are orthogonal. Direct integer substitution gives the symmetric dyad decomposition D=(u odot s+w odot t)/2, where x odot y=x y^T+y x^T. The full action on the invisible space (exterior coefficients vanish) is

    A u=-u-3s,       A s=-u,
    A w=w-t,         A t=-2t-3w.

Indeed H_L u=-u, H_L w=w, H_R s=0, H_R t=-2t, and C, C^T send the four vectors across as displayed. Thus the orthogonal planes V=span(u,s) and W=span(w,t) are invariant, with respective characteristic polynomials Z²+Z−3 and Z²+Z−5. Both are irreducible, coprime and have two distinct real roots. For either v=L_2 or L_3 the projection of e_v onto K is a nonzero multiple of u. Hence the visible invisible-space pencil is V of dimension two, and W is the unseen plane. All w,s,t vanish at either omitted coordinate. The four changed target sites at either such omission are precisely R_2,R_3,R_4,R_5 (support of s). The other four source omissions L_0,L_1,L_4,L_5 are full support by the canonical profile reduction.

## 2. Complementary conjugators and the only possible nonfull cycle

Fix v=L_2 or L_3. Denote its old card by A_v and let U be an actual permutation conjugating that card to its paired new card (column convention: Ue_i=e_(U i)). The actual U exists because the ordinary decks agree. Write Q_x for reflection negating the line x, Q_R=Q_s Q_t for the right shore reflection. On the card we have two regular rational orthogonal conjugators, both fixing ones,

    q_1=Q_R=Q_s Q_t,      q_2=Q_s Q_w.

They are valid because Q_R conjugates the full parents, and q_2=q_1 Q_W where Q_W=Q_w Q_t commutes with A. These transformations fix the omitted coordinate. Put B_i=q_i U; each is orthogonal, commutes with the old card A_v and fixes its all-ones walk space.

Apply the complementary-residual argument proved for the [split eight-shore branch](RANK-FOUR-SIX-TYPE-F4-SPLIT-EIGHT-SHORE-CLOSURE.md), which only uses the split distinct visible and unseen quadratic factors at this step. At visible roots, the invisible card eigenspace has dimension at most one. At either simple unseen root, it has dimension at most two; Q_W negates the one surviving original unseen eigenvector. Thus B_2=Q_W B_1 switches determinant on each such two-dimensional eigenspace. Their total skew rank is at most four. Each B_i is rational; a nonzero skew rank of two would give a rational invariant range with trace 2 lambda for one irrational unseen root lambda. Consequently each skew rank is zero or four, at least one B_i is symmetric, and any rank-four residual skew range contains the entire original unseen plane W.

The permutation rank expansion for either symmetric q_i is

    U-U^T=(q_i-I)B_i-B_i^T(q_i-I)+(B_i-B_i^T).

With a symmetric residual its rank is at most four; at equality the actual skew range N=im(U-U^T) contains im(q_i-I). The scalar changed rational row and the signed cycle-sum argument from the earlier shore bounds force all four sites of support(s) into one actual permutation cycle C_v: every nonempty restriction of that signed row to an actual cycle lies in R, and vanishing on the unchanged type forces that restriction to be the whole signed line. Thus rank(skew U) is two or four. A permutation cycle of odd length l has skew rank l−1; one of even length l has rank l−2. In particular rank two gives an exact four-cycle on support(s); rank four permits a single five- or six-cycle, or two cycles of lengths three or four, subject to the sites of support(s) lying together.

We now use the canonical unchanged local graphs, rather than a degree hypothesis on the unknown exterior.

### 2a. B_1 cannot be symmetric on an exact four-cycle of support(s)

On the four indicated target sites the induced graph H_R is K_(2,2), whose two parts are precisely the type pairs (R_2,R_3) and (R_4,R_5). If C_v is exactly this four-cycle, its permutation restricts to an automorphism of that unchanged graph, hence alternates the two parts. On its two-dimensional skew plane N_C, the two independent within-pair difference vectors are the quarter-turn directions; s and t_C (the restriction of t to those four coordinates) are orthogonal and both lie in N_C, each of squared norm four.

The compression of q_1=Q_R to these four coordinates is

    H_C=I-2 ss^T/4-2 t_C t_C^T/12.

On N_C its eigenvalues are −1 and 1/3. Since U preserves the four coordinates, the compression of B_1=q_1 U is H_C U_C. On N_C write J=U_C|N_C, J^T=−J, J²=−I. For a real symmetric two-by-two matrix H the identity HJ+JH=(trace H)J follows by entries. Thus the skew difference of this compression on N_C is (−2/3)J, nonzero. This contradicts symmetry of B_1 without any assumption that q_1 preserves the full coordinate block.

If rank(skew U)=2 and B_2 is symmetric, outside the four-cycle U is involutory and q_2 there is Q_w. Symmetry of Q_w U outside implies U commutes with Q_w there, hence Uw=±w. Since q_1 fixes w, B_1 w=±w, and its skew range is perpendicular to w. A nonzero residual skew range would contain an unseen eigenvector with nonzero w component, impossible. Therefore B_1 is symmetric in this case also. The preceding compression contradiction then excludes rank two entirely.

### 2b. B_2 cannot be symmetric at rank four

If B_2 is symmetric and rank(skew U)=4, saturation puts s,w in N. Their disjoint four-site supports occupy eight sites. The maximum non-involutory support at skew rank four is eight, attained only by two exact four-cycles. Since one contains all of support(s), the other is exactly support(w) and w lies in its quarter-turn plane. The unchanged old/new source-induced graph on that latter four-site block is the two disjoint matching edges 05 and 14. The actual four-cycle restricted there commutes with this matching (both compared cards have this same block). A four-cycle automorphism of a perfect matching on four sites makes its matching the opposite pairs: its adjacency is U_C² on that block. This can also be seen from the unique invariant perfect matching under cyclic rotation. Hence H_L w=−w on the four sites, because U_C²=−I on the quarter-turn plane. This contradicts the exact H_L w=w from section 1. No such symmetric B_2 is possible.

### 2c. Both nonfull omissions must use a six-cycle on all of R

At rank four B_1 must therefore be symmetric, and saturation puts the entire R plane span(s,t) in N. It has six-site support. If C_v has length four, section 2a gives a contradiction. If it has length five, it is the sole non-involutory cycle at rank four; it cannot support R's six sites. If it has length at least seven, its skew rank exceeds four. Thus C_v has length six, is the only non-involutory cycle, and contains all six target sites. Its restriction P to R is a six-cycle commuting with H_R, and Q_R P is symmetric. Outside R the actual U is involutory. This reduces both nonfull deletions to the same local column transport law as the full-support deletions, despite their smaller rational changed support.

## 3. Full-support cards force the two different six-cycle actions

Write c_i for the old cross column of L_i into R (row i of C, transposed). They are the six distinct active binary columns. Use n_a,n_b,n_c as **column labels**, not multiplicities, for the neutral binary patterns (110000),(001100),(000011). They are encoded by 3,12,48 respectively when the first coordinate is the least significant bit. Every vertex outside the two shores has a neutral column. For a local action P set b=Q_R P, a symmetric involution on the binary alphabet. Transport by the actual outside permutation V gives c_(V i)=b(c_i). As in the previous count proofs, survivor column counts obey

    N_x-1_(x=c_v) = N_(b x)-1_(b x=c_v).

Here N_x is the full count for column x, including the six source vertices when active and the full exterior when neutral.

There are exactly four admissible local permutations commuting with H_R, with cycle type six or two triangles and Q_R P symmetric. The [standalone exact check](sixg-canonical-two-card-lift-check.js) tests all 6! permutations using the integer matrix 12Q_R, verifies both conditions entrywise, and yields the following table. A permutation is written as its six successive images; each subsequent entry is b(c_i).

| P | Cycle type | c_0 | c_1 | c_2 | c_3 | c_4 | c_5 |
|---|---|---|---|---|---|---|---|
| (2,5,4,1,0,3) | two 3 | n_c | c_1 | n_a | c_3 | n_b | c_5 |
| (3,4,1,2,5,0) | 6 | c_4 | n_b | c_2 | n_a | c_0 | n_c |
| (4,3,0,5,2,1) | two 3 | c_0 | n_c | c_2 | n_a | c_4 | n_b |
| (5,2,3,0,1,4) | 6 | n_b | c_5 | n_a | c_3 | n_c | c_1 |

A full-support source omission deletes one of L_0,L_1,L_4,L_5, so both L_2,L_3 survive. Every row of this table maps one of c_2,c_3 to n_a. The active column occurs exactly once, therefore the full multiplicity N_(n_a) equals one.

At omission L_2 the nonfull actual motion must be one of the two six-cycle rows by section 2c. The last row would map the omitted c_2 to n_a; the column-count equation would force N_(n_a)=0. This contradicts the full-support result. Thus it uses the second row, P_2=(3,4,1,2,5,0). Similarly at omission L_3 the second row would map the omitted c_3 to n_a and force zero, so it uses the last row P_3=(5,2,3,0,1,4).

The same table now shows N_(n_b)=N_(n_c)=1: at both omissions the active source columns mapping to these neutral columns survive. Denote the corresponding unique full exterior vertices E_b,E_c. They are distinct (different target-neutral binary columns) and are the very same vertices in both cards (these are full counts; neither omitted vertex is exterior). No knowledge of their exterior adjacencies or their source columns is needed.

## 4. The two unseen images cancel their missing-coordinate residuals

For v=L_i, i=2,3, let B^(i)=q_1 U^(i) be the symmetric residual of the actual permutation, extended only in the sense of viewing its survivor vectors as full vectors with zero at the omitted coordinate. Put

    W_i=B^(i) w,       T_i=B^(i) t.

Both vectors are perpendicular to the card ones vector because w,t vanish at v and are perpendicular to full ones, and B^(i) fixes card ones. Therefore their full zero-extended vectors are perpendicular to full ones. Since B^(i) commutes with A_v, the original unseen equations from section 1 give on the card

    A_v W_i=W_i-T_i,
    A_v T_i=-2T_i-3W_i.

There are exact identities in full coordinates for the sums of the images. First, T_i is supported on the unchanged six target sites, and equals Q_R P_i t there. The two vectors, directly from the two allowed actions, are

    T_2=(-1,1,2,1,-1,-2),
    T_3=(-1,1,-1,-2,2,1).

Their sum is −t.

For W_i, the right reflection q_1 fixes all outside coordinates, so this is simply the actual outside permutation applied to w. All four nonzero coordinates of w are at L_0,L_1,L_4,L_5, and all survive at either omission. The table of active/neutral column actions determines their four destinations uniquely in either card (active columns are distinct; the only neutral destinations needed here are the uniquely identified E_b,E_c). Explicitly, using coordinate vectors e_x,

    W_2=-e_(L_0)+e_(L_4)-e_(E_b)+e_(E_c),
    W_3= e_(L_1)-e_(L_5)+e_(E_b)-e_(E_c).

Thus W_2+W_3=−w, with exact cancellation of the two exterior coefficients. These identities do not depend on the unspecified permutation of other exterior sites.

Extend the two card equations to full coordinates. They may differ from the full equations only at the omitted vertex, so for some real scalars alpha_i,beta_i,

    A W_i-W_i+T_i=alpha_i e_(L_i),
    A T_i+2T_i+3W_i=beta_i e_(L_i).

Sum the first equations for i=2,3. The left hand side equals −Aw+w−t=0 by section 1. The right hand side has the two distinct single-coordinate supports L_2,L_3, so both alpha_i vanish. Sum the second equations; the left hand side equals −At−2t−3w=0, so both beta_i vanish as well.

It follows that span(W_2,T_2) is a full A-invariant subspace perpendicular to full ones. By symmetry, every such subspace belongs to the orthogonal complement of the full walk space K: for any z in that invariant span and k>=0, the pairing z^T A^k ones=(A^k z)^T ones is zero. In particular W_2 belongs to K. But W_2 has nonzero entries at the two exterior vertices E_b,E_c, and every vector in K=im D vanishes outside the twelve signed-core sites. Contradiction.

The canonical remaining configuration is impossible. All other nonscalar 6g configurations have previously been excluded, and the scalar branch was closed separately. Hence the entire proper connected six-type core 6g is excluded for nonisomorphic aligned ordinary-deck mates of ordinary walk corank four.

## 5. Scope, audit and attribution

The local finite check above is only the exhaustive four-action table and integer image identities on the forced six-site shore. The argument does not enumerate graph orders, bound the number of neutral exterior vertices, or assume the opposite shore is invariant under a full card permutation. Indeed the decisive vectors explicitly use uniquely matched exterior mates. The exact exterior vertices are identified by the full count of each neutral column, not by their degrees, and the residual at each nonfull omission is allowed an arbitrary unknown coordinate until the two-card cancellation. The rank-two and both rank-four residual symmetry alternatives are handled before using the six-cycle table. The use of the unequal diagonal actions H_Lw=w and H_R|support(s)=K_(2,2) is what closes the geometry that survived the earlier eight-shore proof. All displayed vectors and four local actions were checked directly with exact integer arithmetic, including the sign and coefficient of every cross action.

This completes the **6g type only**, giving eight of the eleven proper connected six-type branches closed, together with the previously closed all-seven-and-above and four of eight five-type branches. The remaining types 6f,6h,6k, 5b,5c,5g,5h and the separate smaller/disconnected/rank-two cases must still be addressed. No general corank-four theorem or unrestricted reconstruction proof is asserted. This result and its dependencies have direct written self-audit only. Independent mathematical review remains required by the repository publication gate; retain on research.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), [Shabbir's switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked complete source unavailable), [Dufresne et al. 2604.16567](https://arxiv.org/abs/2604.16567), and [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained argument unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes reconstruction with pairwise distinct full walk sequences without a corank restriction; this 6g type has distinct full walk sequences, so his proposed theorem would subsume it if valid. The indexed abstract is accessible, full manuscript/Zenodo source remains unavailable, and no validation or priority conclusion follows. No exact prior canonical two-omission cancellation found in the bounded primary-source review. No novelty guarantee, independent review or formal verification.