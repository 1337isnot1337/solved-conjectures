# Coprime decoupled F4 pencils and a pure-card skew-rank bound

30 December 2026. Structural progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining double-four reflection cores 6e and 5f, all mixed card permutations have the same pure or alternating leaf-motion pattern; an exact common binary exterior residual forces the mixed vertices to have at most two adjacent full degrees. The two decoupled invisible quadratic pencils have no common root. Using two different full conjugators at any pure R omission then bounds every actual pure-card permutation's skew rank by four instead of eight. These are restrictions uniform over graph order and arbitrary exterior, not complete reconstruction. Self-audited, no independent review or priority claim.

## 1. Fixed exterior vectors in the decoupled case

Use [the mixed moment decoupling theorem](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-MOMENT-DECOUPLING.md). In the remaining double-four cores the invisible lines f,g,l,k are mutually perpendicular, f,g balanced on four sites each with S their eight-site union, and the midpoint acts diagonally with values a,c,alpha,delta respectively. Write L0=||l||²>=4, K0=||k||²>=4. The invisible quadratic polynomials are

    p_l(Z)=(Z-a)(Z-alpha)-L0,
    p_k(Z)=(Z-c)(Z-delta)-K0.

They are distinct (the common scalar-pencil case was closed already). Every mixed omission has two four-cycles exactly on S, with symmetric residual and involution P_v on the exterior. It may preserve the two leaves (pure cycle pattern) or exchange them (alternating pattern). Each leaf has a fixed balanced degree contrast z_f,z_g from its two adjacent full degree values. The exterior signed degree-line vectors p_f=(A z_f)_ext/2, p_g=(A z_g)_ext/2 are perpendicular to R=span(l,k). To avoid confusion, these two vectors have subscripts f,g, whereas the displayed quadratic polynomials have subscripts l,k and an explicit variable Z.

Let H be adjacency on the exterior. It preserves R and R-perpendicular, with H l=alpha l, H k=delta k. At a mixed omission v, l_v,k_v in {±1}, p_f(v)=p_g(v)=0. The previous mixed-card transfer identities say P_v sends l_-v to -l_v times its destination degree-line vector, and k_-v to -k_v times the other. In a pure pattern the destinations are p_f,p_g, respectively; in an alternating pattern they are p_g,p_f. Taking signed sums shows p_f^T ones=p_g^T ones=1, because each original l,k is balanced and one site is missing. Taking norms gives ||p_f||²,||p_g||² equal L0-1,K0-1 in the pure pattern, and the reverse in the alternating pattern.

## 2. The common binary residual and fixed motion pattern

At any mixed v let a_v be the exterior adjacency column H e_v, and restrict it to survivors whenever H-v acts. Since H l=alpha l,

    (H-v) l_-v = alpha l_-v - l_v (a_v)_-v.

Apply the exterior automorphism P_v of H-v. Denote its l,k destination degree vectors by p,q in that order, so P_v l_-v=-l_v p_-v and P_v k_-v=-k_v q_-v. Because p(v)=q(v)=0, the exact survivor identities are

    [(H-alpha I)p]_-v = P_v (a_v)_-v,
    [(H-delta I)q]_-v = P_v (a_v)_-v.

The difference of the two full residuals is supported solely on v. But both residuals are perpendicular to R, since p,q are and H preserves that complement. The vector e_v is not perpendicular to R (l_v and k_v nonzero). Thus the difference is zero:

    (H-alpha I)p=(H-delta I)q.

This equality holds for each mixed card; it does not require extending its exterior permutation to an automorphism of the full exterior H.

If pure and alternating patterns both occur (even at distinct permutations of the same card), the norm identities require L0=K0. The full leaf adjacency H_S acts on the fixed z_f contrast by eigenvalue a in the pure pattern and c in the alternating pattern, since it commutes with the corresponding leaf permutation and j=0. Hence a=c. The two residual equations, in opposite assignments, imply (alpha-delta)(p_f+p_g)=0, so alpha=delta because both vectors have signed sum one. This would make p_l(Z)=p_k(Z), the excluded scalar case. Consequently all mixed permutations use one and the same pattern.

Fix the corresponding assignment. Write Z_l for the normalized destination leaf degree vector (z_f/2 in pure, z_g/2 in alternating), Z_k for the other, and p,q for the corresponding exterior signed vectors, extended by zero on S when used with the full adjacency. The two fixed residuals now give a single vector

    t=(H-alpha I)p=(H-delta I)q.

For every mixed v the restriction t_-v is a binary vector, since it is P_v(a_v)_-v. There are at least two distinct mixed sites (both mixed row types are present), so every coordinate of t survives at one of them. Thus t has entries in {0,1}, lies in R-perpendicular, and

    d_H(v)=||t||²-t_v

at every mixed v. Its full degree is d_H(v)+4 since each mixed column has two neighbors in each leaf. All mixed vertices therefore have at most two adjacent full degree values, shared across the two row types.

## 3. Exact full adjacency action on the degree lines

The following pairings do not assume anything about the unchanged exterior beyond the already established card permutations.

Denote the normalized constant vectors on the leaf supports by u_f=ones_f/2,u_g=ones_g/2 and their exterior adjacency images by c_f=(A u_f)_ext,c_g=(A u_g)_ext. Their entries are column-counts divided by two, and they are perpendicular to R because u_f,u_g are perpendicular to K. At every mixed v, c_f(v)=c_g(v)=1. The exterior permutation P_v preserves the two count vectors in the pure pattern or exchanges them in the alternating pattern, since switching and the leaf rotation preserve incidence column sizes. From l^T c_f=l^T c_g=0, deleting v makes either pairing -l_v. Applying P_v with l_-v mapped to -l_v p gives

    p^T c_f=p^T c_g=1.

Here p(v)=0, so restoring the v coordinate adds zero. Likewise q^T c_f=q^T c_g=1.

Let w_f,w_g be the remaining balanced sign lines on their leaves, perpendicular to the original and degree lines, and let b_f=(A w_f)_ext/2, b_g=(A w_g)_ext/2. They lie in R-perpendicular and vanish on the mixed sites, whose columns have the original significant lines. On a pure or alternating double quarter-turn, the leaf permutations send these third lines to third lines, with signs irrelevant; the exterior permutation correspondingly sends their signed column vectors to ± the two b vectors (possibly exchanging them). Thus the zero pairings of l_-v and k_-v with the b vectors after deletion imply

    p^T b_f=p^T b_g=q^T b_f=q^T b_g=0.

This uses that both b vectors and p,q vanish at the omitted mixed site.

Finally p^T q=-1. Their simultaneous nonzero entries are precisely the degree-line pair pool, matched to the mixed pair pool minus v. The transformed sign product on that pool is (l_i k_i)(l_v k_v) by the exact leaf rotation. The mixed plus/minus sizes are equal by the preceding theorem; deleting v and multiplying by its sign product gives sum -1.

The induced leaf adjacency sends Z_l to a Z_l and Z_k to c Z_k (by commutation at any mixed card and the fixed assignment). Exterior coupling from Z_l,Z_k is exactly p,q. The other normalized leaf basis vectors are u_f,u_g,f/2,g/2,w_f/2,w_g/2, with exterior couplings c_f,c_g,-l,-k,b_f,b_g. All eight are orthonormal because on each leaf the constant and three balanced sign vectors are perpendicular, each of norm two before normalization. Taking the exterior component H p=alpha p+t and the leaf components given by the preceding pairings and norms, we obtain exact full adjacency identities:

    A Z_l=a Z_l+p,
    A Z_k=c Z_k+q,
    A p=alpha p+t+u_f+u_g+(L0-1)Z_l-Z_k,
    A q=delta q+t+u_f+u_g-Z_l+(K0-1)Z_k.

In particular

    A(p-q)=alpha p-delta q+L0 Z_l-K0 Z_k.

All four displayed vectors Z_l,Z_k,p,q lie in K-perpendicular, by the exterior orthogonality and the balanced leaf directions.

## 4. The two pencils must be coprime

Suppose lambda is a common root of p_l(Z) and p_k(Z). It is real because both are characteristic polynomials of real symmetric two-dimensional blocks. Form the full vector

    w=(lambda-alpha)Z_l-(lambda-delta)Z_k+p-q.

It belongs to K-perpendicular and is orthogonal to full ones: Z_l,Z_k are balanced and p,q have equal signed sums one. It is nonzero because their exterior difference p-q is nonzero (norms L0-1,K0-1 and inner product -1). By the full action from section 3,

    A w = [a(lambda-alpha)+L0] Z_l
          -[c(lambda-delta)+K0] Z_k + lambda(p-q).

The two root equations turn the brackets into lambda(lambda-alpha), lambda(lambda-delta), so A w=lambda w. An eigenvector orthogonal to ones belongs to the full walk-invisible space K. This is impossible for nonzero w in K-perpendicular.

Thus the two invisible quadratics are coprime. Each has two distinct roots because its cross coupling is nonzero, and all four full invisible roots are distinct and simple. As a further exact identity, write F_l(Z)=Z_l^T(ZI-A)^(-1)ones, F_k(Z)=Z_k^T(ZI-A)^(-1)ones. Pair the section 3 identities against the full ones-resolvent vector and subtract the two resulting equations for p,q; the common terms cancel, giving

    p_l(Z) F_l(Z)=p_k(Z) F_k(Z).

Both contrast transfer functions have leading term 1/Z² from their normalization by the full degree difference. This identity does not assert that the main and invisible spectra are disjoint; only the two invisible plane spectra have been proved disjoint.

## 5. Two conjugators at a pure omission

Consider a pure l site v, when that type exists (6e). Then the g,k plane vanishes at v and is fully invisible in the original and restricted card. We have just proved its two roots are distinct simple invisible roots, unseen at v. The f,l plane's two roots are both visible at v. The pure k case, present in both 6e and 5f, exchanges the labels.

Denote by Q_x the full reflection negating one of the signed lines x and fixing its perpendicular complement. In the decoupled case both regular orthogonal matrices Q_f Q_g and Q_f Q_k conjugate A to A': they individually negate one of the two lines in each cross-coupled plane, reversing its off-diagonal discrepancy, and preserve all diagonal midpoint lines. They both fix e_v at a pure l omission. Restricting to survivors gives symmetric orthogonal conjugators q_1,q_2, each rank two away from identity, with negated spaces respectively span(f,g), span(f,k).

For any actual old-to-new card permutation U, put B_i=q_i U. Each is orthogonal, commutes with the old card, and fixes its walk space. Moreover

    B_2=(Q_g Q_k)_card B_1.

The factor (Q_g Q_k)_card is -I on the surviving original g,k invariant plane and +I elsewhere, and commutes with the old card. The invisible-card-apex dimension bound from the earlier cycle proofs says: only the two unseen simple full invisible roots can give card-invisible eigenspaces with dimension two; each other invisible card eigenspace has dimension at most one. For either of those two roots the corresponding original eigenvector survives, lies in its invisible card eigenspace, and is the only direction there on which (Q_g Q_k)_card acts as -1 (the other original g,k eigenvector is at the other root).

On a two-dimensional unseen-root invisible card eigenspace, the factor is therefore an orthogonal reflection and reverses the determinant of B_1's block to give B_2's block. An orthogonal two-by-two matrix of determinant -1 is symmetric, and determinant +1 has skew rank at most two. Thus at most one of the two B blocks contributes skew rank two at that root. One-dimensional blocks are symmetric. Summing over the two possible unseen roots yields

    rank(B_1-B_1^T)+rank(B_2-B_2^T)<=4.

The conjugator skew expansion gives, separately for i=1,2,

    rank(U-U^T)<=4+rank(B_i-B_i^T).

At least one residual rank is at most two, so rank(U-U^T)<=6.

Suppose equality six. Then each residual has skew rank exactly two. Equality in the separate rank sums forces the skew range N of U to contain both negated spaces span(f,g) and span(f,k), as well as both residual skew ranges. Thus the union of its non-involutory cycles contains all of S and all of supp k, at least 8+4=12 sites because the supports are disjoint between shores. At rank six the maximum is twelve, attained only by three actual four-cycles. Hence N has dimension six and U restricts there to a quarter-turn J with J^2=-I,J^T=-J.

Use q_1, whose negated plane L=span(f,g) is inside N; N and its perpendicular complement are invariant under q_1,U and B_1. On N=L+T, dim T=4, the residual skew part is

    B_1-B_1^T=q_1 J+J q_1=diag(-2J_LL,2J_TT).

The compression J_TT has kernel dimension at most two because J is invertible and sends that kernel into L. Its rank is at least two, so the full skew rank two of B_1 forces J_LL=0 and its entire skew range contained in T (the displayed T block accounts for all of it). Yet a nonzero skew range at one unseen root contains its original surviving eigenvector, which has a nonzero g component by the invertible g,k cross coupling. It cannot be perpendicular to L. Contradiction.

Skew rank is even, so the actual U has

    rank(U-U^T)<=4

at every pure l omission. The same proof at pure k uses the two conjugators negating respectively span(f,g) and span(l,g), and obtains the identical bound.

At a pure l omission only the f leaf changes in the full rational discrepancy row (scalar f/p_l(Z)), and every actual cycle meeting it contains the whole leaf by the signed-cycle argument. Thus its unique containing cycle has length four, five or six; if it has length five/six there can be no other non-involutory cycle, and if it has length four at most one other such cycle of length three/four occurs. The pure k statement mirrors this. This is a substantial narrowing of the pure-card geometry, not a proof that those permutations always extend to full isomorphisms.

## 6. Audit and source limits

The common residual is global because a nonzero vector supported only at a mixed site cannot be orthogonal to R; the binary conclusion uses at least two distinct mixed omissions. The fixed motion pattern handles both pure and exchanging permutations before assigning the degree vectors to the original l,k planes. The full adjacency equations verify all six other leaf line pairings; no exterior symmetry is inferred from a card automorphism. Coprimality is deduced by constructing a nonzero forbidden invisible eigenvector in K-perpendicular, not by comparing numeric roots. The two conjugators independently fix the omitted site and commute with the appropriate residual card; the determinant flip acts on a two-dimensional unseen-root invisible eigenspace only after proving the original roots distinct. The last rank-six saturation counts complete supports on the survivors, and quarter-turn compression is used only after exact twelve-site saturation. No independent review or formal verification is claimed.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), prior [ProofAtlas low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), and [Shabbir's August 2026 Godsil–McKay deck work](https://amessbee.github.io/reconstruct/) (author summary accessible, linked LaTeX source unavailable) credited. Renewed primary-source review included [Wang–Wen–Guo's rooted generalized cospectrality theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i4p33) and [Sciriha et al.](https://www.mdpi.com/2073-8994/13/9/1663). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) all-distinct-response claim remains accessible only as indexed abstract; possible overlap, no proof validation or priority guarantee. No exact earlier mixed-residual/copime-pure-skew argument located in bounded review. Decoupled double-four and unequal-leaf cases and unrestricted Kelly–Ulam remain open; keep on research pending independent review.
