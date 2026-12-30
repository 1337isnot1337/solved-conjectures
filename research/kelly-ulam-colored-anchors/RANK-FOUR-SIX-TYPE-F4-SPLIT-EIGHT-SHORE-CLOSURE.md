# Balanced small-pair degrees close every split eight-shore 6g profile

30 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining nonscalar 6g reflection, every eight-site shore has the same full degrees on the corresponding signs of its two size-two types, and those two degrees are adjacent. This excludes all 372 directed split eight-shore nonfull-omission occurrences from the exact profile reduction, via an ordinary-card degree obstruction and a two-omission skew lift. In particular **all eight/eight cases are excluded**. The only remaining case involving an eight-site shore is the 24 coupled six/eight midpoint profiles (the 360 both-six profiles also remain). The argument is analytic once the prior finite midpoint classification is established, and applies to arbitrary exterior and graph order. Self-audited; no independent review or priority claim; 6g and the reconstruction conjecture remain open.

## 1. A degree identity available from the ordinary deck

Keep the [6g profile reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md) notation. Let A,A' be aligned ordinary-deck mates, D=A'-A, with common four-dimensional invisible space K=im D. Full degrees d agree. In addition the indicator of every full-degree class is perpendicular to K. For completeness, at each matched deletion v the card degree histogram agrees. The difference between the number of A'-neighbors and A-neighbors of v of full degree j is denoted delta_j. In the card histogram these neighbors move from degree j to j-1, while deletion of v itself is the same on both sides. Equality of every card degree count therefore gives delta_(j+1)=delta_j. At degrees outside the finite range of full degrees these quantities are zero, so all vanish. Equivalently D times each full-degree indicator is zero. Since D is real symmetric and has image K, all such indicators belong to K-perpendicular.

On either signed shore the three oriented row representatives sum to zero. Thus for any vector in K-perpendicular the three signed sums over the types agree; apply this to the full degrees and to every full-degree indicator separately.

## 2. Exact common degrees of the two small types on any eight shore

Let R be an eight-site target shore, using any of its full-support opposite matched omissions. By the [eight-shore motion theorem](RANK-FOUR-SIX-TYPE-F4-EIGHT-SHORE-CYCLES.md), its actual non-involutory permutation part is precisely two four-cycles on R, each alternating an opposite-sign pair from the size-four type with the opposite-sign pair of one of the two size-two types. All row signs are balanced. The omitted column c and its new counterpart Q_R c have opposite signed incidences at every changed type. The zero type is one of the two small types, by the preceding profile reduction: precisely the two small-zero omission types have full support on an eight shore. In particular the full size-four type is changed, and in each of its two actual opposite pairs the difference of the old incidence values at the positive and negative sites is alpha=±1.

Consider one of the actual four-cycles, with sites in order A+, B_(epsilon), A-, B_(-epsilon), where the A pair belongs to the large type, the B pair to a small type, and epsilon=±1 describes the orientation relative to the row signs. Write

    Delta_A=d_A+ - d_A-, Delta_B=d_B+ - d_B-,
    alpha=c_A+ - c_A-, beta=c_B+ - c_B-.

Here beta is ±1 if B is also changed, and zero if B is unchanged: the midpoint row annihilates the signed plane, and at the unchanged size-two balanced type its two entries must be equal (or use the Q-binary alphabet). In either case its new signed incidence difference is -beta. The full degrees are identical in both parents. Applying the actual card-degree conjugacy U(d-c)=d-Q_R c to the two pairs gives, with their actual signs,

    Delta_B+beta=epsilon(Delta_A-alpha),
    Delta_A+alpha=-epsilon(Delta_B-beta).

The second sign is negative because a quarter-turn takes B_(epsilon) to A- rather than A+. Solving yields

    Delta_A=epsilon beta, Delta_B=-epsilon alpha.

Thus each small type has two adjacent full degrees, with signed degree difference ±1. The two signed differences agree, since d belongs to K-perpendicular and the three oriented row representatives sum to zero. More strongly the signed full-degree histograms of the two small types agree by section 1. For a balanced pair with adjacent distinct degrees the signed histogram is +1 at the positive site's degree and -1 at the negative site's degree. Equality pins down both degrees individually:

    d_(B+)=d_(C+), d_(B-)=d_(C-).

In particular their unsigned pair sums agree. This applies to every eight-site shore in the remaining 6g profiles and does not use the classification of its nonfull omitted card. Any balanced sign vector constant on each small type with opposite constants on the two types therefore has zero full-degree pairing.

## 3. The split paired planes and complementary residuals

Now consider any of the 372 directed split profile/type occurrences from section 6 of the [profile reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md). The target shore has eight sites, the source has either balanced six or eight sites. The unique nonfull source type faces the large target type across the zero leading block. Thus the other two source types each have size two: if the source has eight, its large type is precisely this nonfull type. The visible and unseen quadratic planes both split along the two shores.

Choose signed vectors u,w on the source and s,t on the target as follows. The projected visible source line u has entries ±2 on the nonfull source type and ±1 on both other types. The orthogonal unseen source line w vanishes on the nonfull type and has entries ±1 on the other four sites. On the target, s is the leading scalar changed line, with entries ±1 on the two small types and zero on the large one. Its perpendicular line t has entries ±2 on the large type and ±1 on the small types. These patterns follow directly by dual evaluation using the two Gram matrices with type sizes 2,2,2 or 4,2,2 and the row relation. For example if the large or distinguished type is a, the signed basis coefficient vectors of its complementary line and its perpendicular line are (0,1) and (2,-1), respectively, up to sign; the version with the third type follows by permuting the representatives. The two source lines and two target lines are mutually perpendicular within and between shores, with

    ||w||²=||s||²=4, ||t||²=20, ||u||²=12 or 20.

Fix the signs of s and t so the discrepancy is

    D=(u odot s+w odot t)/2.

To verify the coefficients, the invariant split planes imply the cross block of A (and of D) maps the two source lines to their respective target lines. At the nonfull source type only u is nonzero, with absolute entry two, while the leading changed entries at small target sites have absolute one; this fixes the first coefficient to ±1/2. At a source site off that type and a large target site only w,t contribute, with absolute entries one and two; the nonzero signed adjacency change again has absolute one. Adjusting the two harmless line signs gives the displayed coefficients.

Since F preserves the pure lines in the split planes, write its integer eigenvalues along u,w,s,t as a_u,a_w,a_s,a_t (their precise values are not needed). The original full actions on K are

    A w=a_w w-t,   A t=a_t t-5w,
    A s=a_s s-u,   A u=a_u u-(||u||²/4)s.

At any nonfull source omission v (in the distinguished type), w,s,t vanish at v. We use the original matched parents. The unseen plane is span(w,t) of irreducible quadratic spectrum by the preceding exact coefficient table. The regular complementary conjugators fixing the omission are q_1=Q_s Q_t (negates whole target R) and q_2=Q_s Q_w. Both are rank two away from identity and rational. For B_i=q_i U the determinant-toggle comparison gives total skew rank at most four. The irreducible unseen quadratic forces each residual skew rank to be zero or four by the rational invariant-range trace obstruction, so at least one residual is symmetric. In particular rank(skew U)<=4. The actual scalar signed row on s forces all four small target sites into one actual cycle C. Rank is at least two.

At rank four the whole-target residual B_1 cannot be symmetric, as proved in the preceding profile refinement: saturation would give all eight target sites in exactly two four-cycles, with s supported on one of them and both s and the nonproportional t restriction in its quarter-turn plane. Their nonzero skew pairing contradicts symmetry of B_1 on the target signed plane. Thus at rank four B_1 has skew four, B_2 is symmetric, and q_2 saturation puts s,w in the actual skew range. Their disjoint four-site supports exhaust the eight-site cycle budget, hence the non-involutory cycles are precisely one four-cycle on s and one on w, with both signed vectors in their respective quarter-turn planes.

## 4. The degree obstruction excludes rank two and an alternating rank-four line

First at rank two C is an exact four-cycle on s. Both residuals are symmetric. To see this, if B_2 is symmetric then q_2 preserves the skew plane N of C and anticommutes with invertible skew there; its negative plane intersects N in one line. That line must be span(s), since w is off C. Off C, U is involutory, so B_2 symmetry with the restriction Q_w implies U w=±w. Then B_1 also sends w to ±w; its skew range is perpendicular to w, and a nonzero skew range would contain an original unseen eigenvector with nonzero w component, impossible. Thus B_1 is symmetric. Conversely if B_1 is symmetric then its negative target plane intersects N in one line (the same positive/negative dimension argument); because N is supported on C this is span(s). Hence s lies in the quarter-turn plane and Q_s U is symmetric on C. The second residual B_2 has zero skew on C and preserves its complement (Q_w off C), so a nonzero skew range would miss the nonzero t component on C of every original unseen eigenvector. Thus B_2 is also symmetric.

Now put z_s=U s, a balanced sign vector on the small types. From B_1 symmetric and U^T s=-U s on C, Q_R U Q_R=U^T gives Q_R U s=U s. Hence z_s is perpendicular to R, and B_1 s=z_s. On the four small sites the two independent restrictions of s,t span the two within-type signed difference directions. Thus z_s, balanced and perpendicular to both, is constant on each small pair with opposite signs across the two pairs. It has full-degree pairing zero by section 2.

At the omitted nonfull source site v, the old adjacency column restricted to these four small sites is (ones-sign(s_v^D) s)/2, where the harmless sign s_v^D=±1 is the sign of the scalar leading discrepancy row. Consequently z_s pairs zero with that column, while -s pairs to 2 s_v^D, nonzero. The remaining outside coordinates do not affect either pairing. Because B_1 fixes the card walk space, it fixes the card degree vector. Pairing B_1 s=z_s with that vector gives

    z_s^T(d-A e_v)=s^T(d-A e_v).

The left hand side is zero (equal small pair degrees and perpendicular to the omitted entry pattern), while the right hand side is 2 s_v^D (s perpendicular to d). Contradiction. Thus rank two is impossible.

The same obstruction applies in rank four if the restriction t_C of t to the small four-cycle is alternating around that cycle. Indeed s is in the quarter-turn plane by q_2 saturation. The balanced sign vector t_C is perpendicular to s and is either alternating or lies in the perpendicular line of the quarter-turn plane (the three balanced sign lines in four coordinates). If it is alternating, U s is perpendicular to s and t on the small cycle, so B_1 s=Q_R U s=U s as before. This is again a constant opposite-pair vector and gives the identical card-degree contradiction, without assuming B_1 symmetric. Therefore t_C lies in the quarter-turn plane perpendicular to s.

## 5. The rank-four skew images are forced and lift at two omissions

Suppose the remaining rank-four geometry occurs at a nonfull v. Put J=(B_1-B_1^T)/2. On the w four-cycle B_1 equals U (the whole-target reflection is identity there), hence z=J w is the quarter-turn of w, a balanced sign vector on its support and J² w=-w. Both w,t restrict to unchanged full invariant directions on the card since they vanish at the omitted coordinate, and their actions from section 3 hold with A_v. The residual commutes with A_v, as does J. Applying J² to A_v w=a_w w-t gives J² t=-t. In particular

    ||J t||²=-t^T J²t=20.

On the complement of the w cycle, T=Q_s U is symmetric orthogonal (Q_s times the small four-cycle, and involutions on every other site). Here B_1=Q_t T. The vector t is supported on that complement. Its skew image is

    J t=Tt-(t^T Tt/20)t.

Norm squared 20 forces t^T Tt=0, hence Jt=Tt. Since t_C lies in the quarter-turn plane perpendicular to s, its image under Q_s U on the small cycle is ±s. Thus

    s^T Jt=±4.

The exact card intertwining equation A_v z=a_w z-Jt, paired with s, gives

    s^T Jt=u^T z

because A_v s=a_s s-u_-v and z has support only on the w cycle, disjoint from s. Let z0 be the restriction of u to the four w sites, extended by zero elsewhere. It is a balanced sign vector with entries ±1 there and perpendicular to w. Since z is also a sign vector on those four sites, the magnitude-four pairing forces z=±z0. This conclusion does not use any assumption on the omitted adjacency outside the two signed shores.

Every nonfull source omission has exactly this rank-four geometry (rank two excluded), and the fixed z0 does not depend on v. Changing the sign of J if necessary (a harmless choice of intertwiner), we may take Jw=z0 at every such omission. Its accompanying image t_v=Jt is card-invisible. The full invisible action gives exactly

    A_v z0=a_w z0-t_v,   A_v t_v=a_t t_v-5z0.

Here t_v is viewed as a full vector extended by zero at v. It is important that z0 need not itself lie in K-perpendicular, so a one-card lifting assertion alone would not suffice.

Write C0=z0^T A ones, an integer independent of v. Since z0 is card-invisible and vanishes at v, its pairing with the deleted degree vector vanishes, giving (A z0)_v=C0 at every nonfull source omission. Define the fixed full vector T0=a_w z0-A z0. It has value -C0 at each such omitted site and sum -C0. The first card intertwining identity therefore says

    t_v=T0+C0 e_v.

The second card intertwining identity differs from its full counterpart only at coordinate v. Thus for some real number beta_v,

    A T0-a_t T0+5z0+C0(A-a_t I)e_v=beta_v e_v.

There are at least two distinct sites v,v' of the nonfull source type. Subtract their equations. If C0 is nonzero, at every coordinate off v,v' this yields A_(i,v)=A_(i,v'). Such a pair has identical adjacency to every other vertex. Directly e_v-e_v' is then an eigenvector of full A with eigenvalue -A_(v,v'), and it is perpendicular to ones. Hence it belongs to K. This contradicts the distinct full walk-response property of the nonscalar 6g reflection: every nonzero signed shore vector meets at least two whole even types, so K has no signed two-coordinate difference.

Therefore C0=0. Now t_v=T0 for all nonfull omissions and the residual A T0-a_t T0+5z0 is supported both solely at v and solely at a different v', hence is zero. By definition also A z0=a_w z0-T0. Thus span(z0,T0) is a full A-invariant subspace. Both vectors are perpendicular to ones (z0 balanced, T0 sum -C0=0), so by symmetry the span lies in K. But z0 is not in K: it is supported solely on the four source w sites and vanishes on the nonfull type; the only source signed direction vanishing on that type is span(w), while z0 is nonzero and perpendicular to w. This contradiction completes the split eight-shore exclusion.

## 6. Scope and audit

Every split nonfull occurrence targeting eight is excluded, not just a particular midpoint eigenvalue or exterior realization. The 84 both-eight profiles have two split directed occurrences apiece, so are all excluded. Of the 228 ordered six/eight profiles, 204 are split and 24 coupled (one directed eight-target occurrence each). Thus the previous 672 profile upper bound becomes **384**: 180 both balanced six, 180 both unbalanced six, and 24 coupled six/eight. The latter all have unseen polynomial Z²+Z-7, as in the exact preceding table. These counts are possible midpoint profiles after necessary exclusions, not a count of actual counterexamples. The 6g and general conjecture remain open.

The small-pair full-degree equality uses the actual opposite-pair quarter-turn, both sign orientations, and the ordinary-deck degree indicator balance (not an assumed full exterior symmetry). The rank-two argument verifies both residual symmetries, and the rank-four alternating possibility is explicitly excluded before using the nonalternating t restriction and norm of its skew image. The two-card lift explicitly accounts for the omitted coordinate and handles separately C0 nonzero (forcing full repeated responses) and zero (full new invariant invisible vector). Both source sizes are covered because the nonfull source type is its large type when source size is eight, and w is always the other two size-two types. No graph-order or exterior bound is imposed.

Credit [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained argument unavailable), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488) and [Shabbir GM switching note](https://amessbee.github.io/reconstruct/) (author summary accessible; full source unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes distinct-response reconstruction, and this entire 6g branch has distinct full responses, so potential overlap or subsumption is explicit; indexed abstract accessible, full proof unavailable, no validation or priority conclusion. No exact earlier split eight-shore argument located in bounded review. Self-audited, no independent review or formal verification; retain on research.
