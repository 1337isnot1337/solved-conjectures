# Closure of the last coupled eight-shore 6g profiles

30 December 2026. Restricted ordinary-deck theorem on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last 24 coupled six/eight midpoint profiles of the nonscalar 6g reflection are impossible. At a nonfull omission a rational two-plane rotation gives an alternative rank-two conjugator, paired with the whole-target reflection. The irreducible unseen quadratic forces at least one symmetric residual. Its local four-cycle compression contradicts either symmetry alternative. Together with the prior split closure, **every 6g case involving an eight-site shore is excluded**. Only both-six shores of the same sign regime remain (360 midpoint profiles at this stage), with arbitrary exterior. Neither full 6g nor general reconstruction is asserted. Self-audited, no independent review or priority claim.

## 1. Exact coupled visible-plane tilt

Use the [profile reduction](RANK-FOUR-SIX-TYPE-F4-FULL-SUPPORT-PROFILE-REDUCTION.md), section 6, and the [split eight-shore closure](RANK-FOUR-SIX-TYPE-F4-SPLIT-EIGHT-SHORE-CLOSURE.md). There are only 24 surviving directed coupled nonfull profiles targeting an eight-site shore, all with a balanced six-site source. We use the same signed normalization u,w on the source and s,t on the target as in the split proof, but do not assume the original invariant planes split. The unique nonfull source type is paired with the large target type in the leading zero block. Thus u has entries ±2 on that source type and ±1 on the other four sites; w is the balanced sign line on those other four sites, vanishing at the nonfull type. On the target s is the signed leading row on the two small types (four sites, ±1); t is the perpendicular signed line with ±2 on the large type and ±1 on the small types. These are orthogonal bases on their respective shores, with norm squares 12,4,4,20 in u,w,s,t order.

In these 24 profiles the cross discrepancy has the same dyads

    D=(u odot s+w odot t)/2.

This normalization can be verified directly without a split assumption. Take s as the leading row for the positive representative of the nonfull type, choose w's signed line to vanish on that type, and set u=D s/2, t=D^T w/2, where D here denotes its source-by-target block with orientations as appropriate. Substituting the three row evaluations gives the stated absolute values and orthogonality, the exact dyad identity, and ||u||²=12. The same calculation works for split and coupled cases because it concerns this signed cross matrix, not the midpoint.

The [updated exact profile certificate](sixg-full-support-profile-check.js) verifies the following precise statement in all coupled survivors, by computing the coordinate midpoint action F_source on u and checking the two coordinates:

    2 F_source u+u=3 epsilon w,   epsilon in {+1,-1}.

There are twelve occurrences of each sign. It also reconfirms the unseen monic irreducible quadratic Z²+Z-7, distinct from the visible quadratic. In particular the cross and midpoint actions give

    A u= -u/2 +(3/2)(epsilon w-2s).

At the nonfull omission the projected u has cyclic dimension two from the preceding certificate. Its visible invariant plane V is therefore span(u,epsilon w-2s). Since w,s have equal squared norms four and t is perpendicular to both, its orthogonal complement inside K is

    W=span(t,2w+epsilon s).

The two roots on W are simple irrational conjugates, and there is no shared root in V. This is the precise coupled invariant plane, not an assumption that either invariant plane is a pure-shore sum.

## 2. An alternative rational rotation conjugator

Fix a nonfull source site v and use the original parent pair A,A'. Write Q_R for the reflection negating the target plane span(s,t), and Q_W for the orthogonal reflection negating W and fixing its perpendicular. The first conjugates A to A', while Q_W commutes with A since W is invariant and A symmetric. Both fix the omitted coordinate: the target plane is disjoint from the source, and W is perpendicular to the projected omitted direction u. They fix ones.

Thus there are two regular card conjugators, obtained by restriction to survivors:

    q_1=Q_R,       q_2=Q_R Q_W.

The second need not be symmetric. Its action is identity on the u and t lines and on K-perpendicular, and is the following rational rotation on the equally normalized w,s directions (write them in this order):

    q_2 = [ -3/5   -4epsilon/5 ]
          [ 4epsilon/5  -3/5  ].

Indeed Q_R is diag(1,-1) on those lines, and Q_W is the reflection negating 2w+epsilon s. Consequently rank(q_i-I)=2 for each i, and range(q_2-I)=span(w,s). Both conjugators are rational.

For an actual permutation U matching the two deleted cards, write B_i=q_i^T U. Each is orthogonal, commutes with the old card and fixes its walk space. The relation B_2=Q_W B_1 on the survivors toggles determinant on each possible two-dimensional invisible card eigenspace at either simple unseen original root: it negates the one surviving original unseen eigenvector and fixes the perpendicular line in that eigenspace. At any visible root the card-invisible dimension bound is at most one; hence all residual skew comes from those two unseen roots. As in the preceding complementary-rotation arguments,

    rank(skew B_1)+rank(skew B_2)<=4.

Since the B_i are rational and the two unseen roots irrational, rank-two skew would give a rational invariant subspace for A_v with irrational trace 2lambda. Thus each skew rank is zero or four, and at least one residual is symmetric.

There is no need for q_2 itself to be symmetric in the permutation rank bound. The exact expansion for either orthogonal conjugator is

    U-U^T=(q_i-I)B_i-B_i^T(q_i^T-I)+(B_i-B_i^T).

Consequently rank(skew U)<=4+rank(skew B_i), and with at least one symmetric residual it is at most four. At equality with a symmetric residual, the skew range N contains range(q_i-I), by the same sum-of-ranges rank saturation. This remains valid for a non-involutory conjugator.

The nonfull scalar resolvent row has signed support s, all four small target sites in one actual cycle C by the earlier signed cycle-sum argument. Hence rank(skew U) is two or four.

## 3. The whole-target residual cannot be symmetric

If B_1 is symmetric at rank four, saturation puts the whole eight-site target plane into N. Its support exhausts the eight-site cycle budget, so the two small types (all four s sites) form one exact four-cycle and the large type forms the other. Both s and t are in N, and the two restrictions s and t|C are nonproportional perpendicular balanced sign vectors in the quarter-turn plane of C. Thus s^T U t is nonzero (the quarter-turn sends t|C to a nonzero multiple of s). But symmetry of Q_R U gives Q_R U Q_R=U^T, so on the two four-cycle skew planes U maps the negative plane R into its perpendicular. Contradiction.

If B_1 is symmetric at rank two, C is exactly the four small sites, and Q_R preserves N (the single quarter-turn plane) and anticommutes with the invertible skew there. Its negative intersection with N is a line, necessarily span(s) because any target-plane vector supported only on the small sites is proportional to s. Thus s is in the quarter-turn plane and Q_R U s=U s. The vector z=U s is a balanced sign vector on the small sites perpendicular to both target directions, hence constant on each small pair with opposite constants. By the [balanced small-pair degree theorem](RANK-FOUR-SIX-TYPE-F4-SPLIT-EIGHT-SHORE-CLOSURE.md), these two pairs have equal full degree sums, so z^T d=0. The omitted old column on the small pair union is (ones-sign*s)/2, because the leading nonfull row changes precisely those sites. Thus z pairs zero with A e_v, while -s^T A e_v is ±2. The residual B_1 fixes the card walk space, in particular the card degree vector. But B_1 s=z, giving equal pairings of z and s with d-A e_v, which are respectively zero and ±2. Contradiction.

These two exclusions use the same degree theorem and cycle argument as the split case, and do not need a pure-shore invariant polynomial decomposition. Therefore B_1 has skew rank four and B_2 is symmetric.

## 4. The rotation cannot have a symmetric residual on the small cycle

At rank two the actual small-support cycle C is already exact four. At rank four, saturation with symmetric B_2 puts range(q_2-I)=span(w,s) into N. The two disjoint four-site supports exhaust all eight permitted non-involutory sites. The cycle C is therefore again exact four on s, with the other four-cycle on w. In either case U preserves C as a coordinate block.

On the four coordinates of C, compress q_2^T. Its w component has no entries on C, and its s component is the cosine -3/5 of the rotation from section 2. Thus this compression is the symmetric matrix

    H_C=I-(8/5) P_s,

where P_s projects on the sign vector s supported on C (norm squared four). Since U preserves C, the compression of B_2=q_2^T U to C is exactly H_C C, writing C also for its four-cycle permutation matrix. Symmetry of B_2 would require H_C C-C^T H_C=0.

Every balanced sign vector on an exact four-cycle is either alternating (in its real eigenspace), or lies in its two-dimensional quarter-turn plane N_C. In the first case H_C is identity on N_C, where C is a skew quarter-turn; its compressed skew has rank two, contradiction. In the second case H_C preserves N_C and has eigenvalues -3/5 and 1 on it. Write J=C|N_C, with J^T=-J and J²=-I. There the compressed difference is

    H_C J+J H_C=(trace H_C|N_C)J=(2/5)J.

The two-dimensional identity follows directly by writing a symmetric matrix in any orthonormal basis where J is the usual quarter-turn. The result is nonzero because 2/5 is nonzero. Again contradiction.

Hence the complementary rational rotation cannot have the required symmetric residual at either allowed permutation rank. This eliminates all 24 coupled profiles.

## 5. Audit and exact scope

The only finite input to this final obstruction is the precise visible-plane tilt and irreducible unseen quadratic from the already exhaustive local midpoint/column profile reduction. The updated certificate checks the tilt in the normalized physical signed basis, both signs and all 24 occurrences, with exact integer comparisons (the factor two clears the midpoint half-integers). The rotation formula follows from orthogonal projections, not a new approximate conjugacy. Its rank and determinant comparison are applied to a non-symmetric regular orthogonal conjugator using the correct transpose in B_i and the rank expansion. Symmetry of a full residual implies symmetry of its coordinate compression; we use this only after proving the actual four-cycle preserves that block. The ordinary-card degree argument for B_1 is independent of whether the visible plane itself splits.

Together with the split closure, every eight-shore nonscalar 6g branch is excluded (including eight/eight and either orientation of six/eight). Of the 672 prior profile bound only 360 both-six midpoint profiles remain: 180 both balanced, 180 both unbalanced. Other signed-core cases and general reconstruction remain open. The theorem is uniform over arbitrary graph order and unchanged exterior, not a finite graph search.

Credit [Stanić's signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488) and [Shabbir GM-switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked text unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) advertised distinct-walk-response reconstruction would overlap this 6g scope if valid; abstract accessible, full proof unavailable, no validity or priority determination. No exact earlier rational-rotation obstruction located in bounded review. Self-audited, no independent review/formal verification or novelty guarantee. Retain on research.
