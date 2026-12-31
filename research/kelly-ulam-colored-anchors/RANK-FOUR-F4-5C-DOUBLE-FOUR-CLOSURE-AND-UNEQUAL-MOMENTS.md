# Nonscalar 5c: all double-four leaves excluded; unequal leaves reduced to 104 tuples

31 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common ordinary walk corank four and rank-four aligned discrepancy of F4:01346 (5c). The entire double-four leaf branch reconstructs or is excluded. In the unequal-leaf branches, the previous 1,800 necessary midpoint tuples across all leaf profiles reduce to 104, with arbitrary graph order and exterior. This is not a full 5c or corank-four theorem. Written self-audit and exact structural certificate, no independent review or priority claim.

## 1. A general exact column-multiset obstruction at a qualifying card

Use the [support bounds](RANK-FOUR-F4-5C-R-SUPPORT-EIGHT-BOUND.md) and [previous quarter-turn reduction](RANK-FOUR-F4-5C-EXACT-QUARTERTURN-PROFILES.md). The disjoint invisible shores are L=span(f,k), R=span(r,g), with discrepancy D=f odot r+k odot g. Write m,n for leaf sizes, H,G,M for the three other types of signed row evaluations (1,0),(-1,1),(0,1) on (r,g), with sign totals S,S,-S, normalized S=0 or 2.

At a qualifying omission v on one shore, let X be the entire reflected other shore's site support, P the actual card permutation there, and J the actual permutation on the remaining survivors outside X. The qualifying geometry from the previous theorem gives P on X and involutory J off X, and qP symmetric, with q the reflection negating the two signed columns on X. Since qP is orthogonal and symmetric, B=qP is an involution. Also q fixes ones and conjugates the aligned parents A,A'.

For every surviving column c of A restricted to X from a vertex off X, card transport gives P c=c'_(J i)=q c_(J i). Hence

    B c_i=c_(J i).

Consequently the multiset of old cross columns, with the single omitted column removed, is invariant under the exact rational involution B. This holds for every qualifying omission, including deletions with repeated full walk responses. It does not require J to preserve the signed core or exterior separately.

A truly exterior column has zero dot product against both signed X columns because A preserves K and the exterior row evaluation on K is zero. A column from a site on the opposite signed shore has its signed projection determined by the discrepancy and nonzero. It cannot coincide with an exterior column. For each binary vector c on X let n_c be its known opposite-shore column multiplicity, and let t_c be the unknown exterior multiplicity (zero unless both signed dot products vanish). Every t_c is a nonnegative integer. For every qualifying v and its actual P,

    n_c+t_c-1_{c=c_v} = n_(Bc)+t_(Bc)-1_{Bc=c_v}

when Bc is binary; if Bc is not binary, the left side must be zero. The action is tested on all 2^|X| binary masks using the integer Gram adjugate of q, with no floating point. Since c_v is a signed-core column, this system consists only of equality of two exterior multiplicities, assigning a known nonnegative value to one exterior multiplicity, or consistency of two known values. If Bc is nonbinary, the relevant exterior count must vanish. Use union-find on the equality pairs and check all prescribed values for consistency across *all* selected omissions of that shore. There is no bound on the values of free exterior counts.

## 2. Complete bounded core cross-incidence enumeration

All size bounds below were established analytically. The entire core cross-incidence is fixed on active coordinates: column at a pure signed site f (respectively k) with sign s has entries (1-s r_i)/2 (respectively (1-s g_i)/2) wherever the other-shore direction is nonzero. Thus the only unspecified blocks are f against the M type and k against the H type. Every inactive column on M or H has zero signed dot product against its corresponding pure leaf; this is A-invariance of K and the zero discrepancy at that pair. Conversely every pure leaf row has signed sum on the inactive type equal to half that type's signed total, because the midpoint has zero cross projection and its active entries are 1/2.

The exact enumeration uses all binary patterns on the inactive type satisfying this last half-sum for each signed leaf row. There are m/2 rows of either f sign and n/2 rows of either k sign. Choose all ordered patterns (repetitions allowed), requiring that at every inactive type coordinate the number of positive-leaf neighbors equals the number of negative-leaf neighbors. This enumerates all possible inactive blocks on fixed signed support labels, not just multisets. Form the full core cross matrix C from its leaf columns on R; transpose to get its other-shore columns on L. The same C is used in both shore tests; it is not chosen anew for each omission.

For each candidate midpoint tuple, the preceding certificate provides all local support-induced graphs invariant under at least one qualifying P and their allowed P lists, using qP symmetry and edge orbits. For each such local graph, C and each qualifying deletion column c_v, enumerate every P that passes the count equations of section 1 and the exact degree relation on X:

    d_(P i)-d_i = (c_v+D_v)_(P i) - c_v(i),

where D_v is the signed discrepancy row on X. As in the previous reduction, cycle integration and its finitely many relative offsets (within ±2|X| suffices for ordered equality patterns) give the set of possible ordered full-degree-class patterns, each balanced against the two signed directions by the ordinary-deck degree neighbor-histogram identity. This formula retains the precise inactive binary entries and both signs of the omitted site.

For every distinct qualifying column c_v, choose one admissible P. All choices must use the same local induced graph, a common ordered degree pattern and one feasible system of exterior multiplicities. Repeated identical qualifying columns need only one representative: this relaxes, rather than strengthens, the true existence of actual permutations for every deletion. Check the two opposite shores separately, but with the same C. We do not require their separate exterior multiplicity assignments to come from one joint exterior table; this is another relaxation. In unequal cases use only the already established qualifying reflection on R. In double-four cases also use the reflection on L for any R omission that changes all eight L sites and has at most one invisible simple root unseen (the previous low mixed compression proves an exact pair of four-cycles and symmetric qP at any such omission; its proof uses only total changed support eight and unseen surviving R support at least four). All requirements are necessary for an actual deck mate.

The [exact combined certificate](fivec-paired-column-count-filter.js) performs these steps starting with the previous 1,800 coefficient tuples. It returns 872, of which only 64 have double-four leaves. The counts per ordered sizes are:

| R sizes | S | (2,4) | (4,2) | (4,4) |
|---|---:|---:|---:|---:|
| 2,2,2 | 0 | 168 | 168 | 28 |
| 2,2,2 | 2 | 168 | 168 | 0 |
| 4,2,2 | 0 | 20 | 28 | 0 |
| 2,4,2 | 0 | 20 | 20 | 36 |
| 2,2,4 | 0 | 28 | 20 | 0 |

The 64 double-four tuples all have H=M=2, G=2 or 4, S=0, equal leaf diagonal coefficients a=c, equal other-shore diagonal coefficients x=w, and y=z; all four invisible roots are simple, both leaf omissions and both pure h and h+g omissions see all four, and the pure-g mixed omission sees exactly two. Every exact cross-shore resolvent-difference row changes its entire opposite shore. The certificate explicitly checks these assertions about the 64 survivors.

## 3. The high mixed omission in the double-four remainder has exact two pure four-cycles

Let both leaves have size four and consider the preceding surviving geometry. The equal-diagonal midpoint blocks with equal off-diagonal coefficients (b=d and y=z) and H=M give orthogonal invariant planes for the invisible adjacency,

    V_-=span(f-k,r-g), V_+=span(f+k,r+g).

Indeed the two signed R directions have equal norms, and the symmetric Gram matrix has off-diagonal -G. The cross block pairs matching plus/minus lines nontrivially. At a pure-g mixed omission v, the projected coordinate belongs to the minus plane, and the unseen two roots comprise the plus plane, since all four roots are simple. Both eigenvectors in the unseen plane have nonzero projections onto its L and R lines, and r+g is nonzero at exactly the four H/M sites, all surviving.

The full resolvent-difference row at v is a common nonzero rational coefficient times f-k (up to the omitted sign), by its two-plane resolvent. The signed cycle restriction follows by summing the paired rational second-coordinate differences around each actual cycle: every signed restriction of f-k to that cycle belongs to K. Since it is supported on L, any nonzero restriction must contain an entire leaf. Thus each leaf occupies one actual non-involutory cycle, possibly shared with the other, and length at least four.

Use the exact cycle obstruction of [the both-high double-four theorem](RANK-FOUR-F4-DOUBLE-FOUR-BOTH-HIGH-CLOSURE.md), sections 2–3. For clarity its hypotheses and argument here are as follows. The reflected L plane has rank two; at most two unseen simple roots give residual skew rank at most four, so actual skew rank at most eight. The original unseen plane contains the pure L line f+k and the R line r+g with support four. Any nonzero residual skew range contains an original unseen vector whose L projection is nonzero on both leaves and whose R projection has those four sites.

- If both leaf cycles are exact separate four-cycles, the residual skew range on each is perpendicular to its original sign line (if signs alternate, they lie on the real eigenline; otherwise the reflection makes the quarter-turn symmetric). So a nonzero residual skew range contradicts the unseen vector's leaf projections. Residual symmetric, involutory outside.
- Otherwise rank six permits one eight-cycle on the leaves or two cycles of length 4 and 5/6. The reflection preserves each cycle block since it acts on whole leaves within cycles. The nonzero residual skew range has at most two outside-leaf sites, contradicting the four R sites of an original unseen eigenvector.
- At rank eight saturation puts L and both unseen eigenvectors in the actual skew range, and both unseen eigenvectors in the rank-four residual skew range. Therefore r+g lies in the actual skew range and f+k in the residual skew range. If leaves are separate neither cycle can be an exact four-cycle by the preceding residual sign-line restriction; both are length 5/6. All four R sites must occupy extra positions, hence both are six-cycles with two nonzero opposite r+g coordinates each. In an even cycle the skew range has zero sum on each parity class, so those two positions have the same parity; the four nonzero original leaf signs occupy one and three positions of the two parities, impossible to balance.
- For shared leaf cycle, a nine/ten-cycle alone cannot include all four R sites. The only other rank-eight case is exactly an eight-cycle on the leaves plus an external three/four-cycle. On the eight-cycle, qP has skew rank exactly two and its skew range contains f+k; moreover f,k are in the skew range of the eight-cycle. The [exact eight-cycle signed-placement obstruction](RANK-FOUR-F4-DOUBLE-FOUR-BOTH-HIGH-CLOSURE.md#3-exact-eight-cycle-obstruction) covers this precise situation with f+g relabeled f+k (648 parity-balanced placements, 256 rank-two skew cases, zero containing f+k). It uses no assumption on opposite-shore Gram beyond the unseen pure line and support already verified here.

Thus the high G omission, too, has the exact two pure four-cycles, preserves L, and has symmetric qP with involution off L. The argument does not need both mixed types to exist, only the described high unseen plane.

We may now add the G omissions (both signs) to the simultaneous column-multiset tests of sections 1–2. For this step it suffices to allow every P in the pair-of-four-cycles table including alternating cycles, a relaxation of the proved pure pattern. The same integer certificate reduces all 64 equal-leaf survivors to zero. This excludes the entire double-four 5c branch for arbitrary graph order and exterior; the previous filters alone did not exclude the high mixed omissions.

## 4. Unequal leaves: the mixed G omission always has exact quarter-turn, even if high

Write x for the size-four leaf, y for the tiny size-two leaf, t for its coupled R direction (r if x=f, g if x=k), and t' for the other R direction. Let epsilon=-d if x=f or -b if x=k, with the coefficients of the preceding midpoint basis; symmetry and leaf row bounds give epsilon in {0,±1}. Literal transposition of y realigns the second parent to A_2=Q_x A Q_x with discrepancy x odot s, s=t+epsilon y. At every active R omission the exact realigned row is proportional to x, nonzero by its leading term, and the scalar signed-cycle restriction forces the whole x leaf into one cycle. A low active omission (at most one unseen simple root) has exact four-cycle on x and symmetric commuting residual by the [unequal quarter-turn theorem](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md).

For high G, apply sections 1–2 of [the all-mixed unequal quarter-turn proof](RANK-FOUR-F4-UNEQUAL-ALL-MIXED-DECOUPLING.md). Its support hypotheses hold here: the unseen R projection lies on w=t+t' (the G evaluation has t'/t=-1), which is nonzero at all H/M sites, at least four. The unseen plane contains pure L line x+2y, because its L vector perpendicular to the visible Au's L line x-y has that direction. The span of x and the unseen plane contains y,w; these supports together with x have at least ten sites. The proof then excludes skew rank six by saturation and cycle/parity sums (an exact x four-cycle would make the residual skew range have no x entries, contrary to x+2y), rank four with one rotating unseen root by saturation requiring x and an eigenvector with at least four R sites (if exact x four-cycle, the residual eigenvector must additionally occupy the two y sites off x), and rank four with two rotating roots by combined support of x,y,w at least ten exceeding eight. At rank two only the exact x four-cycle occurs, and alternating x signs would give a residual skew range supported only on x, impossible by the unseen R component. Consequently the high G omission also gives the same exact quarter-turn and involutory outside permutation. No claim is made here that a high pure active type (zero t' evaluation) has this geometry.

## 5. When the pure active type is low, the exterior rank-two direction is an eigenvector

There is one pure active type (H if x=f, M if x=k) in addition to G. Suppose this pure type is low. Then every deletion in these two types has the preceding quarter-turn geometry. Use [the exact exterior correspondence and first moment](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md), now valid at both independent active directions. Let H_0 denote the adjacency on the complement of the four x sites, K_ext=span(y,t,t'), and p=(A z)_ext/2 for the fixed balanced degree contrast z on x. Then s,p have disjoint supports, p perpendicular to K_ext, and at every active matched omission the actual outside involution satisfies

    P_v s_-v=-s_v p_-v, P_v p_-v=-s_v s_-v.

The exact first moment gives constant integer alpha such that (H_0 s)_v=alpha s_v at all qualifying v. Since their two R evaluations are independent, H_0 s=alpha s+delta y for an integer delta. In terms of the midpoint coefficients,

    F_R t=alpha t+epsilon t',
    delta=G/2+epsilon(b_y-alpha),

where alpha is x if the large leaf is f or w if large leaf is k, and b_y is the tiny diagonal c or a respectively. Indeed the R part of H_0 y is -t', the tiny-leaf coefficient of H_0 t is -<t,t'>/2=G/2, and its y eigenline diagonal is b_y. Here and in the certificate midpoint x is a scalar coordinate, distinguished from the large signed vector x in prose.

We show delta=0 with a pure-versus-mixed version of the fixed binary-residual argument. Put F_0=(H_0-alpha I)p. From the actual outside correspondence and principal deletion,

    (F_0)_-v=P_v (a_v)_-v+delta u_v,  u_v=-s_v P_v y,

where a_v is the old binary H_0 adjacency column at v; u_v has one +1 and one -1. Away from its two nonzero sites F_0 entries are binary. At G omissions the two special entries are

    1/2+(delta-1/2) u_v,

since t'_v/s_v=-1. At pure active omissions the old incidence to the tiny leaf has equal values c_v in {0,1} (A y evaluation zero there), so the two special entries are

    c_v+delta u_v.

Call an integer entry bad if it is not 0 or 1. The same full F_0 vector is used for every omission.

If |delta|>=2, both kinds of card have exactly two bad survivor entries. If the full vector has three bad coordinates, every qualifying vertex must itself be bad, impossible since both types have at least two sites. If it has two, the same two bad values survive each omission. Their sum is one for mixed and 2c_v for pure, impossible. These exhaust the global counts.

If delta=+1, a mixed card has zero bad entries and a pure card one. The full count must be one, and all G omitted sites must be that unique bad coordinate, impossible since G>=2.

If delta=-1, a mixed card has two bad entries (-1,2) and a pure card one. Therefore the full bad count is exactly two, and every pure active site itself must be bad. The pure type has exactly two sites and those are the two bad values. For S=0 its two signs are opposite; their contribution to <t,F_0> is of magnitude three. On G, the entries of F_0 are binary and the balanced signed contribution has magnitude at most G/2<=2. All other support of t is zero. This contradicts F_0 perpendicular to K_ext (H_0 preserves K_ext and its perpendicular complement). For S=2, the previous reduction excluded all eight-site shores, so the R type sizes are (2,2,2). The two pure active signs are equal, and both G signs of t are opposite to them. From the [mixed first moment](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md#4-mixed-first-moment-and-the-second-moment-force-a-degree-quadratic) at all qualifying v, F_0(v)=C_0-alpha-d_v^{H_0} with constant C_0, since p_v=0. Thus pure active degrees in H_0 are C+1, C-2, where C=C_0-alpha; the G degrees belong to {C,C-1}. Their full degrees all add two, because every active incidence to x has two ones. The two types' full degree multisets are disjoint. But D I_d=0 and image(D)=K force signed t balance in each degree class, requiring equal degree multisets between the opposite-signed two-site types. Contradiction.

This proves delta=0 whenever the pure active type is low. Hence the active plane span(x,s) is invariant (and its orthogonal complement inside K), the realigned discrepancy has scalar quadratic pencil

    (Z-a_x)(Z-alpha)-||s||²,

and epsilon is nonzero because G/2>0. For high pure active type, neither the common first-moment equation nor delta=0 is imposed.

## 6. Counts and scope

The exact coefficient filter in the combined certificate applies the first moment F_R t=alpha t+epsilon t' when the pure active type is low, reducing the 808 unequal tuples to 280. Applying delta=0 under exactly the same qualification leaves 104 (88 pure-low, 16 pure-high). These are necessary local midpoint tuples only. The script outputs each of them and their visibility/support data. No tuple count is asserted to be a count of actual nonisomorphic deck mates, and no remaining tuple is claimed feasible.

The all-double-four branch is now excluded, including both high mixed and low alternatives. The remaining unequal branch consists of the 104 tuples with nonzero coupling epsilon; the 88 pure-low cases have the invariant active plane and rank-two scalar pencil just proved. The 16 high pure cases require separate actual cycle/row analysis. The previous scalar 5c closure and all other five-type closures remain unaffected. Full 5c, full corank four and general Kelly–Ulam remain open.

## 7. Reproduction, audit and attribution

The [standalone exact certificate](fivec-paired-column-count-filter.js) incorporates the preceding midpoint/degree-stage script, shared core cross matrices, signed-column count consistency, all qualifying deletion choices, the high mixed extension and the two unequal moment filters. Stages were run directly with exact integer operations; binary masks have at most eight bits, local induced adjacency uses at most 28 pair bits, exact Gram reflection uses integer numerator/denominator, and rank uses BigInt elimination. No numerical eigenvalue comparison, no graph-order search, and no bound imposed on exterior multiplicities or full adjacency. Ordered degree-class pattern intersection is only a necessary relaxation of exact degrees. Cross matrix choices preserve every signed row and column constraint; count constraints do not assume the actual outside permutation fixes the signed core. High mixed cycle reuse retains exactly the pure unseen line and support hypotheses from the earlier proof. The unequal moment transfer uses mixed high geometry only when t' is also nonzero; high pure active type is not silently treated as mixed. The pure delta proof uses actual same full vector on all omissions and ordinary-deck recovered degree-class balances.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a) for low signed rank classification, [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488) rooted generalized cospectrality, [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) retained low-corank routes (full proof unavailable), and [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposed distinct-response theorem. Direct primary-source search Dec 31 found its abstract but the full manuscript remains inaccessible; possible overlap, no validity or priority conclusion. These are self-audited restricted results, not independently reviewed. Keep on research pending consolidated review.
