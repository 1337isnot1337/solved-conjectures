# Four-site bound for both pure leaves of the F4 reflection cores

30 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and full-rank discrepancy of F4 type 6e or 5f, each of the two pure leaf supports has at most four sites. Thus a nonisomorphic candidate has leaf sizes (2,4), (4,2), or (4,4), with arbitrary other support and exterior. This sharpens the previous bound of eight on one large leaf when the other is tiny, without assuming a scalar pencil. Not a full reconstruction theorem. Self-audited, no independent review, formal verification or priority claim.

## 1. A rank-one realignment when one leaf is tiny

Use the [leaf midpoint theorem](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md) and [leaf-pair support bound](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md). The common invisible space is the orthogonal sum of disjoint-support shores L=span(f,g), R=span(l,k), with f,g disjoint balanced signed leaf vectors. The R types are pure k, pure l and both l±k in 6e, or pure k and both l±k in 5f. Both mixed types exist. The midpoint F preserves L,R and

    D=A'-A=f odot l+g odot k,

where odot is the symmetric dyad. The cross block is invertible as a map between the two-dimensional shores, so the reflection negating either shore conjugates A to A'.

If both leaves have size two this shore reflection is literal, and if both have size at least four the preceding support theorem already proves both sizes equal four. It suffices to consider a tiny two-site leaf y and the other leaf x of positive even size at least six. Thus (x,y)=(f,g) or (g,f). Write r=l if x=f and r=k if x=g.

The reflection Q_y negating y is the literal transposition of its two sites. The realigned parent A_2=Q_y A' Q_y is equal to Q_x A Q_x, where Q_x is the orthogonal reflection negating x. Its difference from A has the form

    D_2=A_2-A=x odot (r+epsilon y)

for epsilon in {-1,0,1}: the original x-r dyad remains, the y-other-shore dyad is canceled, and the midpoint coupling between the two leaves is negated by the new reflection. Since both parents are simple and x,y,r have disjoint supports, that extra coefficient is an integer of magnitude at most one. We do not assume that r+epsilon y spans an invariant plane with x.

The full resolvent difference E_2-E=Q_x E Q_x-E is supported on the cross terms between x and the other three directions inside K. Those directions vanish on supp x, while x vanishes off that support. Hence its diagonal is zero at every site, and the full ones-response also agrees (Q_x fixes the walk space). In particular for any v on either mixed type, the row of E_2-E is a scalar rational function times x, nonzero already from its leading adjacency coefficient since r_v is ±1. The literal Q_y fixes every such v, so the original matching of ordinary cards still gives an isomorphism between A-v and A_2-v. The full diagonal and ones-response comparisons needed for paired points therefore hold after this realignment.

## 2. All x sites lie in a single actual cycle

At a matched mixed omission v, let U be an actual survivor permutation between these cards. The exact rational paired-point quantities of [the repeated-pair path proof](RANK-FOUR-F4-MIXED-SINGLETON-DECOUPLED-CLOSURE.md), section 2, are valid. At every site the difference in the second coordinate is a common nonzero rational multiplier times x_i lambda_i, where lambda_i is the full ones-resolvent response. It vanishes off supp x.

Take any actual permutation cycle of U (including any unchanged points it contains). Summing the new and old second coordinates on that cycle yields

    sum_{i in cycle intersect supp x} x_i lambda_i=0.

By Laurent expansion, the signed restriction of x to this cycle belongs to K. Since it vanishes outside supp x, it is a scalar multiple of x: the other leaf and the whole opposite shore have disjoint supports. Thus any actual cycle meeting supp x contains the entire supp x. All x sites consequently belong to one actual cycle, of length at least |supp x|. This does not require uniqueness of every other response, and uses the actual permutation rather than an arbitrary compressed matching. In particular an even x of size at least six contributes skew rank at least four.

## 3. Large leaves force two unseen simple invisible roots at every mixed omission

Let u=P_K e_v be the nonzero projected omitted vector in R. Because the original adjacency restriction has invertible cross block between L,R, every invisible eigenspace projects injectively into each shore, has dimension at most two, and a doubled eigenspace is visible at v (its projection spans R). Also u cannot itself be an eigenvector, because its cross-shore image is nonzero. It therefore sees at least two distinct invisible roots. Let b(v) count the unseen simple invisible roots at v; b(v)<=2.

The realigned conjugator Q_x fixes v and is rank one away from the identity on survivors. Factor any actual U=qB with q=Q_x restricted to the card, B orthogonal commuting with the old card and fixing its walk space. The [apex dimension bound](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md), section 4, gives rank(B-B^T)<=2 b(v): only an unseen simple invisible root can have an invisible card eigenspace of dimension two, while all other such eigenspaces have dimension at most one. Hence

    rank(U-U^T) <= 2+2 b(v).

If |supp x|>=8, its one actual cycle in section 2 contributes skew rank at least six, forcing b(v)=2.

If |supp x|=6, suppose b(v)<=1. The six-site cycle forces rank at least four, so rank is exactly four and b(v)=1. The actual cycle must have length exactly six, because a longer cycle contributes skew rank at least six. No other non-involutory cycle is possible. In particular the entire skew range N of U is supported on supp x.

Equality in the rank sum

    U-U^T=(q-I)B-B^T(q-I)+(B-B^T)

forces rank(B-B^T)=2 and its range inside N. That skew range must be the full two-dimensional invisible card eigenspace of the unique unseen simple invisible root. It contains the survivor restriction of a nonzero original invisible eigenvector phi at that root, since phi_v=0 and the full invisible eigenvector restricts to an invisible card eigenvector with the same eigenvalue. But phi has nonzero R projection by injectivity of the original invisible eigenspace projections onto either shore. As phi_v=0, that R component survives the deletion. This contradicts N being supported solely on x. Thus b(v)=2 also for x of size six.

We have shown that any remaining x of even size at least six would force b(v)=2 at **every** mixed omission, with no scalar or repeated-root hypothesis.

## 4. Both mixed types cannot have two unseen roots if the leaf sizes differ

We recall the exact two-root separation in [leaf-pair support bound](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), section 3. Take v_+ of mixed type l+k and v_- of type l-k, multiplying u_+=P_K e_{v_+}, u_-=P_K e_{v_-} by their harmless site signs so that

    (l^T u_+, k^T u_+)=(1,1),
    (l^T u_-, k^T u_-)=(1,-1).

They span R. If b(v_+)=b(v_-)=2, the four-dimensional invisible space has four distinct simple roots, with exactly two visible at each of the two omitted projections. No invisible eigenvector is orthogonal to both u_+,u_-, since its projection into R is nonzero. Hence their two visible root sets are disjoint and cover all four roots. The corresponding two invariant planes V_+,V_- are orthogonal and contain u_+,u_-, respectively.

Since u_+,u_- are orthogonal and span R, the R component of A u_+ is parallel to u_+ (its component along u_- vanishes by invariance and orthogonality); similarly for u_-. Subtracting these parallel terms gives the L components of A u_+,A u_-, exactly -(f+g)/2 and -(f-g)/2, from the original cross block -D/2. They therefore belong to the orthogonal invariant planes V_+,V_-. Their inner product is zero, implying

    ||f||²=||g||².

But in our remaining branch y has two sites and x at least six, contradiction. Thus neither may exceed four. This final step uses the original A and original shore decomposition, not an unjustified invariance of the new rank-two discrepancy plane.

For 5f there is also the earlier independent contradiction u_+ orthogonal to u_- would require ||l||²=||k||², although the nonempty pure k type and absent pure l type make the latter larger. The leaf-size contradiction suffices for both cores.

## 5. Audit and boundary

The rank-one realignment uses only the literal tiny leaf swap and matched mixed deletions it fixes. Diagonal resolvent equality follows from the disjoint pure x support and the whole remaining invisible space; no scalar quadratic is assumed. Each actual cycle's signed restriction is forced by exact paired-coordinate sums with its unchanged participants retained, not by an arbitrary graph-isomorphism claim after compression. The rank-four equality for a six-site cycle must be exact, and the unseen-root vector retains its nonzero opposite-shore component because its omission coordinate is zero. The last two-root separation concerns original eigenvectors and both independent mixed projections; equality of leaf sizes follows without requiring l,k orthogonal. The conclusion is a support bound uniform over all graph orders and arbitrary exterior.

Underlying signed classification [Stanić, Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a), prior [ProofAtlas low-corank research](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited, full retained proof inaccessible. Renewed source search reconfirmed [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct-walk claim, full proof not located. The new exclusion uses a tiny repeated-response leaf and hence is outside that advertised distinct-response scope. No proof-validation or priority claim; bounded source search. General Kelly–Ulam and both nonscalar reflection cores remain open (all scalar and mixed-singleton 5f cases previously closed). Retain on research pending independent review.
