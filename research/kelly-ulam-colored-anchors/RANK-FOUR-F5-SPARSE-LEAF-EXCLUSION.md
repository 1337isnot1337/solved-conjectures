# The repeated two-site leaf branch of the residual maximal F5 ambiguity is impossible

28 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Following the [F5 decoupling](RANK-FOUR-F5-DECOUPLING.md) and [active-core bound](RANK-FOUR-F5-ACTIVE-CORE-BOUND.md), we exclude the residual F5 discrepancy when its leaf type has size two. The proof transposes the repeated leaf pair, retaining actual card matching only at omitted vertices fixed by that transposition. It then uses rank-two paired-fingerprint reciprocity, with a separate proof that compressed four-cycles have common degree-determined orientation. No ordinary-deck alignment at the two relabeled leaves is presumed. The four-site leaf case remains open. Arbitrary unchanged exterior permitted. Self-audited, independent review/formal verification absent, no priority claim.

## 1. Setup and safe partial realignment

The prior F5 proofs yield signed columns f,h,k,g of K with eight row types

    g, k, h-k, h-g, h, h+g, h+k, f.

They are pairwise orthogonal, and the discrepancy is decoupled:

    D=f odot h+k odot g,
    T=f odot h/p+k odot g/q,   p!=q.

The two coordinate planes are invariant for both adjacencies, and odot denotes uv^T+vu^T. Both k,g have exactly four nonzero entries on disjoint supports X=supp k, Y=supp g. Each h±k and h±g type is singleton; pure k,g each have size two. All entries of the three non-leaf columns are 0 or ±1 and each column is orthogonal to full ones. Full response repeats can occur only in f if its support consists of two opposite signed sites. This follows from the row geometry: every K vector not a multiple of f is nonzero on at least three types.

Assume |supp f|=2. The transposition of these two opposite-sign sites is the orthogonal reflection Q_f negating f and fixing f^perp. Put A''=Q_f A' Q_f. Since the f,h plane's switch is conjugation by Q_f and the k,g plane is orthogonal, the first switch is undone, giving

    A''-A=k odot g,
    E''-E=k odot g/q=κ(k odot g),  κ=1/q!=0,

where E=(zI-A)^(-1), E''=(zI-A'')^(-1). These identities are on the full coordinate space, with the same common all-ones walk space and invisible space K. In particular the matched full diagonal functions a_i=E_ii=E''_ii and ones responses lambda_i=1^T E e_i=1^T E'' e_i are equal at every label, because the displayed resolvent difference vanishes on the diagonal and annihilates ones.

For each v in X union Y, the original matching gives A_{-v} isomorphic to A'_{-v}; the transposition of the leaf pair fixes such a v and restricts to an actual permutation of its survivors, giving A_{-v} isomorphic to A''_{-v}. This is all the aligned card matching needed. We make no claim that the two leaf deletions remain matched by their original labels.

## 2. Force two adjacent degree levels in each four-site support

At v in h+k or h-k, a mixed site in X, the previous F5 proof established simple invisible card eigenspaces of the old A card: all simple full invisible eigenlines have nonzero evaluation there (h and k nonzero), and any shared double eigenvalue has nonzero projection because its original rank-four projection difference is invertible. Apex zero-extension then gives invisible card dimensions at most one. This fact is about A, so is unaffected by the relabeling of the other parent.

After relabeling, orthogonal reflection Q_g on g alone conjugates A to A'' and fixes this v, since X and Y are disjoint. It has rank of motion one. Any actual card isomorphism U between the now matched cards has U=Q_g B on survivors, with B orthogonal, commuting with the old card and fixing its all-ones walk space. Since every invisible card eigenspace is simple, B is symmetric. Thus

    U-U^T=(Q_g-I)B-B(Q_g-I),
    rank(U-U^T)<=2.

Its changed paired-fingerprint support is exactly Y, all four full responses there distinct. Compressing actual cycles through unchanged pairs yields no one- or two-cycle on Y (distinct full fixed-line slopes and different old/new points). Since the common rational difference coefficient κ applies, every compressed cycle has even length by summing its signed changes. Hence a single compressed 4-cycle contains Y. Rank skew at most two forces an actual cycle of length exactly four on Y, without extra vertices.

The rank bound is attained; saturation of the two rank-one terms in the skew identity forces range(Q_g-I)=span(g) into the two-dimensional skew range on that actual four-cycle. This means the two opposite g entries on the cycle are negatives, since every element of the skew range of a 4-cycle has opposite-negated coordinates.

Let d_i be full degree at i. The matched full degrees at every label agree by the equal lambda expansion. For the actual changed four-cycle, the local degree transition gives

    d_i-d_{U i}=-(s_i+s_{U i})/2,  s_i=k_v g_i.

Opposite changed signs negate, so applying this twice gives full degrees differing by one between opposite positions. The old/new local degree histograms agree within that cycle, and cancellation/telescoping of the signed local counts forces balance of g signs separately at each full degree. Thus each of the two opposite pairs must share the same adjacent two-degree band, with opposite sign orientation at the lower degree; equivalently the whole four-site support Y has one positive and one negative g sign at each of its two adjacent full degrees. By using a mixed h±g omission in Y and reversing k,g, U similarly forces the identical two-adjacent-degree property on X.

No such simplicity of invisible cards is asserted at the pure k or pure g omissions. It is unnecessary for the next step.

## 3. All affected deletions have the same normalized compressed four-cycle

Fix any v in X, pure or mixed. The realigned A,A'' cards match because the transposition fixes v, and the changed paired support is exactly Y. Each full response on Y is distinct (including from the outside leaf repeat). For the paired local coordinates set

    s_i=lambda_i/lambda_v, t_i=E_vi/a_v,
    r_i=s_i-t_i, w_i=a_i/a_v+s_i^2-2s_i t_i.

The new pair uses t'_i=t_i+κ k_v g_i/a_v. Both old/new points at i are on its fixed line w=2s_i r+a_i/a_v-s_i^2. The actual card matching followed by compression through unchanged points therefore gives a permutation of Y matching its old to new pair occurrences. No compressed one- or two-cycle is possible, and summing the r differences gives each cycle equal numbers of g signs ±1. There are four sites only, so this is one 4-cycle, with no claim about its actual exterior migrations. Moreover the deleted card's all-ones response at i is lambda_v r_i by the inverse deletion identity. Equality of paired points along a compressed edge therefore implies equality of its local degree, by the Laurent coefficient of that card response. This justifies using the same degree transition formula even for compressed edges, where the original U traversed unchanged exterior sites.

With the two-degree band from section 2, label the sites in Y by L+,L-,H+,H- where L,H are the lower/upper full degrees, H=L+1, and signs of g are indicated. For k_v=+1, old local degrees in that order are L,L-1,H,L and new ones L-1,L,L,H. The only compatible normalized 4-cycle is

    rho=(L-,L+,H+,H-),

since L- must go to L+, H+ must go to H-, and avoiding two-cycles forces the remaining two edges. For k_v=-1 the unique compatible cycle is its inverse. Thus normalizing by inversion when k_v=-1 yields the same cycle rho for **every** omitted vertex in X. The identical argument gives a common normalized cycle sigma on X for every omitted vertex in Y.

Each compressed cycle also satisfies its signed full walk sum. Summing the w differences around it gives zero total, and since w_i-w'_i=2s_i κ k_v g_i/a_v, we obtain sum_{i in Y} g_i lambda_i=0; likewise sum_{v in X} k_v lambda_v=0. These identities also follow directly from the signed columns in K. The key point is the exact common cycle orientation across all four omissions, derived despite the unknown pure-site card multiplicity/exterior.

## 4. Reciprocity contradiction on the two four-site supports

We give the needed algebra, following [the ordinary corank-two reciprocity proof](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md), section 4. This part uses only the paired fingerprints and common cycles just established, not a bound on the total invisible dimension or matching of every parent deletion.

Work over real rational functions in z. With theta_v=a_v/lambda_v^2 and D_ij=(a_i-a_j)/(lambda_i-lambda_j) for two distinct Y sites, the intersection of their fixed local lines has r-coordinate satisfying

    a_v r_ij=(lambda_v/2)
      [theta_v(lambda_i+lambda_j)-D_ij].

The old point at i and its successor's new point coincide at that intersection, and the new point at i is the intersection with its predecessor. Taking the difference and normalizing by the omitted sign yields

    theta_v L_i-M_i=2κ g_i/lambda_v,
    L_i=lambda_{rho i}-lambda_{rho^-1 i},
    M_i=D_{i,rho i}-D_{i,rho^-1 i}.

These are exact identities for every v in X and i in Y. All denominators are nonzero: responses have leading 1/z and distinct response functions within either support.

Taking two distinct omitted v,v' in X, whose lambda differ, their theta values must differ by the displayed equation (otherwise κ g!=0 forces equal lambda). Subtract to obtain L_i=b g_i with b nonzero. Substituting yields M_i=c g_i with c independent of i. Put C=c/b and B_X=2κ/b!=0. The adjusted secants D_ij-C(lambda_i+lambda_j) are constant, denoted B_Y, along all edges of rho, because their forward-minus-backward differences vanish at every vertex. Integration along the cycle gives

    a_i=A_Y+B_Y lambda_i+C lambda_i^2  (i in Y),
    a_v=B_X lambda_v+C lambda_v^2      (v in X).

Now fix i in Y and use its reverse normalized four-cycle sigma on X. Its adjusted secants have constant B_X by the second formula. Its row equation becomes

    (theta_i-C)(lambda_{sigma v}-lambda_{sigma^-1 v})
        =2κ k_v/lambda_i.

Thus D_i=lambda_i(theta_i-C) is nonzero. Averaging the intersection abscissae for the two local points expresses the average full resolvent entry F_vi=((E+E'')/2)_vi in both directions. Write N_Y(i)=lambda_{rho i}+lambda_{rho^-1 i} and N_X(v)=lambda_{sigma v}+lambda_{sigma^-1 v}. The forward formula is

    F_vi=C lambda_v lambda_i+(B_Y lambda_v)/2
                   +(B_X/4)(2lambda_i-N_Y(i)).

Indeed substitute the adjusted secant relation in the average of the two intersection abscissae, then use F_vi=a_v(lambda_i/lambda_v-(r_i+r'_i)/2). The reverse formula, using its adjusted secants and D_i, is

    F_iv=C lambda_i lambda_v+(B_X lambda_i)/2
                   +(D_i/4)(2lambda_v-N_X(v)).

Since F is symmetric, equality gives

    D_i N_X(v)=2(D_i-B_Y)lambda_v+B_X N_Y(i).

For two opposite vertices v,v' of sigma, their neighbor sums N_X coincide and lambda_v,lambda_v' are distinct. Subtraction therefore forces D_i=B_Y!=0. The equation says N_X is constant on all X. On a four-cycle this gives equality of the sums of lambda on opposite pairs. The independent signed k sum on X, with signs opposite at opposite positions (unique normalized cycle), gives equality of the two other pair sums (one member from each opposite pair on each side). Together these equalities force two of the four lambda functions equal. For example if cycle signs are ++--, the equalities are lambda_1+lambda_3=lambda_2+lambda_4 and lambda_1+lambda_2=lambda_3+lambda_4, giving lambda_2=lambda_3. The other sign orientation is the same argument after reversing/rotating. This contradicts their distinctness.

The rank-two remaining switch after transposing the leaves cannot meet the actual aligned card conditions at X and Y. Thus the original full F5 discrepancy with a two-site leaf type is impossible. In particular its previously allowed repeated-response branch is excluded. Only the four-site leaf case of the decoupled F5 core remains.

## 5. Scope and audit

This argument avoids assuming that the global leaf relabeling preserves the original matching at those two leaf deletions. It preserves every needed k/g deletion because their labels are fixed, and their full matched diagonal/ones functions are explicitly unchanged. At the two types of mixed omissions the old-card simple invisible spectrum is already proved independently; saturation of the actual rank-one reflection's skew bound forces opposite signs, hence adjacent degree bands on both four-site supports. Pure-support card multiplicities are not restricted: compressed matching retains local degree equality through the rational card response lambda_v r_i and has a unique degree-compatible normalized cycle. The reciprocity formula uses these compressed relationships and full symmetric resolvent entries only. There is no assumption that an arbitrary compressed cycle is itself a graph isomorphism, nor that individual switch component preserves the complete original deck. The exterior and all graph orders are allowed.

The F5 signed core is credited to [Stanić, 2026, Figure 1 and Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). The low-corank checkerboard and paired-card routes are credited to [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) with inaccessible retained full argument and general open status. The current bounded direct prior-art review did not locate an exact prior F5 sparse-leaf exclusion or accepted general resolution. No priority, independent review or formal verification claim. The F5 four-site leaf branch, other signed discrepancy cores and unrestricted Kelly–Ulam remain open. Keep on research.
