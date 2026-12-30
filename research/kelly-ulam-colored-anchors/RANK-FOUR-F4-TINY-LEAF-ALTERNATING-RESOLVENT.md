# Alternating-line transfer obstruction for unequal F4 leaves

30 December 2026. Restricted partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The forced quarter-turn at qualifying deletions in the unequal-leaf 6e/5f branches yields rational identities simultaneously for two fixed exterior input vectors, not only degree moments. In particular the third balanced sign line on the four-site leaf must have nonempty even exterior support and must be genuinely visible to the exterior all-ones walks. A precise transfer determinant vanishes identically, and the same nonzero signed walk signal starts at every qualifying deletion. These are necessary constraints, not a full reconstruction theorem. Self-audited; no independent review or priority claim.

## 1. Third balanced sign line and its exterior motion

Keep [the exterior moment setup](RANK-FOUR-F4-TINY-LEAF-EXTERIOR-MOMENTS.md): x is the balanced four-site leaf, X its support, s=r+epsilon y is the signed invisible exterior vector in K_ext=span(y,l,k), and H is the exterior induced adjacency. The degree contrast z is fixed by the original full degree vector on X, and p=(Az)_ext/2. The old and realigned new graphs differ by x odot s. For every qualifying omission v in R, s_v=±1, the four-cycle C_v acts by C_v x=s_v z and C_v z=-s_v x, and its exterior involution P_v preserves H-v and sends s_-v to -s_v p_-v and conversely.

Let w be one of the two choices of the third balanced sign line on X: it is orthogonal to ones_X,x,z. It is alternating around C_v and C_v w=-w for every qualifying omission. We extend the four vectors on X by zeros elsewhere when they are used with A. Set

    t=(Aw)_ext/2,     c=(A ones_X)_ext/2.

The binary column classification shows that t_i is ±1 exactly on w-line columns and zero elsewhere, and c_i is 0, 1 or 2 according to the number of ones in a column (0, 2 or 4). The supports of s,p,t are pairwise disjoint. In particular t_v=p_v=0 at a qualifying omission. The exterior permutation must reverse w-line signs and preserve column counts, since switching at x affects neither the w-line nor the number of ones. Accordingly,

    P_v t_-v=-t_-v,   P_v c_-v=c_-v.

Moreover p,t,c and ones are perpendicular to K_ext. For p,t,c this follows by A-invariance of K-perpendicular: z,w,ones_X all belong to K-perpendicular and K_ext is supported outside X. Both K_ext and its perpendicular complement are invariant under H, so every H-resolvent pairing of s with p,t,c or ones vanishes. Taking sums of the exterior sign flip gives t^T ones=0, and the w-line count is even. As shown below, it cannot be zero.

## 2. Exact deleted-resolvent identities

Use a formal or complex resolvent variable Z and write G=(Z I-H)^(-1). Define

    a_v=e_v^T G e_v,
    S_v=s^T G e_v,  R_v=p^T G e_v,  W_v=t^T G e_v,
    Q=s^T G s-p^T G p,
    V=p^T G t.

For h equal to exterior ones or c, put

    L_h(v)=h^T G e_v,
    P_h=p^T G h,
    T_h=t^T G h.

For any full exterior vectors b,d, the bilinear resolvent on their survivor restrictions is exactly

    b_-v^T (Z I-H_v)^(-1) d_-v
       = b^T G d - (b^T G e_v)(d^T G e_v)/a_v.

This is the Schur-complement principal deletion identity: the corrected full matrix has zero row and column at v, so the formula holds even when b_v or d_v is nonzero.

P_v is an involution commuting with H_v. Its action on the restrictions of s,p,t,h, and the full resolvent orthogonalities noted above, give four identities:

    Q a_v = S_v² - R_v²,
    P_h a_v = (R_v+s_v S_v) L_h(v),
    T_h a_v = W_v L_h(v),
    V a_v = (R_v-s_v S_v) W_v.

The first comes from equal self-pairings of s_-v,p_-v. The second uses s_-v mapped to -s_v p_-v and h fixed; their full s,h pairing vanishes. The third uses t_-v negated and h fixed so the deleted pairing is zero. The fourth uses s_-v,t_-v mapped to -s_v p_-v,-t_-v respectively and the full s,t pairing vanishes.

Multiply the second and fourth identities and use the first and third to obtain, after canceling a_v² (nonzero rational function, leading 1/Z),

    P_h V + Q T_h = 0       for h=ones,c.

This equality holds in the full exterior resolvent, independent of v. It requires only existence of at least one qualifying deletion, established previously for both unequal-leaf orientations. No assumption on simple full or exterior spectrum is made.

In particular,

    P_ones T_c-P_c T_ones=0,

because Q is not identically zero: ||s||²-||p||²=1 from the exterior correspondence, so Q has leading Laurent coefficient 1/Z. This is a rank-one constraint on the rational transfer from the two fixed inputs ones,c to the two signed outputs p,t.

## 3. The alternating signal cannot vanish

The leading coefficients of P_ones and P_c are both 1/Z: p^T ones=1 from the previous correspondence, and c equals one on every p site. Thus both functions are nonzero.

Suppose T_ones is identically zero. The rational identity with h=ones and nonzero P_ones forces V identically zero. The identity with h=c and nonzero Q then forces T_c identically zero. Laurent expansion gives

    t^T H^j ones=t^T H^j p=t^T H^j c=0  for every j>=0.

Also t is in K_ext-perpendicular, so t^T H^j s=0. We show this is incompatible with the original walk corank hypothesis.

The adjacency on X is circulant under C_v. In particular its alternating line w is an eigenvector of that induced adjacency; equivalently the two-dimensional eigenspaces of the four-cycle are invariant under the induced adjacency, and the alternating line is its one-dimensional -1 cycle eigenspace. The coupling from normalized X basis (ones_X/2,x/2,z/2,w/2) to the exterior is exactly (c,-s,p,t). For x this uses the forced old x-line incidences, and for the other vectors it is their definition. Therefore the subspace of the full coordinate space spanned by extended w and the extended exterior vectors H^j t, j>=0, is A-invariant. Indeed A w belongs to span(w,t), and the X component of A(H^j t) can lie only in the w direction by the four orthogonalities against c,s,p. The exterior component is H^(j+1)t. All these spanning vectors are orthogonal to the full ones vector by the displayed vanishing pairings and balance of w. By symmetry of A, any invariant subspace orthogonal to ones belongs to the invisible space K.

But w is a nonzero vector in K-perpendicular (orthogonal to x and all K_ext vectors), contradiction. This proves T_ones is not identically zero, including the possibility t=0. Consequently V and T_c are also nonzero rational functions, by the same identities and P_c, Q nonzero. In particular the w-line pool is nonempty and has positive even cardinality.

## 4. Uniform signal and invisible-root zeros

The third deleted-resolvent identity with h=ones now says

    W_v = T_ones a_v/L_ones(v)

for every qualifying v. Both a_v and L_ones(v) have leading Laurent term 1/Z. Thus W_v is nonzero at all qualifying v and has exactly the leading term of T_ones. Let j0 be the smallest nonnegative integer with t^T H^j0 ones nonzero. It exists by section 3 and is at least one since t is balanced. Then every qualifying v satisfies

    (H^j t)_v=0 for 0<=j<j0,
    (H^j0 t)_v=t^T H^j0 ones != 0.

In particular no qualifying v can be disconnected in H from the alternating-line support. More generally any proposed exterior in which the signed signal from that pool cancels to every walk length at even one qualifying site is impossible.

There is also a pole obstruction: if theta is an eigenvalue of H|K_ext with nonzero projection of s and is not an eigenvalue of H|K_ext-perpendicular, Q has a simple pole at theta with strictly positive residue. Every P_h,V,T_h is analytic there by the complementary invariant subspace. The identity P_h V+Q T_h=0 then forces

    T_ones(theta)=T_c(theta)=0.

This condition is only asserted at roots exclusive to K_ext and seen by s; if a root is shared across the two invariant spaces the cancellation analysis is different.

## 5. Audit and scope

The signed permutation acts on the fixed three leaf lines, with the third alternating sign reversed independent of which of the inverse quarter-turns occurs. The exterior c vector is fixed by every relevant deleted permutation, not inferred to be fixed by a full exterior automorphism. All pairings use exact principal deletion with the row and column contribution removed, including for h_v nonzero. The rational determinant follows without dividing by a possibly zero transfer other than the nonzero a_v or Q. The nonvanishing argument uses the original A-invariance of K, not a claim that exterior all-ones walk rank equals its K_ext-complement dimension. It explicitly constructs an otherwise invisible full subspace containing w; w cannot belong to K. Leading coefficients for a_v and L_ones(v) establish the walk-order statement even if other eigenvalues are repeated. The exclusive-root conclusion follows by positivity of spectral measure and excludes shared roots.

This is a new obstruction for arbitrary exterior and order in the unequal-leaf nonscalar remainder; no closure of that remainder or of the larger conjecture is claimed. Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a) and earlier [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited; retained proof unavailable. Renewed primary-source review included [Dufresne et al. arXiv:2604.16567](https://arxiv.org/abs/2604.16567) and [Sciriha–Borg](https://doi.org/10.1016/j.laa.2023.08.009). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) claims an all-distinct-walk theorem, with full proof still inaccessible, while this unequal-leaf branch contains a repeated pair. No exact earlier alternating-line transfer constraint found in bounded review. No priority guarantee or independent review. Retain on research.
