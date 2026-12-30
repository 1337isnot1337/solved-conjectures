# The exceptional 6f pencil is impossible: a regular two-plane rotation

30 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last nonscalar three-root pencil in the proper connected signed discrepancy 6f (F4:012467 in the [ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md)) forces a real regular orthogonal conjugator of rank two away from identity at an h-k deletion. All three invisible roots are visible there, so the commuting card residual is symmetric. The actual permutation has skew rank at most four. The bound on its non-involutory sites, together with the exact integer pencil constraints including possible repeated walk responses, reduces the only remaining unsigned profiles to two. At each, skew-rank saturation would require nine coordinates in a skew range supported on at most eight. This contradiction closes the nonscalar branch; with the earlier scalar closure, **the entire 6f type is excluded for nonisomorphic ordinary-deck mates of common walk corank four and rank-four discrepancy**. Arbitrary exterior and total graph order. This is not a full corank-four or general reconstruction theorem. Self-audited only, no independent review or priority claim.

## 1. The remaining exceptional parameters

Use [the 6f scalar-or-exceptional pencil dichotomy](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md), including its section 6a. The scalar case has been closed in [three matched labels suffice](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-TINY-RECIPROCITY.md). For any surviving nonscalar pair A,A', let K be their common four-dimensional invisible space, D their rank-four discrepancy, and let f,h,k,g be the signed columns with the following six projective types and positive unsigned sizes:

| Type | g | k | h-k | h+g | f | f+k |
|---|---|---|---|---|---|---|
| Size | a | b | m | n | e | j |

A vertex has the displayed row evaluation or its negative. Exterior rows are zero. Write l=h-g, y=k+h-g and z=f-k-h (the last z is a vector, not the resolvent variable). The exact remaining resolvent pencil, with variable Z, is

    T(Z)=h odot y/((Z-rho)(Z-alpha))
           +l odot z/((Z-rho)(Z-lambda)),

where x odot y=x y^T+y x^T, rho is a double invisible eigenvalue and alpha,lambda are distinct simple ones. The three roots are distinct integers. The two pairs of factors (h,y) and (l,z) are each perpendicular. Old and new unit simple eigenvectors may be written respectively

    u=A_1 h+B_1 y,       u'=A_1 h-B_1 y,
    v=A_2 l+B_2 z,       v'=A_2 l-B_2 z,

where the four coefficients are nonzero, and u,v and u',v' are orthonormal pairs. Their respective two-dimensional orthogonal complements inside K are the old/new rho eigenspaces. The binary midpoint and spectral constraints proved in section 6a of the pencil dichotomy give

    a>=m,    n>=m,     b=an/m,
    a e != n j,
    alpha-rho=-sigma (a+b+n+m+m j/a)/2,
    lambda-rho=-sigma (a+b+n+m+m e/n)/2,

where sigma is +1 or -1. In particular both displayed separations are integers. We use only these necessary unsigned constraints and the exact eigenvector and resolvent pairs.

## 2. A regular two-plane conjugator at an h-k omission

Choose any actual vertex w of the nonempty h-k type, with its actual sign. The vectors y,z both vanish at w, while h,l have nonzero evaluations of that same sign. Define the two-dimensional plane S=span(y,z) inside K.

The simple eigenvector differences u'-u=-2B_1 y and v'-v=-2B_2 z are linearly independent and lie in S. Thus the projections of u and u' onto S-perpendicular agree, and likewise for v,v'. Since the respective full eigenvector pairs are orthonormal, subtracting the matching projected Gram contributions on S-perpendicular shows that the projections of u,v onto S and those of u',v' onto S have equal Gram matrices.

The old two projections form a basis of S: otherwise some nontrivial linear combination of them would vanish, and equality of the Gram matrices would force the same combination of the new projections to vanish. Subtracting would give a nontrivial relation of the independent differences u'-u and v'-v. Hence the unique map on S taking the two old projections to the two new projections is orthogonal on S. Extend it by the identity on S-perpendicular in the full coordinate space, and call the resulting regular orthogonal matrix Q. Then

    Q u=u',     Q v=v',     rank(Q-I)=2,
    im(Q-I)=S.

The rank and image follow because the two independent differences are in the image, whose dimension is at most two. The matrix Q preserves K and is identity on K-perpendicular. It maps the double rho eigenspace to its primed counterpart by orthogonal complementation. Therefore Q A Q^T=A'. It fixes ones since S lies in K, and fixes e_w because y_w=z_w=0. This produces a regular orthogonal conjugator for the two actual deleted matrices at w. It does not require Q to be symmetric or rational; neither property will be used in the skew bound.

## 3. Every invisible root is visible at w

The simple u and v evaluations at w are nonzero, since y_w=z_w=0 and h_w=l_w is its nonzero sign. Therefore alpha and lambda are both visible at the omitted coordinate.

The double rho eigenspace is visible as well. Suppose its projection of e_w were zero. By equality of the full aligned diagonal resolvents, the rho projection of e_w in the primed invisible eigenspace would also be zero: their diagonal squared projection norms agree (the unchanged K-perpendicular contribution cancels). Thus P_K e_w would belong to both span(u,v) and span(u',v'). These two planes have zero intersection. Indeed the four displayed eigenvectors span h,y,l,z, which are independent since h,l span h,g, y adds an independent k component and z adds an independent f component. Their union therefore spans the whole four-dimensional K. Since w has a nonzero signed row, P_K e_w is nonzero. This contradiction proves rho is visible.

Now let U be any actual permutation matching the old and new ordinary cards at w, and let q be the restriction of Q to the survivor coordinates. Put B=q^T U. It is orthogonal, commutes with the old card and fixes its ones and full card walk space. By the apex zero-extension multiplicity bound used in the [6f scalar support theorem](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-SUPPORT.md) and preceding rank-four card arguments, all invisible eigenspaces of the old card have dimension at most one: the visible full doubled rho root contributes at most one, the visible simple roots no more than one, and any other card-invisible eigenvalue at most one. Therefore B acts trivially on the card walk space and by signs on the remaining one-dimensional invisible eigenspaces, and is symmetric.

Because Q need not be symmetric, retain the correct transpose in the rank expansion:

    U-U^T=(q-I)B - B^T(q^T-I)+(B-B^T).

The last term vanishes. Hence rank(U-U^T)<=4, and at equality the image of U-U^T contains im(q-I)=S restricted to survivors. This follows by rank saturation: the first two terms each have rank two, and equality forces their sum's image to equal the sum of their images.

A permutation cycle of odd length r contributes skew rank r-1, and of even length r contributes r-2. Thus at skew rank at most four the union of actual cycles of length greater than two has at most eight sites (each nontrivial cycle length is at most twice its skew rank). At rank at most two that union has at most four sites. The skew image is supported inside this union.

## 4. Count changed sites without assuming global distinct responses

At w the exact rational discrepancy column has the signed direction

    T(Z)e_w = sign(w) (kappa_alpha y+kappa_lambda z),

where kappa_alpha=1/((Z-rho)(Z-alpha)) and kappa_lambda=1/((Z-rho)(Z-lambda)). These are nonzero and unequal rational functions. On the six projective types the vector pairs (y,z) have evaluations

| Type | g | k | h-k | h+g | f | f+k |
|---|---|---|---|---|---|---|
| y | -1 | 1 | 0 | 0 | 0 | 1 |
| z | 0 | -1 | 0 | -1 | 1 | 0 |

Thus precisely the five types other than h-k change at this omission: even on pure k their coefficient is the nonzero difference of the two rational factors. The number of changed sites is a+b+n+e+j, and S has exactly this same coordinate support.

By ordinary paired-point matching, every changed site whose full walk response is unique among full vertices must lie in an actual permutation cycle of length greater than two. A fixed point cannot match different old/new paired points. A transposition between differing full responses would require both changed points to be at the unique intersection of the two distinct fixed-slope lines, which would make the old and new paired points of the changed vertex equal. This is the same argument used in the earlier [F4 active-support bounds](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), independent of a scalar-pencil assumption. Consequently the skew rank bound above allows at most eight such individually unique changed sites.

It remains essential to account for all possible repeated responses, including the singleton types. A repeat of two full labels i,j is exactly e_i-e_j in K, because K is the orthogonal complement of the full walk vectors. No repeat from a changed core site to an exterior site is possible since K vanishes on exterior coordinates. For a general vector of K, write its coefficient vector as (F,H,C,G) in the f,h,k,g basis. Its six row evaluations, before the actual row signs, are

    G, C, H-C, H+G, F, F+C.

If C!=0, the pure k type is nonzero, at least one of F,F+C is nonzero, and at least one of G,H-C,H+G is nonzero (otherwise G=0,H=C,H=0, contradiction). Such a vector is supported on at least three types. If C=0, the last two values are both F, and any nonzero pair (G,H) yields at least two nonzero values among G,H,H+G. Thus a nonzero K vector on at most two types must be supported either on the pair f and f+k or on a pair within g,h-k,h+g. No single-type support is possible.

Since both vertices of a literal repeat difference occupy at most two coordinates, both types of such a pair must be singletons. These are necessary conditions for a repeat, and using them only as upper bounds on repeated sites is safe. In particular:

- f and f+k contribute at most two repeated changed sites, only when e=j=1.
- If m>=2, then a,n>=m imply no singleton-pair repeats within the triple.
- If m=1, the number of repeated changed sites among g,h+g is at most 1_(a=1)+1_(n=1). The h-k type itself is unchanged at w, so is not included in the changed-site count.
- Pure k is never a repeated label in this classification.

It follows that the following necessary count holds for every still-surviving exceptional profile:

    a+b+n+e+j
      - 2*1_(e=j=1)
      - 1_(m=1)*(1_(a=1)+1_(n=1))
       <= 8.

This counts only individually unique changed sites; it does not assume distinct full responses for the graph.

## 5. The exact count and integer root conditions leave only two profiles

We now combine the count with the unsigned constraints of section 1.

### 5a. m>=2 is impossible

Since a,n>=m and b=an/m>=m, we have a+b+n>=3m. The subtractable f/f+k term never exceeds e+j. Thus m>=3 gives at least nine unique changed sites, impossible. If m=2, the base a+b+n is at least six. Unless e=j=1, the additional e+j is at least three with no repeat discount, also impossible. Hence e=j=1 and a+b+n<=8. With a,n>=2 and b=an/2 an integer, the only possibilities are (a,n)=(2,2),(2,3),(3,2). The first has a e=n j, contrary to nonscalarity. In the second, (a,b,n,m)=(2,3,3,2), and the alpha separation in section 1 is -sigma*11/2, not an integer. Interchanging a,n with e=j=1 gives the same obstruction from the lambda separation. So m>=2 cannot occur.

### 5b. m=1 and at least one of a,n bigger than one is impossible

Now b=an. If a,n>=2, the base a+b+n>=8, and the count therefore forces e=j=1 and a=n=2. Again a e=n j is impossible.

Otherwise suppose a=1 and n=N>=2, with b=N. The triple repeat discount is at most one, so the count gives

    2N+e+j-2*1_(e=j=1)<=8.

The first integer separation is -sigma(2N+2+j)/2, so j is even. The second is -sigma(2N+2+e/N)/2, so e/N is an even integer. Thus j>=2,e>=2N (and the f/f+k repeat discount is zero). The left hand side is at least 4N+2>=10, contradiction. When n=1 and a=N>=2, interchange the roles of these two separations: e is even and j/N an even integer, yielding the same count contradiction. This leaves a=n=1.

### 5c. Last two profiles

Thus a=b=m=n=1. The two integer separation expressions are now -sigma(4+j)/2 and -sigma(4+e)/2. Hence e,j are even positive integers, and unequal since a e!=n j. The count allows 1+e+j<=8: the two changed triple singletons may repeat, while f and f+k are not singleton pairs. Therefore e+j<=7, and the only distinct positive even possibilities are

    (a,b,m,n,e,j)=(1,1,1,1,2,4) or (1,1,1,1,4,2).

The preceding count and divisibility argument is exhaustive in positive integers without a graph-order truncation.

## 6. Skew-rank saturation contradicts the remaining nine-site support

In either of the last profiles, the changed support represented by the union of y and z consists of a+b+n+e+j=9 sites. At least seven of these have unique full walk responses by section 4: pure k plus the six f/f+k sites. Therefore at least seven sites must lie in actual non-involutory cycles of U. Those cycles cannot have skew rank at most two, which would allow at most four sites. The actual skew rank is even, at most four from section 3, and thus exactly four.

Rank saturation in section 3 now forces the entire two-plane S=span(y,z) into im(U-U^T). But the coordinate support of S consists of the nine changed sites, all surviving the chosen h-k omission. Thus the non-involutory cycle union must contain all nine of them: a skew image supported on the cycle union cannot contain a vector nonzero outside it. At skew rank four that union has size at most eight. Contradiction.

The last exceptional nonscalar pencil is impossible. The earlier scalar branch closure covers every other pencil of 6f, so the entire proper six-type core 6f is excluded.

## 7. Audit, remaining scope, attribution

The regular orthogonal conjugator is built from equal Gram matrices of projected actual orthonormal eigenvectors; the independent differences ensure it has precisely rank two away from identity and acts trivially on the omitted coordinate. The argument for visibility of the doubled root uses the original aligned diagonal-resolvent equality, not a graph-order or full-spectrum simplicity assumption. The rank expansion explicitly uses the transpose for a nonsymmetric conjugator. The repeated-response classification only upper-bounds the number of possible repeats, so every exclusion remains necessary even if some singleton-pair responses do not actually repeat. The final image-saturation argument counts all coordinate support, including repeated labels that were deliberately omitted in the preceding lower bound. The signed type evaluations, size formulas and integer divisibilities were checked directly; the inequality reduction is analytic, not enumeration of graph orders.

The full 6f closure brings the completed proper connected six-type branches to nine of eleven; 6h and 6k remain. All higher proper connected types and four of eight proper connected five-type branches have previously been closed under the same common corank-four/full discrepancy scope. Smaller/disconnected cores and rank-two discrepancy at corank four still require separate work. Neither general corank four nor general Kelly–Ulam is solved.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), [Shabbir's switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, complete linked argument unavailable) and [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) advertises reconstruction under distinct full walk responses; its complete manuscript is still inaccessible in this review. The present type analysis explicitly handles possible repeated full responses, and no novelty or priority claim is made for any overlapping distinct-response scope. No exact earlier rotation/saturation exclusion located in bounded primary-source review. Self-audited only, no independent mathematical review or formal verification; retain on research.