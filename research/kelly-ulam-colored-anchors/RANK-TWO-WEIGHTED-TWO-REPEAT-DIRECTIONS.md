# Weighted propagation of duplicate-class factors and a corank-free rank-two criterion

31 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The following propagation statement works at **any walk corank** and accommodates arbitrary spectator support. As a consequence, actually aligned ordinary deck mates cannot remain nonisomorphic with a rank-two adjacency discrepancy when the full repeated-response difference space D has dimension at most two. This is an arbitrary-order structural criterion, not a new resolution of the named conjecture or a graph-order search. The goal is to extend the preceding [proposed corank-four theorem](ORDINARY-WALK-CORANK-FOUR-REVIEW-MAP.md) in a direction outside the distinct-response overlap.

We credit Leandre Rutz's [28 December pinned manuscript](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), specifically the directly checked Section 2 positive weighted homomorphism-count implication. Its proposed all-distinct-row theorem has not been independently reviewed by us; no new distinct-only discovery or priority claim.

## 1. General propagation with arbitrary spectators

Let two ordinary deck mates have common full ones response x in their actual alignment, K their common invisible space, D the span of e_i−e_j for identical full x_i=x_j. Thus D consists of vectors balanced within every response class. Suppose their nonzero rank-two difference has the signed normal form Delta=A'−A=pq^T+qp^T, disjoint balanced signed p,q, and disjoint-coordinate cyclic split Lp,Lq as before. Let X_*=support(Lp), Y=supp(q). The cross action gives A p=H p−||p||² q/2 with H p supported in X_*, disjoint from Y.

By the previously proved weighted edge identity, one factor is in D. Assume p in D and q not in D. Pair p's opposite signs within the classes, p=sum_{j=1}^m p_j, with p_j disjoint duplicate pair differences of norm squared two. We claim for every response class C meeting p that

    A p_C + ||p_C||² q/2 ∈ D,

where p_C is the signed restriction to C. This assertion does not require the individual p_C to lie in Lp, nor the spectators to vanish on Y.

The key is the binary saturation of each pair's cross column at y in Y. Since Hp vanishes there,

    sum_j p_j^T A e_y = (Ap)_y = −m q_y.

Each summand lies in {−1,0,1}, since it is a difference of two binary entries. The sum has maximal possible absolute value m because q_y=±1. Therefore every summand equals −q_y. In particular, even if pair differences have spectator components, their A-images agree exactly on Y.

Choose positive integer t, put u_t=p*x^t and C_t=p^Tu_t, with * coordinatewise multiplication; write x_j for the common response on pair j. Then u_t=sum_j x_j^t p_j, C_t=2 sum_j x_j^t. Set

    h_t=A u_t + C_t q/2.

By pair saturation h_t vanishes on Y. Also h_t is balanced and in the rational extension of K, because u_t is a linear combination of duplicate differences and A preserves K. For every exponent a, Delta x^a=p Q_a with Q_a=q^T x^a, since p in D. The weighted-star count with center weight t and two leaf exponents a,b is intrinsic to the ordinary deck for a+b+t<n. Subtracting the two sums gives exactly

    0=Q_a(A u_t)^T x^b+Q_b(A u_t)^T x^a+C_t Q_a Q_b
     =Q_a h_t^T x^b+Q_b h_t^T x^a.

Let r_out be the number of distinct response values among the coordinates outside Y. The m disjoint duplicate pairs all lie outside Y, so r_out<=n−|Y|−m: each pair contributes at least one unit to the excess of sites over classes. Since q not in D, there is a first positive nonzero Q_a with a<=|Y|−1. If h_t not in the rational extension of D, there is a first positive nonzero h_t^T x^b with b<=r_out−1 by Vandermonde on the outside-Y classes and balance (zeroth moment zero). For every t<=m+1,

    a+b+t <= |Y|−1+n−|Y|−m−1 + m+1 = n−1.

Thus the weighted star is valid. Its two-term product is nonzero by first-index minimality, or twice one product when a=b. Contradiction. Therefore h_t is in the rational extension of D for t from one to m+1. Let C run over the g<=m active classes. We have

    h_t=sum_C x_C^t (A p_C+||p_C||² q/2).

The first g center exponents yield an invertible shifted Vandermonde matrix in the distinct nonzero x_C, proving the claim. The resulting vectors are constant; membership in the rational extension of D is equivalent to class sums zero as constant vectors. This proves the corank-free propagation statement, and gives A p_C+||p_C||² q/2 balanced even on classes that intersect both shores.

## 2. Consequence when dim D<=2: at most two paired directions

Suppose dim D<=2. By the weighted edge obstruction take p in D. Then m<=2. If m=2, D consists exactly of two disjoint size-two response classes: four signed sites in a single class would give three independent differences. Let p_1,p_2 be these pair differences, w=p_1−p_2. The q factor is not in D because it is nonzero on its support disjoint from p. General propagation gives A p_j+q in D, hence H p=Ap+2q in D and A w in D.

If H p is proportional to p, then p's internal cyclic piece is a line. Also <Aw,p>=<w,Ap>=0 because w orthogonal to p and q. So Aw is proportional to w (D=span(p,w)). Its reflection commutes with A. The product Q_p Q_w is the literal simultaneous transposition on p_1 and p_2 and conjugates A to A'. If H p is independent of p, then D=span(p,Hp) lies in Lp, all disjoint from Y. Since H w=Aw in D, H preserves D and the cyclic span of p is exactly D. Its reflector is literal. Either case is isomorphism.

Thus suppose m=1, so p is a duplicate pair with common x_p. If q in D too, its support is disjoint and its paired differences are independent of p. The dimension bound forces q to be one pair and D=span(p,q), with duplicate response x_q on that pair. If either cyclic piece is a line, its reflection is literal. Otherwise write A p=Hp−q, A q=Jq−p with Hp,Jq the internal actions on their disjoint cyclic supports. Both Hp,Jq are not in D: each is noncollinear with its respective signed generator by cyclicity, and D intersects that support in just the generator line. As p,q class balanced, Delta annihilates x^a for every a, so Ax^a=A'x^a. Weighted paths with successive exponents a,1,1,b give

    0=(x*Ax^a)^T Delta (x*Ax^b)
     =x_p x_q (U_a V_b+V_a U_b),
    U_a=(Hp)^T x^a, V_a=(Jq)^T x^a.

The equality uses the common neighbor profiles and the fact each signed factor is one duplicate pair. The first positive nonzero indices are bounded by the distinct node counts on the two disjoint cyclic supports minus one each. Each support has at least one duplicate pair, so the total cost a+b+2<=n−2<n. Minimality prevents cancellation. This excludes q in D unless a literal isomorphism already exists.

## 3. A single pair and one nonbalanced factor

Now p one pair and q not in D. Propagation with the sole active class gives Hp=Ap+q in D. If proportional to p, Q_p is a literal conjugator. Otherwise D=span(p,Hp) of dimension two and D subset Lp. All repeated pair directions thus lie within Lp, and all nontrivial response classes are contained in its coordinate support X_*.

The size partition of nontrivial classes is either a single class of size three or two pairs. The size-three possibility would contain both p sites and one additional site at which p vanishes. Since its full class-difference space lies in Lp, projection of A e_y on that space is −q_y p/2 for y in Y by the cyclic cross action. Binary entries at the two signed p sites force class mean 1/2, impossible at the third zero-p site. Thus the response classes are two pairs. Let r denote the other pair difference. Write H p=a_0 p+c r, c nonzero. If H r in D, the cyclic span of p is exactly D, whose reflection is literal.

Otherwise use the literal p transposition T on A'. The conjugate B=T A'T reflects the whole Lp intersect p-perp; its cross coupling to the complementary p line is solely through c r in Hp, and has no cross action to Lq or spectators because the original cyclic sum is invariant and the coupling to Lq is solely along p. Thus

    B−A=−c(p r^T+r p^T).

It has the same deck and full x (T fixes x). Both factors lie in D, so Ax^a=Bx^a for all a. The weighted path argument with p and r on their two pairs now gives

    0=(x*Ax^a)^T(B−A)(x*Ax^b)
     =c x_p x_r (Q_a J_b+J_a Q_b),
    J_b=(H r)^T x^b.

Indeed A p=a_0 p+c r−q gives p^T Ax^a=−Q_a, and A r=H r because r orthogonal to p and Lp has only the stipulated cross coupling. H r is nonbalanced by assumption and supported on X_*, while q is nonbalanced on Y. First nonzero moment indices satisfy a<=|Y|−1, b<=|X_*|−3 (two duplicate pairs in X_*), so a+b+2<=n−2. Minimality contradicts the path identity. This finishes the last case, without a corank restriction.

## 4. Scope and audit

The propagation avoids a limitation of the earlier full-cyclic-space proof: it never assumes the response classes' individual differences lie in the changed cyclic pieces. In §1 the coordinate-vanishing result on Y is proved by saturation of a sum of binary pair differences, not a presumed spectator localization. The t-bound counts *distinct nodes on the complement* and remains valid if a response class crosses Y. In §2 both balanced factors must be single duplicate pairs when their disjoint pair spans have total dimension at most two; the cost bound properly subtracts both duplicate excess units. In §3 the condition D subset Lp is derived from two independent constant vectors in D, so the class projection is valid; the auxiliary transposition retains full x and unlabelled deck, not necessarily the original actual card assignment. The weighted path compares intrinsic graph invariants and common neighbor profiles, which is sufficient.

This strengthens the preceding low-corank argument in a different structural direction: only the rank-two discrepancy and dimension of the repeated-response subspace are restricted; the spectator dimension is arbitrary. Remaining cases include higher discrepancy ranks and many duplicate directions. No general Kelly–Ulam resolution. Current primary review and explicit Rutz attribution as above; self-audited only, no independent review, formal verification or priority certification. Keep on research.
