# Weighted edge and path profiles: rank two forces a repeated-response factor, and the full (2,2) cyclic split is excluded

31 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), with explicit attribution to Leandre Rutz's 28 December preprint. The new focus is repeated walk rows, not an alternative proof of the preprint's distinct-row theorem.

**Source dependency and priority boundary.** The primary manuscript of Rutz, [The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), is now directly available. Its TeX blob is be4301331e2039ca670d3583ca0d61d9cea0cfc0, first source commit 4d89e31f0f057c46cdf10e48b3a36158baa5d914 (28 Dec 15:38 UTC); this revised source commit was 28 Dec 16:10 UTC. Theorem 1.1 claims every graph with pairwise distinct full walk rows reconstructible, without rank restrictions; the manuscript explicitly awaits independent review. The claim would subsume our subsequent distinct-response branch exclusions. They remain research records, not new priority or catalogue claims. We have checked the particular weighted-count lemma below, not certified the manuscript's much longer all-distinct proof. No new distinct-only proof work is pursued while that overlap stands.

## 1. Setup and one specific source lemma

Let A,A' be adjacency matrices of ordinary deck mates, aligned by actual matched card occurrences. Let lambda=x=(zI−A)^(-1)1=(zI−A')^(-1)1; the common full walk functions are recoverable as in [the preceding deck extraction](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md), also Rutz Lemma 2.1. Let K be the common walk-invisible space and D the span of all e_i−e_j with x_i=x_j. Thus D is the space of vectors summing to zero within each walk-response class, and D subset K. It is not assumed A-invariant.

Use the weighted-count lemma of Rutz, Section 2, labelled l:weighted in the pinned TeX, and its immediate homomorphism-count corollary. For a fixed simple pattern F whose vertices carry positive integer exponents e, the deck determines the sum over homomorphisms F→G of the product of the full walk functions raised to those exponents, provided sum e<n, even when F-images coincide. This lemma has no distinct-response hypothesis. Its proof first obtains unit-exponent induced counts by descent from the cards using the full and induced walk equations, then raises exponents by inverting the induced-pattern matrix zI−A_F, extending by one exterior vertex at unit exponent. The cost bound is strict sum e<n. The homomorphism version groups the equality partition of the images, disallows loops, merges repeated edges and adds exponents; each induced extension still satisfies the same bound. We directly checked these steps and use only the positive-exponent clause, not the full manuscript's distinct-row theorem or its reciprocal moment machinery. All credit for this weighted-count input goes to Rutz.

Suppose the nonzero adjacency difference has rank two, so by the earlier signed normal form

    Delta=A'−A=pq^T+qp^T,

with nonzero balanced signed indicators p,q on disjoint supports X,Y. Both belong to K. By the [cyclic splitting](RANK-TWO-CYCLIC-SPLIT.md), the full cyclic space of p,q is the orthogonal sum Lp direct sum Lq of disjoint-coordinate cyclic pieces. They are generated internally by p and q, respectively; A couples them only through −q p^T/2 from Lp into Lq and its transpose. Reflecting either entire cyclic piece conjugates A to A'. We use the full K=Lp direct sum Lq only where explicitly stated.

## 2. A repeated-response factor is necessary at any corank

For every positive integer a,b with a+b<n, Rutz's weighted edge count gives

    (x^a)^T Delta x^b = P_a Q_b + Q_a P_b=0,
    P_a=p^T x^a, Q_a=q^T x^a,

where powers are coordinatewise. Suppose neither p nor q belongs to D. By Vandermonde interpolation among the distinct full walk functions of the response classes meeting each support, there exists a nonzero P_a for some a<=|X|−1 and a nonzero Q_b for some b<=|Y|−1. Balance gives P_0=Q_0=0; take the respective first positive indices a,b. Since the supports are disjoint, a+b<=n−2. If a<b then Q_a=0, if b<a then P_b=0, and if a=b the expression is twice a nonzero product. In each case the weighted edge equation is violated. Hence

    p in D or q in D.

This is a direct consequence of Rutz's earlier lemma, not a claim of a new result for distinct walk rows. It is useful precisely on repeated-response classes: at least one signed factor is balanced within each individual class at every corank. In particular any disjoint signed factor lying in D can be paired into disjoint opposite-sign pairs of equal full response. When K has dimension k, their difference vectors are independent in K, so it has support size <=2k.

## 3. Full cyclic pieces and literal transpositions

Now assume K=Lp direct sum Lq, their coordinate supports disjoint, and dim Lp=dim Lq=2. In particular this is the full (2,2) branch at walk corank four, with no assumption about repeated or distinct responses.

Every difference e_i−e_j of repeated full responses belongs to K. Its projection onto each piece is simply its coordinate restriction to that support, since the two pieces span K and have disjoint supports. Each piece is balanced and K vanishes outside their union. Consequently the endpoints of a repeated pair must belong to the same cyclic support and the difference belongs to that piece.

Exchange roles so p in D. Pair its positive and negative signs within each response class; every pair difference belongs to Lp. There are at most two independent disjoint pair differences. If there are two, they span Lp, and reflection negating Lp is precisely the simultaneous transposition of the two pairs. This already conjugates A to A'. Hence for a hypothetical nonisomorphic mate p has just two nonzero coordinates: p=e_i−e_j after choosing its sign, and x_i=x_j=x_p. Let w be a nonzero vector spanning the perpendicular line to p in Lp. Internal cyclicity in dimension two gives

    A w = a_w w + c_w p,    c_w != 0,
    A p = a_p p + c w − q,  c != 0,

because ||p||²=2, w orthogonal to p, and cross coupling is precisely the rank-one map above.

Let T be the literal transposition i↔j, i.e. the reflector negating the p line. The product of T and the reflector negating Lp is the rank-one reflector Q_w negating w. Therefore A''=T A' T=Q_w A Q_w is a binary zero-diagonal adjacency matrix. **A'' is used only to test which entries of the original Lp can occur, not as a newly aligned deck mate.** Computing the rank-one reflection using the formula for Aw gives

    A''−A=−(2c_w/||w||²)(p w^T+w p^T).

Its zero diagonal forces w_i=w_j=0. On every nonzero coordinate of w the displayed cross entry has constant absolute value one (its difference is nonzero and ternary). Thus w can be scaled to a balanced signed indicator on a support disjoint from p and from Lq, still with c,c_w nonzero. The same construction applies with exchanged roles if q in D.

If w in D, its signed opposite pairs of equal full response give independent pair differences supported on w's support in Lp. The intersection of Lp with that support is the single w line because p is supported disjointly. Hence w has exactly two nonzero coordinates. In that case the reflector on Lp is the literal product of the p and w pair transpositions, giving isomorphism. We may therefore assume w not in D.

## 4. Weighted stars force the other original factor into D

Retain p in D with support the single duplicate pair. Put W_a=w^T x^a. For every exponent a,

    Delta x^a=p Q_a,
    p^T A x^a=c W_a−Q_a,
    p^T A' x^a=c W_a+Q_a.

For a,b positive and a+b+1<n, use a weighted two-leaf star whose center has exponent one and leaves have exponents a,b. The homomorphism sum is

    sum_v x_v (A x^a)_v (A x^b)_v.

Subtract this from the analogous sum for A'. The cross changes occur only at the p pair, on which both x_v equal x_p. Substituting the preceding identities and ||p||²=2 yields

    0=x_p[Q_a(cW_b−Q_b)+Q_b(cW_a−Q_a)+2 Q_a Q_b]
     =c x_p (Q_a W_b+Q_b W_a).

If q not in D, choose first positive a with Q_a!=0 and first positive b with W_b!=0. As before the Vandermonde bounds are a<=|supp(q)|−1, b<=|supp(w)|−1. These supports are disjoint and omit the p pair, so a+b+1<=n−3. The last parenthesis is nonzero by minimality (or twice the nonzero product if indices coincide), contradiction. Therefore q in D also.

By section 3, if q consists of two opposite-sign duplicate pairs the reflection on Lq is literal, giving isomorphism. Otherwise q is one duplicate pair, with common response x_q, and its perpendicular cyclic line has a nonzero balanced signed vector s supported separately from q, p and w. The same diagonal test shows this, with

    A q = b_q q+c' s−p, c'!=0.

If s in D, Lq is spanned by two disjoint duplicate differences and its reflector is literal. Thus we are left only with w,s both not in D.

## 5. A weighted path excludes the remaining full (2,2) case

Both original factors p,q now lie in D, so Delta x^a=0 for all a, and the neighbor profiles A x^a=A' x^a are common in the original actual alignment. Consider the path on four successive positions, with positive exponents a,1,1,b. Its homomorphism sum is

    (x * A x^a)^T A (x * A x^b),

where * is coordinatewise product: the two inner positions carry unit weight and the two exterior sums are independent neighbor profiles. It is deck determined if a+b+2<n by Rutz's lemma. Write S_b=s^T x^b. Since p and q are supported on their separate duplicate pairs,

    p^T (x * A x^a)=x_p c W_a,
    q^T (x * A x^a)=x_q c' S_a.

Here all p,q moments vanish, and the displayed cyclic formulas for Ap,Aq give exactly the remaining terms. Subtracting the path sums for A and A' using common neighbor profiles gives

    0=x_p x_q c c'(W_a S_b+S_a W_b).

Choose first positive nonzero w and s moment indices a,b. Their supports are disjoint, so a+b+2<=|supp(w)|+|supp(s)|<=n−4 because the two signed pairs are disjoint from them. Thus the path count is permitted and its parenthesis nonzero, the same minimal-index contradiction. This excludes the final configuration.

We have proved: **An ordinary rank-two adjacency discrepancy whose two disjoint cyclic pieces both have dimension two and exhaust K always represents isomorphic graphs.** In particular the full (2,2) rank-two branch at walk corank four is closed, including repeated responses. The actual ordinary deck matching is required only to align the original graphs consistently for their full responses; the auxiliary transposition is never used as a replacement matching. This is not a general corank-four or unrestricted Kelly–Ulam theorem.

## 6. Scope and audit

Credit the primary Rutz manuscript for the weighted counts and the earlier spectral and cyclic-splitting route to [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), and the previously cited signed rank-two classification. The 28 December Rutz theorem would already cover all distinct-response instances of our result if correct; only the repeated-response extension is new relative to that stated hypothesis. The source's entire manuscript has not been independently validated by us. Earlier claimed universal solutions (e.g. O'Shea–Wilkins 2024 and the Jianming Wang announcement DOI 10.5281/zenodo.19642359) are not established in the current checked literature; the latter full source remained inaccessible. This remains a bounded review, not exhaustive priority certification.

Self-audit: the weighted edge/star/path exponents are strictly positive and their sums strictly below n by the disjoint support bounds; collisions of homomorphism images are expressly allowed by the cited lemma, so no survivor relabeling assumption enters. Distinctness is used only for Vandermonde on distinct walk classes, not across repeated vertices. Minimal nonzero indices guarantee the symmetric product cannot cancel. The full K exhaustion is used for every assertion that a duplicate difference lies within one cyclic piece: balanced coordinate restrictions make cross-piece differences impossible. Reflectors on two pair-difference lines are actual permutations, while the auxiliary conjugation tests zero diagonals, not original per-index deck matching. The rank-one difference formula has nonzero coupling because each internal cyclic dimension is exactly two. Every vector moment used is rational and the duplicate response factors are nonzero. This is direct written self-audit only; independent review and formal verification unavailable. Retain on research.
