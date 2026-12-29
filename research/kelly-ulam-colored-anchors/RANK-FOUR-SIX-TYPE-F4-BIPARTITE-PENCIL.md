# A two-shore spectral dichotomy for the proper six-type F4 core 6g

29 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At ordinary walk corank four and rank-four aligned discrepancy, the signed projective core 6g must be a two-shore reflection or an explicitly constrained scalar pencil. In the scalar branch every active shore has size pattern (1,1,1), (2,2,2), or a permutation of (3,1,1); in the non-reflection scalar branch the two shore patterns are proportional in a specified order. In the reflection branch each shore has at most twenty-four sites. Arbitrary full graph order and unchanged exterior remain allowed. This is not a reconstruction theorem for 6g, nor a resolution of Kelly–Ulam. Self-audited, independent review/formal verification absent, no priority claim.

## 1. Exact core and vanishing blocks

Use the [F4 coordinates](RANK-FOUR-F4-F5-PENCILS.md) and [proper-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md). The representative F4:013467 has six nonempty signed row types

    g,k,h,h+g,f,f+k.

With f,h,k,g the four independent signed columns spanning the common walk-invisible space K, the discrepancy is

    D=A'-A=f odot h-f odot g+k odot g.

Here odot is the symmetric dyad. The supports of the two shores L=span(f,k) and R=span(h,g) are disjoint site sets: neither h+k nor h-k occurs. Thus L,R are perpendicular and each has dimension two. D has only cross blocks, invertible as a map from either shore to the other, since the coordinate cross matrix between the ordered bases (f,k) and (h,g) is

    N=[1 -1; 0 1].

Write F=(A+A')/2. For any symmetric operator supported on K, use its unique coefficient matrix in the four signed columns. All four pure axes occur, so zero ordinary diagonal forces its four coefficient diagonal entries to vanish. The mixed f+k and h+g evaluations then force its f,k and h,g entries to vanish as well. Thus the zero-diagonal quadratic kernel is *exactly* the set of symmetric operators with both within-shore blocks zero. In particular every aligned full resolvent coefficient A'^m-A^m has zero L-L and R-R blocks. This uses the actual matched ordinary deck's diagonal resolvents, not merely identical walk matrices.

## 2. A four-dimensional block lemma

The following argument applies to any such perpendicular 2+2-dimensional structure with invertible discrepancy cross block. Choose orthonormal shore bases by singular value decomposition so

    D=[0 S; S 0],       S=diag(s1,s2), s1,s2>0,
    F=[P C; C^T Q],

with P,Q symmetric two-by-two matrices. Since A'^2-A²=FD+DF has zero within-shore blocks,

    C S+S C^T=0,    C^T S+S C=0.

In particular the diagonal entries of C vanish. Its two off-diagonal entries satisfy

    s2 C12+s1 C21=0,    s1 C12+s2 C21=0.

If s1!=s2 these imply C=0. If C=0, the midpoint preserves both shores and negating either shore is an orthogonal conjugator from A to A' (extended as identity on K-perpendicular). This is the reflection branch, without any simple-spectrum assumption.

Suppose instead C!=0. Then s1=s2=s, and C=gamma J with gamma!=0 and J=[0 -1; 1 0] after a consistent choice of the shore coordinates. The two parent restrictions have the same diagonal blocks P,Q and respective cross blocks

    B_+=gamma J+(s/2)I,
    B_-=gamma J-(s/2)I.

In particular B_+ B_+^T=B_- B_-^T=(gamma²+s²/4)I, and the corresponding transposed products are equal too. The L-L cubic block of a symmetric block matrix with off-diagonal block B is P³+P BB^T+BB^T P+B Q B^T. Equality of the cubic blocks therefore gives

    0=B_+ Q B_+^T-B_- Q B_-^T
     =gamma s(JQ-QJ).

Because gamma s!=0, Q commutes with J. A real symmetric two-by-two matrix commuting with J is scalar. The R-R cubic block similarly forces P scalar. Put P=r_L I, Q=r_R I. Direct multiplication shows that both restrictions are annihilated by the common quadratic

    p(z)=(z-r_L)(z-r_R)-gamma²-s²/4.

Its two roots are real and distinct because the final positive cross norm is nonzero, and both have multiplicity two: one can orthogonally transform B_+ or B_- to its positive singular scalar by a basis change on just one shore, giving two copies of a two-by-two symmetric matrix. The resolvent formula on K now gives

    (zI-A')^(-1)-(zI-A)^(-1)=D/p(z).

The restrictions agree on K-perpendicular, so this is the full resolvent difference. This proves the dichotomy: either a two-shore reflection, or a common scalar quadratic with D²|_K=s²I. In the second case the scalar D² assertion is genuinely derived from the equal singular values forced by nonzero C, not inferred merely from T=D/p. A reflection case can also have a scalar pencil.

## 3. Exact size ratios in the non-reflection case

Write the positive type sizes on the left as x=|pure f|, y=|pure k|, e=|f+k| and on the right as z=|pure g|, w=|pure h|, j=|h+g|. Put

    a=x+e=||f||², c=y+e=||k||²,
    b=w+j=||h||², d=z+j=||g||².

The Gram matrices of (f,k) and (h,g) respectively are

    G_L=[a e; e c], G_R=[b j; j d].

In the non-reflection case D² is scalar on K. Its L-block in the nonorthonormal basis (f,k) is N G_R N^T G_L, where

    N G_R N^T=[b-2j+d, j-d; j-d, d] = [w+z,-z; -z,d].

Thus its two off-diagonal entries must vanish, giving

    d e=z a,    (w+z)e=z c.

Since z,d are positive, these are equivalent to

    e/a=z/d, y/a=w/d, x/a=j/d.

In particular the positive triple (x,y,e) is proportional to (j,w,z), with multiplier a/d. Conversely these relations make both off-diagonal entries zero and the two diagonal entries equal, so they are precisely the equal-singular-values condition for this core. This is an exact constraint on arbitrary multiplicities, not on the overall order.

## 4. Uniform support bounds in the reflection branch

The preceding [F4 leaf reflection bound](RANK-FOUR-F4-LEAF-CUBIC-MOMENT.md), section 4, is applicable here without change to its spectral argument: both shores are dimension two with disjoint site supports, A has an invertible off-diagonal block -D_LR/2, and the midpoint preserves each shore. Each invisible eigenspace projects injectively onto both shores, so its dimension is at most two. At any active omission the invisible component of the omitted coordinate lies in one shore and cannot itself be an eigenvector, hence has nonzero projections at two or more distinct eigenvalues; it is nonzero at every doubled invisible eigenspace. Consequently at most two simple invisible directions vanish there. Reflection on the other shore fixes the omitted coordinate, and its residual old-card commuting orthogonal map has skew rank at most four, by the apex zero-extension dimension argument. Hence for any actual matched card permutation U,

    rank(U-U^T)<=8.

Thus its actual non-involutory cycles cover at most sixteen vertices.

We must account for repeated full walk responses. They occur exactly where e_i-e_j belongs to K. On each shore its three projective evaluations (the two pure axes and their sum) have the property that a nonzero linear combination of the two signed columns is nonzero on at least two types. No such vector can be supported at a single site, and there are no repeated pairs crossing the shores or involving unchanged exterior. If a two-site vector exists within a shore, it must occupy two singleton types; the full support of any nonzero evaluation includes the entire type. Thus every repeated response site lies in a singleton type.

At a pure g omission the leading discrepancy row is k-f, changing all sites in the two pure f,k left types; at a pure h omission the row is f, changing pure f and f+k; and at h+g the row is k, changing pure k and f+k. Therefore each left pair of types occurs as a subset of the exact changed paired support for some matched deletion. The right side is analogous: at pure f the row is h-g, at pure k it is g, at f+k it is h. All pairs of types are covered.

Any changed site whose full response is distinct from every other changed response must lie in an actual non-involutory cycle, by compression through unchanged points: there is no one-cycle (changed points differ), and a two-cycle with distinct fixed-line slopes cannot occupy two distinct common intersections. Thus for any pair of types of total size at least four, every site in it is counted in the sixteen-site bound except at most one singleton (there cannot be two singleton types in a pair of size at least four). Its pair sum is even, since each indicated discrepancy row annihilates ones and is ±1 precisely on that pair. The pair sum is therefore at most sixteen, even when that singleton is not counted. Pairs of total size two already satisfy this. Summing the three pair bounds on a shore gives its total size at most twenty-four. This proves the reflection-bound assertion. No assumption is made that higher rational coefficients of T leave the changed support equal to the leading row.

## 5. Sharper scalar-pencil reduction

Whenever T=D/p (including scalar reflection if present), use the [scalar-pencil card lemma](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) and [double-conjugator saturation lemma](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2. These require only the common scalar quadratic, rank-four D on K, and an active matched omission; they give

    rank(U-U^T)<=4,
    K_v={u in K:u_v=0} contained in range(U-U^T) at rank 4.

The union of supports of K_v includes every vertex of every active type other than the omitted type, because the corresponding row evaluations are projectively distinct. If the actual skew rank is four, its non-involutory cycles cover at most eight sites. If it is at most two, they cover at most four.

Here the exact changed paired supports are the pairs of types listed in section 4, because T is precisely D/p. Suppose any pair has size at least six. Its two types cannot both be singletons. Every repeated pair of full responses must occupy two singleton types in that shore, so all changed responses are distinct within this pair. The actual non-involutory cycles must cover at least six sites, forcing skew rank four. But the opposite shore contains at least seven active sites (the changed pair and the third nonempty type), and the omitted shore contains at least two more sites from its other two nonempty types. All these at least nine sites lie in the support union of K_v and hence, by saturation, in the skew range of U. This contradicts its eight-site maximum.

Thus every pair of type sizes on either shore has sum at most four. Each pair sum is even by balance of its signed discrepancy row, so on a given shore the three positive sizes have the same parity. If even, they are all two. If odd, they are all one or exactly one is three and the other two one. These are precisely the stated three alternatives:

    (1,1,1), (2,2,2), permutations of (3,1,1).

The whole scalar active support has size at most twelve, with arbitrary unchanged exterior. Combining section 3 with this gives a particularly small non-reflection list: either both shores are uniform (each independently all ones or all twos), or both are proportional nonuniform triples, in which case the multiplier is one and the triples (x,y,e) and (j,w,z) have the very same unique position of size three. These are forced structural patterns, not a computation over graphs of bounded total order.

## 6. Audit, attribution, and open boundary

The exact Stanić core is from [the accepted 2026 signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3, Figure 1. The [ProofAtlas reconstruction record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) notes earlier low-corank spectral and finite-core approaches; its retained full argument is inaccessible. Direct renewed primary-source and registry queries Dec 29 found [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579) on walk-matrix equivalence at corank two, not this ordinary-deck theorem, and the [Open Proof Network general statement](https://openproofnetwork.org/problems/reconstruction-conjecture/) still open. No previous exact 6g dichotomy or accepted general resolution found in this bounded review. No priority guarantee.

Audit: equality of the four pure and two mixed diagonal evaluations forces the full two within-shore blocks to vanish, not mere individual diagonal entries in an orthogonal basis. SVD is used only on K, and cross-block products are computed in orthonormal bases in section 2; the separate Gram calculation in section 3 explicitly handles nonorthonormal signed columns. Cubic equality in the non-reflection case forces scalar midpoint blocks because a real symmetric matrix commuting with J is scalar. No unproved D² conclusion is drawn from a scalar pencil. The reflection card bound checks invisible eigenspace dimensions only. The pair-sum arguments distinguish exact scalar support from leading support in the general reflection case, count repeated slopes only among actually changed sites, and use actual double-conjugator rank saturation only in the scalar branch. No exterior or full-order size restriction is imposed. Both 6g branches still require reconstruction or exclusion. Keep on research pending independent review.
