# Midpoint reflection reduction for the remaining four-type path and two rectangles

31 December 2026. Restricted progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In walk corank four and rank-four aligned discrepancy, both the connected four-type path and the disconnected two-rectangle signed cores admit a two-signed-line reflection conjugating their parent adjacency matrices. This is a reduction, not yet ordinary graph isomorphism. The unbalanced signed four-cycle and rank-two cases are not treated here.

Let A,A' be the two aligned adjacency matrices. As in the preceding campaign, their common walk space M is fixed, their non-main complement K has dimension four, and D=A'-A has range K. Write F=(A+A')/2. For either four-type core the four signed type indicators have disjoint supports and span K; normalize each to unit length. In this orthonormal basis F and D are real symmetric 4-by-4 matrices; A restricted to K is F-D/2 and A' is F+D/2. The equal diagonal resolvent data give equal diagonal powers on K, since outside K the operators agree and each signed type evaluation is a nonzero scalar multiple of a separate basis evaluation. Cospectrality also gives equal characteristic polynomials on K (the common M factor cancels).

Consequently the diagonal identities at orders two and three are

    diag(FD+DF)=0,
    diag(F²D+FDF+DF²+D³/4)=0.

In both cores D is bipartite, so D³ has zero diagonal. There are no constraints asserted on arbitrary unchanged exterior edges here.

## 1. Connected signed path

Order the four signed types along the path. Write its nonzero D entries on 12,23,34 as a,b,c respectively, all nonzero with arbitrary signs. The order-two identities at endpoint 1 and endpoint 4 force F12=F34=0. Then the identity at 2 forces F23=0. The remaining off-diagonal entries are F13=u, F14=v, F24=w, plus arbitrary diagonal entries.

At vertex 2 the order-three identity is 2 a v w=0. Indeed (F²)21=wv and (F²)23=0, while (FDF)22=0. At vertex 3 it is 2 c u v=0 by the reversed calculation. Thus v=0 or both u=w=0.

If v is nonzero, u=w=0 and the combined off-diagonal graph of F±D/2 is exactly the four-cycle 1-2-3-4-1. The entries on the three path edges change sign between the two matrices and the closing edge v does not. In the determinant expansion every term except the two oriented four-cycles is unchanged: diagonal factors are unchanged and permutation transpositions use squared entries. The sum of the two four-cycle determinant terms is -2 times the edge product, which changes sign; its product is ±a b c v/8, nonzero. Equal determinants are impossible.

Therefore v=0. F is block diagonal on the shores {1,3} and {2,4}, while D crosses the shores. The reflection negating either one of the two-dimensional signed shore spaces, identity on the other shore and M, conjugates A to A'. This supplies two complementary rank-two conjugators and exact shore types for subsequent ordinary-card arguments. No size bound or permutation conclusion follows from the reflection alone.

## 2. Disconnected pair of rectangles

Order the two rank-two components as edges 12 and 34, of nonzero D weights a,c. Order two forces F12=F34=0. Write the remaining 2-by-2 cross block of F as

    T=[[u,v],[w,z]].

The order-three identities at the four coordinates, after dividing by 2, are

    a(uw+vz)+c uv=0,
    a(uw+vz)+c wz=0,
    c(uv+wz)+a uw=0,
    c(uv+wz)+a vz=0.

These follow directly from the two entries in each sum F²D and the unique other D edge occurring in FDF. Subtract the first pair and the second pair to get uv=wz and uw=vz. The equations reduce to 2a uw+c uv=0 and a uw+2c uv=0. Since 3ac is nonzero, uw=uv=0, and hence vz=wz=0 too. Every row and every column of T has at most one nonzero entry.

Consequently assign opposite reflection signs on 1 and 2, and opposite signs on 3 and 4, choosing the sign of the second pair so every retained F cross edge joins equal signs. This is possible because T is a partial matching; if both edges are present the first choice forces the second consistently. The resulting diagonal involution on K has two plus and two minus signs, commutes with F, and negates D. Extend by identity on M. Thus one of the two-dimensional signed shore spaces is reflected, giving exactly A'=Q A Q. This allows the two rectangles to be coupled through F, not necessarily through D; the reduction is not an assumption of independent graph switches.

## 3. Scope, audit and next step

This algebra uses only the second/third diagonal differences and determinants already justified by the common walk-space alignment. Normalized coordinates remove multiplicity weights from the formulas; the conclusions hold for arbitrary positive blowups. All exceptional cases including zero entries of T or only one F edge are included. The conjugators are rational as operators on vertex coordinates (signed indicator reflections), despite the normalization. The disconnected signed discrepancy does not mean the parent graph is disconnected. Small four-type path and rectangle branches remain open as ordinary-deck reconstruction until the actual card permutations or extension equations are analyzed; the unbalanced four-cycle remains separate. Next use the complementary rank-two residuals at omissions, support bounds and either spectral isolation or signed-cycle extension, rather than assume a reflection is a permutation.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), earlier [ProofAtlas low-corank framework](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof inaccessible), and the campaign's existing midpoint-moment arguments. [Rutz's distinct walk-sequence claim](https://aixiv.online/abs/2612.12018) was indexed, full text unavailable; no priority or correctness conclusion. Self-audited algebra only, no independent review or formal verification. Retain on research.
