# Entire 6k signed prism excluded by the four-simple-root arithmetic

30 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The [signed-prism pencil reduction](RANK-FOUR-SIX-TYPE-F6-6K-PRISM-PENCIL.md) excluded the scalar and three-root 6k cases. The last four-simple-root branch has regular rank-three conjugators at both labels of one matched type pair, yielding a finite necessary signed-size bound. Exact integer eigenvalue constraints leave twenty unsigned size profiles, all with matched type sizes equal. In each, the invisible adjacency has a simple explicit coordinate form; its binary midpoint constraints leave eight tuples, whose other two roots always coincide with one of its prescribed roots. This excludes the last branch. **All eleven proper connected six-type signed cores are now handled**, for common ordinary walk corank four and full-rank discrepancy, with arbitrary unchanged exterior and graph order. This is not full corank four or general reconstruction. Written self-audit and exact arithmetic certificate, no independent review/formal verification or priority claim.

## 1. Four-simple-root prism and the p-root gap

Use the signed-prism basis from the prior reduction. The paired type-indicator vectors are A_i,B_i, A_j,B_j, A_k,B_k. They form two positive triangles joined by a negative matching in the signed discrepancy, with each actual member's sign incorporated into its type-indicator. Let their respective positive unsigned sizes be a,b,c,d,e,f. Write

    p_i=A_i+B_i, p_j=A_j+B_j, p_k=A_k+B_k,
    z=A_i+A_j+A_k-B_i-B_j-B_k,
    p_sum=p_i+p_j+p_k.

The four invisible columns span K, and

    D=(zz^T+p_sum p_sum^T)/2-sum_t p_t p_t^T.

Every p_t and z annihilates ones. The remaining branch has four distinct simple invisible roots: alpha,beta at the denominator p, and gamma,delta at the other denominator q. The prior proof shows that alpha,beta are integers, and after relabeling and sign choices the sign vectors of their projector residues are

    l_alpha=p_i+p_j-p_k,       l_beta=-p_i+p_j-p_k.

Their perpendicular factor pairs are

    X_alpha=A_i+A_j-B_k,       Y_alpha=-B_i-B_j+A_k,
    X_beta=-B_i+A_j-B_k,       Y_beta=A_i-B_j+A_k.

Take alpha>beta, and put L=alpha-beta>0. The residues at alpha,beta are respectively X_alpha odot Y_alpha/L and -X_beta odot Y_beta/L. Write the two old p-root unit vectors as U_alpha X_alpha+V_alpha Y_alpha and U_beta X_beta+V_beta Y_beta; the primed ones flip their respective second coefficients. Put r_alpha=V_alpha/U_alpha and r_beta=V_beta/U_beta. The residue signs give r_alpha<0,r_beta>0. The earlier cross-root orthogonality relations with the two outside residues give

    c e=d f,       r_alpha²=a c/(b d),       r_beta/r_alpha=-b/a.

The gap formula from the unit norm of the alpha vector and its exact residue size is

    L=(||X_alpha||²/|r_alpha|+|r_alpha| ||Y_alpha||²)/2
     = [(a+c+f)b d+a c(b+d+e)] / [2 sqrt(a c b d)].

The numerator is a positive integer. Since L is a positive integer, the square root of the positive integer a c b d is rational and hence an integer. These are the unsigned arithmetic constraints used below.

## 2. Actual card skew bounds at the two i types

The key additional restriction is a uniform bound on the changed five-type supports at A_i and B_i omissions. We give the regular card conjugators explicitly in terms of their spectral construction; they need not be symmetric.

At either of these types all four simple invisible roots are visible. Both p-root factor pairs partition all six types, with nonzero unit-vector coefficients. The simple gamma,delta residue pairs are p_i and independent combinations W_gamma,W_delta of p_j,p_k (as proved in the four-simple-root reduction), so the p_i evaluation is nonzero at both i types.

At a particular A_i omitted label, choose the signs of the four primed unit eigenvectors to agree in evaluation with the old vectors at that label. For alpha this means the eigenvector difference is along Y_alpha; for beta it is along X_beta. The outside-root differences are along W_gamma,W_delta, spanning p_j,p_k. Thus their common difference range is

    S_A=span(p_j,p_k,-B_i+A_k-B_j).

Indeed X_beta-Y_alpha=p_j-p_k, and the last displayed third direction is Y_alpha. It is three-dimensional and supported precisely on the five types other than A_i. Similarly at a B_i omitted label the difference range is

    S_B=span(p_j,p_k,A_i+A_k-B_j),

with support all five types other than B_i. It follows from the difference directions X_alpha,Y_beta, whose difference is again p_j-p_k. Each of these three-planes lies in K and vanishes at its respective omitted coordinate.

The projections of the old eigenbasis and the chosen primed eigenbasis onto S-perpendicular coincide for the relevant S. Since both bases are orthonormal, their projections onto S have equal Gram matrices. The projections of an entire basis of K onto S span S; equal Gram matrices give the same relations among them, and define an orthogonal map on S taking every old projection to its primed counterpart. Extend it by identity on S-perpendicular, giving a regular orthogonal matrix Q with Q A Q^T=A', Q fixing ones and the omitted coordinate, and im(Q-I)=S, rank three. Equality of the range follows from the three independent eigenvector differences. In particular no unwarranted symmetry of this conjugator is assumed.

For an actual matching U of the deleted cards, put B=q^T U with q the survivor restriction of Q. This residual commutes with the old card, fixes its ones/walk space, and is symmetric: all full invisible roots were visible at the omission, so the usual apex zero-extension argument bounds each invisible eigenspace of that card by one dimension. To see the latter dimension fact directly, extend a card-invisible eigenvector by zero at the omitted site; its full eigen-equation residual is supported at the single omitted coordinate. Pairing that residual with an original visible invisible eigenvector at the same root forces it zero, so the surviving dimension is bounded by the original invisible eigenspace's zero-coordinate dimension. For other roots the residual coefficient gives an injective one-dimensional map unless there exists a full invisible eigenvector, already treated.

Thus the exact skew identity is

    U-U^T=(q-I)B-B^T(q^T-I),

and rank(U-U^T)<=6. At equality its image contains the three-plane S by saturation of the two rank-three summands. A permutation's non-involutory cycle union has size at most twice its skew rank: an odd cycle of length k contributes k-1, an even cycle k-2, and k<=2 rank for k>=3. In particular rank at most six allows at most twelve sites and rank at most four allows at most eight.

At an A_i omission its rational discrepancy column is a sign multiple of

    u(z-p_i)+v p_j+w p_k,

and at B_i the corresponding reversed z contribution. Here u=1/(2p), v=(p+R)/(2pq), w=(p-R)/(2pq), with R of degree at most one and R(alpha)=-q(alpha),R(beta)=q(beta). Both five-type supports are full changed rational support. Indeed their opposite i type has a nonzero multiple of u, and the remaining four type evaluations are v±u,w±u. None is identically zero: v=u would force R=q-p, contrary to R(alpha)=-q(alpha) at the distinct p/q roots; v=-u would force R=-(p+q) of degree two. Similarly w=u is ruled out by R(beta)=q(beta) and w=-u by the degree bound. Thus the changed support consists exactly of the five types other than the omitted type, matching S_A or S_B's coordinate support.

All changed sites with individually unique full walk response must lie on actual non-involutory cycles, by the fixed-line paired-point argument: a fixed point cannot transport different old/new points, and a transposition between distinct full-response slopes would identify both points with the unique line intersection. We account for repetitions rather than assuming global distinctness. In the prism basis, a general invisible vector has evaluations c_t±u_0 at the two types of each matching pair. If u_0!=0, at least one type in each of the three pairs is nonzero; if u_0=0, nonzero c_t occupies the whole matched pair support. Hence a literal two-coordinate difference in K requires a matching-pair support of total size two, with both types singletons. No repeat involves an exterior coordinate. Thus at most one changed repeated site comes from the i pair if a=b=1, and at most two from each of the other pairs if c=d=1 or e=f=1 respectively.

## 3. Necessary finite unsigned size constraints

Let N=a+b+c+d+e+f, and put

    R_0=1_(a=b=1)+2*1_(c=d=1)+2*1_(e=f=1).

At A_i the number of individually unique changed sites is at least N-a-R_0, and at B_i at least N-b-R_0. Hence

    N-a-R_0<=12,       N-b-R_0<=12.

If either of these lower counts is at least nine, the actual permutation skew rank at that omission is at least six (rank four allows at most eight), hence exactly six. Its skew image then contains the whole regular plane S_A/S_B by saturation, whose coordinate support is all five changed types. Consequently at that omission the *full* changed size N-a or N-b is at most twelve, including repeated labels. This adds the two necessary implications

    N-a-R_0>=9 => N-a<=12,
    N-b-R_0>=9 => N-b<=12.

Because R_0<=5, each of N-a,N-b is at most seventeen. Each consists of five positive sizes and thus each individual size in either sum is at most thirteen. Their union includes all six types. This proves a finite bound on active multiplicities, not on total graph order; the certificate uses the harmless upper bound fourteen.

Each a+b,c+d,e+f is even by balance of p_i,p_j,p_k. The signed sum over the first triangle equals zero because those three columns and z are balanced, so a+c+e is even as well. Also c e=d f and the gap L is the positive integer in section 1. Both alpha,beta are eigenvalues of the induced active adjacency: their eigenvectors vanish outside the active core, so restricting the eigen-equations to that core preserves them. By the maximum absolute coordinate bound each such eigenvalue has absolute value at most N-1. Thus L<=2(N-1).

These conditions are all exact in integers. In particular since L is rational nonzero with positive integer numerator in its formula, a c b d is a square; test the square and the integer division directly.

The [accompanying standalone arithmetic certificate](sixk-prism-four-simple-check.js) enumerates all positive sizes up to fourteen subject to the bounds just proved. It derives f=c e/d with exact divisibility, and checks all parities, the two unique-count upper bounds and saturation implications, the square and gap divisibility and the eigenvalue-gap bound. It finds exactly twenty labeled size profiles. Every one satisfies

    a=b,       c=d,       e=f,       L=a+c+e.

The twenty triples (a,c,e), obtained after this paired equality check, are:

    (1,1,2) (1,1,4) (1,2,1) (1,2,3) (1,3,2) (1,4,1)
    (2,1,1) (2,1,3) (2,2,2) (2,3,1)
    (3,1,2) (3,2,1)
    (4,1,1) (4,1,3) (4,2,2) (4,3,1)
    (5,1,2) (5,2,1) (6,1,1) (8,1,1).

The computation uses exact integer products and a checked integer square root, no approximation or numerical eigenvalue selection. The bound and arithmetic filters are necessary for all arbitrary graph orders.

## 4. Paired equality forces an exact one-parameter operator

Because all remaining sizes satisfy a=b,c=d,e=f, z is perpendicular to the mutually perpendicular p_i,p_j,p_k, whose squared norms are 2a,2c,2e. The p-root unit-vector relative ratios now have absolute value one, with signs r_alpha=-1,r_beta=+1. Thus the old alpha direction is l_alpha=p_i+p_j-p_k and the old beta direction is z; the primed directions are respectively z and l_beta=-p_i+p_j-p_k. In particular A preserves span(z) and its perpendicular inside K, the p-coordinate space, and A' does likewise. Let A_P denote the restriction to that latter space in the signed basis (p_i,p_j,p_k).

The coordinate entries of A_P are integers. For each signed column p_t, A p_t is an integral full vector, and within this p-coordinate space its coefficient on p_r is exactly its signed evaluation at any of the nonempty r types, an integer. The same observation applies to A' and their difference. Write B=A_P-beta I; beta is an integer from the preceding rational-root argument.

We have

    B l_alpha=L l_alpha,        B l_beta=-D_P l_beta,

where D_P denotes the discrepancy operator on this p-basis (not its bilinear coefficient form). In this basis

    D_P p_t = n_t p_sum-2 n_t p_t,     (n_i,n_j,n_k)=(a,c,e).

This follows from the Gram squared norms and the D coefficient formula. Using l_alpha=(1,1,-1), l_beta=(-1,1,-1) and L=a+c+e, direct multiplication gives

    D_P l_beta=(L-2e,-L,L-2a).

Hence subtracting the two B equations gives B p_i=(a+c,0,-a), and adding gives B(p_j-p_k)=(e,L,-L+a). Self-adjointness of A in the diagonal Gram matrix diag(2a,2c,2e) then fixes the remaining cross coefficients. Writing u=B_jk, a single integer parameter, we obtain the exact coordinate matrix

    B=[ a+c      0       -e ;
         0       u+L      u ;
        -a       v        v+L-a ],

where v=(c/e)u must also be an integer. Thus no search over general adjacency matrices remains.

## 5. Binary midpoint conditions and the final contradiction

Let F_P=A_P+D_P/2. The diagonal entries are

    beta+c+a/2,
    beta+u+L-c/2,
    beta+v+c+e/2.

Its j,k off-diagonal entry (row j,column k) is u+e/2. All these are coordinates in the signed p-basis. At a type row on pair r, the changed midpoint blocks have entries 1/2. Subtracting half the all-ones contribution (every p_t annihilates ones), the only unchanged contribution to (F p_t)_i is the signed sum on exactly one type of that pair t: for a different pair t it is the opposite triangle's type, while for t=r the source's own type. Since the paired sizes agree, it follows that off-diagonal coordinate F_(r,t) lies in [-n_t/2,n_t/2]. The diagonal coordinate lies in [-n_r/2,n_r/2-1], since its own zero loop contributes -1/2 after dividing out the actual row sign. This bound holds with arbitrary actual sign distribution, including repeated pairs.

In particular

    -a-c<=beta<=-c-1,      -e<=u<=0,

and the three displayed diagonal entries obey their respective bounds. These are necessary, not assumed sufficiency conditions. The certificate enumerates the finite integer beta,u ranges, requires e dividing c u, and checks the three doubled diagonal inequalities with exact integers.

Finally the eigenvalues of B must be L and the two distinct remaining shifted roots gamma-beta,delta-beta. Write their sum S=tr B-L and product Q=(S²-(tr B²-L²))/2, again exact (twice Q is an even integer). They must satisfy S²-4Q>0, Q!=0 and L²-S L+Q!=0, because gamma,delta must be distinct from each other and from alpha,beta.

Only eight tuples pass the midpoint bounds. Their exact values are:

| a,c,e | beta | u | L | S | Q | L²-S L+Q |
|---|---:|---:|---:|---:|---:|---:|
| 1,1,2 | -2 | -2 | 4 | 2 | 0 | 8 |
| 1,1,4 | -2 | -4 | 6 | 2 | 0 | 24 |
| 1,2,1 | -3 | 0 | 4 | 6 | 8 | 0 |
| 1,2,3 | -3 | -3 | 6 | 3 | 0 | 18 |
| 1,3,2 | -4 | 0 | 6 | 9 | 18 | 0 |
| 1,4,1 | -5 | 0 | 6 | 10 | 24 | 0 |
| 2,1,3 | -3 | -3 | 6 | 3 | 0 | 18 |
| 2,3,1 | -4 | 0 | 6 | 9 | 18 | 0 |

Every tuple has Q=0 or L²-S L+Q=0. Thus one outside simple root coincides with beta or alpha, contradicting the four-simple-root hypothesis. No eigenvalue approximation or actual graph construction is used. The complete arithmetic certificate is [sixk-prism-four-simple-check.js](sixk-prism-four-simple-check.js), run directly with assertions of the twenty size profiles, eight midpoint tuples and zero distinct-root survivors. An exploratory independent calculation of these integer inequalities also obtained the same twenty/eight/zero counts; the published version explicitly uses a checked integer square root and exact divisions.

This excludes the remaining four-simple-root branch. Together with the scalar and three-root exclusions in the preceding prism pencil proof, it closes the entire 6k type.

## 6. Scope and audit

The regular card conjugator is built from the full old/new eigenbases after selecting signs to fix the actual omitted-coordinate evaluation. Its three-dimensional difference range and the correct transpose in the skew expansion are checked before saturation is used. Full visible roots at both i-type omissions give a symmetric commuting residual, even though the regular conjugator itself need not be symmetric. The changed five-type support is exact because the two p/q quadratics are distinct with the specified opposite R evaluations. Repeat discounts are upper bounds that include the possible singleton matching pairs. They give proven finite unsigned size intervals for all possible arbitrary-order graphs, not a hillclimb or total-order case. The integer-root gap and parity checks use the common rational invisible invariant space and actual signed-column balances. In the final B matrix, the coordinate Gram weights are retained in the off-diagonal symmetry condition, and binary midpoint self-loop exclusion is included with the correct one-unit asymmetry. The final obstruction is repeated roots, rather than empirical failure to construct a graph.

This establishes full closure of the eleven proper connected six-type classes, together with the earlier closures of all seven- and larger-type classes. Four of the eight proper connected five-type classes and the smaller/disconnected/rank-two discrepancy cases at walk corank four still remain. Neither general corank four nor unrestricted Kelly–Ulam is solved. Credit [Stanić's rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/) and [ProofAtlas earlier low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) may overlap the distinct-response subcases but the full manuscript remains inaccessible; this analysis explicitly permits repeated singleton pairs. No exact earlier signed-prism arithmetic exclusion located in bounded review, no validation/priority conclusion. Direct self-audit only, no independent mathematical review or formal verification; retain on research.
