# Four-site bound on the active R line of every unequal-leaf core

30 December 2026. Restricted ordinary-deck result on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In every unequal-leaf 6e/5f branch, the R line r coupled to the four-site leaf x has exactly four sites. This follows from the now-decoupled realigned rank-two discrepancy, complementary residual determinant bound, and an eight-cycle spectral compression. In particular **5f with large leaf coupled to k is entirely excluded**: the mixed support l already has at least four sites, while k additionally contains its nonempty pure type. The other unequal branches and general conjecture remain open. The proof is analytic and applies to arbitrary graph order and exterior. Self-audited, no independent review or priority claim.

## 1. Scalar row and complementary residuals at an x omission

Use [the all-mixed unequal decoupling](RANK-FOUR-F4-UNEQUAL-ALL-MIXED-DECOUPLING.md). The common invisible space K has dimension four, orthogonal decomposition into span(x,s) and a two-dimensional invariant plane W, with

    s=r+epsilon y, ||x||²=4, ||y||²=2,

and K_ext=span(y,r,r')=span(s)+W supported outside X=supp x. The literal y-swap realignment A_2=Q_x A Q_x preserves the matching at every x site v. The exact full resolvent difference is (x odot s)/p(Z) with p the active quadratic. At an x omission the discrepancy row is thus a nonzero scalar times s.

Every actual permutation cycle meeting supp r contains all of supp r: the signed-cycle sum argument says the signed restriction of s to that cycle is in K, hence its restriction to the R shore has the form a r+b r'. At a pure r' type, where present, vanishing of s forces b=0. Otherwise (5f with r=k), a pure r type makes a one of 0,1, and both nonempty mixed types force a+b and a-b both in {0,1}, hence b=0. In either case a is 0 or 1, and a cycle meeting r has a=1. This uses the retained actual cycles and the rational ones-response alignment; the two y sites may be on another cycle and are not counted as uniquely changed sites here.

Let U be the actual matched permutation at v. There are two orthogonal conjugators fixing v, q_1=Q_s and q_2=Q_Kext, where Q_s negates s, and Q_Kext negates the entire exterior invisible space K_ext. Both reverse the active cross coupling while commuting with the rest of the full adjacency; the second additionally negates the invariant W plane, which does not change A on W. They fix x and hence e_v. Define B_i=q_i U on the survivors. Each commutes with the old card and fixes its walk space.

At v both distinct roots of the active x,s plane are visible (the projection onto x is nonzero and the off-diagonal coupling nonzero). The W plane is entirely unseen. Its two roots are distinct, since any original invisible eigenspace injects into the original L shore span(x,y), and W is supported outside x, so a two-dimensional eigenspace in W could not inject into the single y direction. A W root coinciding with an active root is visible and doubled, thus cannot contribute to the residual skew rank by the invisible-card dimension bound. At each unseen simple W root, its invisible-card eigenspace has dimension at most two. The relative factor q_2 q_1 is -I on W and +I elsewhere. On any such two-dimensional card eigenspace it negates the surviving original unseen eigenvector and fixes the line perpendicular to it. Thus it toggles the determinant of the two residual blocks. Since a plane reflection is symmetric, only one of the two residuals can contribute a rotation there. Exactly as in the double-four complementary argument,

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew U)<=2+rank(skew B_1)<=6.

At equality in the rank bound with B_1, its skew range and s both lie in N=range(U-U^T). If B_1 has skew rank four, its range contains both original unseen eigenvectors spanning W, and B_2 is symmetric. We use these statements only after checking the relevant equality or skew rank.

## 2. Bound the cycle containing r

Write C for the unique cycle containing supp r and m=||r||², a positive even integer at least four in the unresolved cases. Since rank(skew U)<=6, C has length at most eight, so m<=8.

Suppose the skew rank of U is six. The rank bound with B_1 saturates, B_1 has skew rank four, and N contains s and W and hence all K_ext. Thus every site in the y support and in the R collar lies in the union of non-involutory cycles. If m=8, the at-least-eight-site C uses all rank six, but there are two additional y sites that cannot fit. This rules out m=8.

Suppose m=6. At rank six, if C has exactly six sites, it consists of the r support. A balanced vector r with six entries ±1 on a six-cycle cannot belong to N, since its sum separately on each three-site parity class would have to be zero. But r belongs to K_ext inside N. Thus C would have length seven or eight, accounting for the entire skew rank. Since it must contain all y and R sites (at least eight), it has length eight. Its sites are exactly supp r plus supp y, so R has no sites outside supp r. This is possible only in 5f with r=k, r'=l, and m=6; the pure k type is positive even, while l has at least four mixed sites, so l has exactly four and pure k has exactly two. We exclude this final eight-cycle in section 4.

It remains for m=6 to consider skew rank four; it cannot have rank below four since C contains six sites. Then C is exactly the six-site r support, and every other cycle is involutory. If B_1 has skew rank two, the rank bound saturates, so N contains s: if epsilon is zero then s=r and the parity-class contradiction applies; otherwise s has a nonzero y component outside C, where N vanishes. Both impossible.

The only other option is rank(skew B_1)=4 (zero would force U rank at most two). Then B_2 is symmetric. Hence q_2 U q_2=U^T, so q_2 preserves N and anticommutes with the skew operator restricted to N. The latter is invertible on N; it bijectively exchanges the positive and negative q_2 eigenspaces there. These have equal dimensions two. In particular dim(K_ext intersect N)=2.

But N is supported exactly on the r six-cycle. A vector of K_ext supported there has no y component. If a pure r' type exists, its coefficient of r' must vanish, so that intersection has dimension at most one. Otherwise the only case is 5f r=k, and the intersection lies in the two-dimensional R plane. Having dimension two would put r itself into N, contradicting the same odd parity-class sums. This excludes rank four for m=6.

## 3. Eight-cycle reflection eigenspaces

For the exceptional eight-cycle from section 2, q_2 is symmetric as a residual conjugator in the sense that B_2=q_2 U is symmetric. All of K_ext is supported on C and lies in N. On C write C also for the permutation matrix. Then

    q_2 C q_2=C^T.

In particular q_2 commutes with S=C+C^T and anticommutes with C-C^T. The eight-cycle's skew range N has three orthogonal two-dimensional frequency planes, at frequencies 1,2,3; their eigenvalues for S are respectively sqrt(2),0,-sqrt(2), all different. (The constant and alternating lines lie in the skew kernel.) Each plane is invariant under q_2 by commutation with S. Anticommutation with the invertible skew on each forces each of its positive and negative eigenspaces there to have dimension one. Thus K_ext, the negated three-plane, contains precisely one line in each of the three frequency planes and is itself S-invariant.

## 4. The exceptional eight-cycle is impossible

In this remaining 5f case write r=k and r'=l. On C there are exactly two y sites and six k sites (of which four are mixed and two pure k). Since y lies in N, its two opposite signs must lie on the same parity class of the eight-cycle. Up to rotation, reversal and global y sign, the y sites are at 0 and j with j=2 or 4; take y=e_0-e_j.

If j=2, the vector S y has exactly two nonzero entries, of opposite signs, on R: the shared neighbor cancels. This is not possible for a nonzero vector in R=span(k,l). To see this, l has four nonzero sites; any combination with nonzero k coefficient is nonzero on both pure k sites and on at least one of the two mixed types (otherwise the coefficients would both be zero). Thus every nonzero R vector has at least three nonzero entries. But S y belongs to K_ext by invariance and has no y entries. Contradiction.

If j=4, S y has four entries ±1 on R, at positions 1,7,3,5, and is zero elsewhere. Such a vector in span(k,l) must be proportional to l. Indeed a nonzero k coefficient forces both pure k sites nonzero; to vanish at any mixed site the l coefficient must have the same absolute value as the k coefficient, and then the opposite mixed type has double the magnitude on pure k. This is incompatible with all nonzero entries having absolute value one. With no mixed zero the support would be six, also impossible. Consequently S y=±l, and the two pure k sites are exactly the remaining positions 2 and 6. Directly

    S² y=2y.

Thus span(y,l) is S-invariant and has no projection to the zero-eigenvalue frequency plane of S (its restriction has eigenvalues ±sqrt(2)). The three-plane K_ext has a nonzero third line in this zero-eigenvalue plane by section 3. For a vector z on that line, S z=0 on the eight-cycle gives z_{i+2}=-z_i for all i modulo eight, hence z_4=z_0 and z_2=z_6=-z_0. However all vectors of K_ext have opposite entries at the two y sites, since only y is nonzero there. Therefore z_0=z_4=0, and also z_2=z_6=0. The other two directions y,l both vanish at these pure k sites. Hence every vector of K_ext would vanish at positions 2,6, contrary to k. This excludes the exceptional eight-cycle.

Combining all cases, m=||r||²<=4, and the previous lower bound makes it exactly four.

## 5. Consequences and scope

For 5f r=k (large leaf coupled to k), its support includes the entire mixed l support, already at least four sites, and its own nonempty pure k type. Hence ||r||²>4, contradiction. The other orientation 5f r=l has exactly four mixed sites, and 6e in either orientation now has r support four, with positive pure r type and both mixed types. Since the mixed total is even by the preceding Gram parity theorem, in 6e this forces one of each mixed type and exactly two pure r sites. The other R direction's support is not yet bounded by four, and both epsilon possibilities are retained. No full reconstruction claimed.

The audit checks that the scalar cycle restriction is applied to s only after active-plane decoupling; r itself need not be the full new opposite signed vector if epsilon is nonzero. The q_2 residual determinant toggle uses W roots only when unseen and simple, and never supposes the entire invisible spectrum simple when not established. At rank four with B_1 skew four, q_2 preserves N by residual symmetry, not by unjustified saturation of its rank-three bound. The exceptional 8-cycle frequency spaces are distinguished by the exact S eigenvalues; y parity follows from N and the same signed support argument. All graph exterior and order remain arbitrary.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank framework](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), and [Shabbir GM-switching working note](https://amessbee.github.io/reconstruct/) (author summary accessible; full linked source unavailable) credited; [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed abstract accessible, full proof unavailable, repeated-pair branch outside its advertised scope. No exact earlier support proof located in bounded review, priority uncertain. Self-audited only; no independent review or formal verification. Retain on research.
