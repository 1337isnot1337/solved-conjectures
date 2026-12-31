# Weighted profiles close the full cyclic (3,1) rank-two branch with repeated responses

31 December 2026. A restricted theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Under the ordinary rank-two adjacency discrepancy and disjoint cyclic split, if K=L_p direct sum L_q with dimensions (3,1), the two graphs are isomorphic without any assumption of distinct full walk responses. Thus the full (3,1) branch at walk corank four is excluded, in addition to the [full (2,2) branch](RANK-TWO-WEIGHTED-BALANCE-AND-TWO-TWO-CLOSURE.md). Other branches with spectator dimensions remain.

We rely exclusively on Leandre Rutz's weighted-count lemma in his [28 December manuscript, pinned source 6db60eec](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), as checked and attributed in the preceding note. Rutz's Theorem 1.1 already *claims* reconstruction for distinct walk rows without rank restrictions; the proof below targets repeated classes and does not claim priority for that part. The full Rutz theorem awaits independent review; only its weighted-count input is used here.

## 1. Preliminaries

Use the preceding notation x, D, K, p, q, Delta=A'−A=pq^T+qp^T; x is common in actual ordinary-card alignment, D is the span of same-response pair differences, p and q are balanced signed indicators, and K is the common invisible space. The [cyclic split](RANK-TWO-CYCLIC-SPLIT.md) gives disjoint supports X_*=support(Lp), Y=supp(q), K=Lp direct sum span(q), dim Lp=3. Let H=A[X_*], preserving Lp and with cyclic vector p. Cross coupling from Lp to Y is −q p^T/2.

By the preceding weighted edge obstruction, p in D or q in D. Any repeated pair lies entirely within one cyclic support, and its difference belongs to that piece: otherwise one balanced component of the disjoint-support decomposition would be a nonzero singleton. If q in D, pair its opposite signs within response classes; every such pair difference lies in the one-dimensional span(q), hence there is exactly one such pair and reflection negating q is a literal transposition. This conjugates A to A'. Thus for a hypothetical nonisomorphic mate we have p in D and q not in D.

Write D_p=D intersect Lp. It is exactly the direct sum of the full class-difference spaces of the repeated-response classes contained in X_*. Indeed each difference belongs to the corresponding disjoint piece, and these span D. Every active response class C (one on which p is nonzero) contains equally many plus and minus signs because p in D. For y in Y, the orthogonal projection of A e_y onto D_C (the class-difference space on C) is −q_y p_C/2 by cyclic cross coupling, where p_C denotes p restricted to C. Thus the adjacency values for u in C are

    A_uy = mean_{v in C} A_vy − q_y p_u/2.

There are both signs in C, so binary adjacency forces the mean to be 1/2 and every p_u nonzero. In particular **every active class is even-sized and fully signed by p**; no zero p position can share its class. Since dim D_p<=3, the only active possibilities are up to three classes of size two or a single class of size four.

## 2. Weighted stars propagate the balanced class directions

Define Q_a=q^T x^a and, for any positive integer t, u_t=p*x^t (coordinatewise product). Each p_C lies in D_p, so u_t is a rational extension of Lp. Put h_t=H u_t, embedded by zero outside X_*, and C_t=p^T u_t=sum p_v² x_v^t. The cross coupling gives

    A u_t=h_t−C_t q/2.

Because p in D, Delta x^a=p Q_a. The weighted star sum with center exponent t and two leaf exponents a,b is deck determined whenever t+a+b<n by Rutz's weighted-count lemma and homomorphism corollary. Subtract on the original aligned graphs, using the preceding cross formula:

    0= Q_a (A u_t)^T x^b + Q_b (A u_t)^T x^a + C_t Q_a Q_b
     = Q_a h_t^T x^b + Q_b h_t^T x^a.

Let d=dim D_p and let r_X be the number of distinct response classes met on X_*. Then r_X=|X_*|−d, because all class members lie in the same support and every repeated class contributes precisely its size minus one to d. As q not in D, there exists a first positive a with Q_a nonzero and a<=|Y|−1. If h_t is not in the rational extension of D_p, its balanced rational vector has a first positive nonzero power moment b<=r_X−1 by Vandermonde on the classes. For t<=d+1,

    t+a+b <= d+1+|Y|−1+|X_*|−d−1 <= n−1.

Thus the weighted equation is valid and its two-term sum is nonzero by minimality, with twice the same nonzero product when a=b. Contradiction. We conclude h_t in the rational extension of D_p for t=1,...,d+1. The distinct nonzero walk functions of the active classes give an invertible shifted Vandermonde matrix for the first g such powers, where g is the number of active classes (g<=d). Therefore

    H p_C in D_p  for every active class C.

Here the linear combinations may use rational functions, but H p_C is a constant vector; membership in the rational extension of a constant real subspace implies membership in that real subspace.

## 3. If D_p exhausts Lp

If d=3, Lp=D_p. Possible repeated-class size partitions with total excess three are 2+2+2, 3+2, or 4. In the first case its reflector is the product of three literal pair transpositions, giving isomorphism.

In the second, p can be nonzero only on the size-two class because its active classes must be even and fully signed. Since H preserves D_p, the cross block between the size-two and size-three classes has constant row sums and constant column sums: take inner products of H times within-class differences with the other class indicator, zero by preservation. A binary 2-by-3 block with constant row and column sums is all zero or all one (the relation 2r=3s in their integer ranges has only these two endpoints). It annihilates the balanced difference on the size-two class. The internal 2-by-2 block has that difference as an eigenvector; H p is therefore proportional to p, contrary to cyclic dimension three.

In the third, p occupies all four sites with two plus and two minus signs. The induced four-site adjacency preserves the whole balanced space, so is regular. The only regular simple graphs of order four are the empty graph, a perfect matching, the four-cycle, and the complete graph. Each has at most two distinct eigenvalues on the balanced space (matching eigenvalues ±1; four-cycle eigenvalues 0,−2; empty and complete have only one). Thus p cannot generate a three-dimensional cyclic space under H. This excludes d=3. The cases use no bound on full graph order: only the actual invisible-space dimension constrains the nontrivial response class sizes.

## 4. The dimension-two balanced subspace forces a remaining single pair

If p has four or more nonzero coordinates, then by section 1 and d<=2 it occupies two entire size-two classes. Their differences form a basis of D_p. Section 2 gives that H preserves their span, so the cyclic span of p has dimension at most two, contradiction. Hence p=e_i−e_j on one duplicate pair (up to sign and naming). By section 2, H p in D_p, and H p is not proportional to p because its cyclic dimension is three. Thus d=2. Since the active response class of p consists of exactly two sites, the only possible additional repeated class in X_* is another size-two class disjoint from it. Give its difference the name r. Then

    H p = a_0 p+c r,    c!=0,
    H r not in D_p=span(p,r),

where the second condition follows because otherwise H preserves D_p. In the full graph,

    A p= a_0 p+c r−q,
    A r= H r,

using ||p||²=2 and r orthogonal to p. In particular the non-D vectors q and H r are supported disjointly (Y and X_*, respectively), and H r is balanced.

## 5. A transposition and weighted paths finish the proof

Let T be the literal transposition on p's pair and Q the reflector negating Lp, so A'=Q A Q. Set A''=T A' T. It is a simple graph adjacency with the same ordinary deck as A. The product TQ negates precisely the perpendicular two-dimensional subspace of p in Lp. Its cross coupling to the rest of the coordinate space is only with p, through H p=a_0 p+c r; it has no coupling to Lq by orthogonality. Thus conjugation gives exactly

    A''−A = −c (p r^T+r p^T).

For example the original cross coefficient in this rank-two block is c/||p||²=c/2, and negation changes it by −c. Both p and r belong to D, so A'' x^a=A x^a for every nonnegative integer a. Also A'' has the same full walk function x: either use T preserving x and A'=Q A Q, or note that A''x=Ax and invert the full adjacency resolvent. We do **not** assume the transposed indices have preserved actual per-index matched cards. The weighted-count lemma is a graph invariant for each deck and its own full walk functions, so it applies to A,A'' with this common x without requiring a specified matching.

Let x_p and x_r be the duplicate response values on the two pairs. For any exponent a,

    p^T (x*A x^a)=−x_p Q_a,
    r^T (x*A x^a)=x_r J_a,    J_a=(H r)^T x^a.

The common neighbor profiles A x^a=A'' x^a allow subtraction of the path counts with successive weights a,1,1,b:

    0=(x*A x^a)^T(A''−A)(x*A x^b)
     = c x_p x_r (Q_a J_b+J_a Q_b).

Choose first positive nonzero moment indices a for Q and b for J, possible because q and H r are not in D. By Vandermonde among the distinct classes meeting their supports, a<=|Y|−1 and b<=r_X−1=|X_*|−3. So a+b+2<=|Y|+|X_*|−2<=n−2. This is strict enough for the weighted homomorphism count. Minimality makes the two-term sum nonzero, contradiction. This excludes the last full (3,1) possibility.

## 6. Audit and attribution

The positive weighted star and path inputs are from Rutz, not newly established here; no independent validity claim is made for the rest of his manuscript. The response classes are genuine full rational-function equality classes. Exact Vandermonde bounds apply to rational h_t as well as constant vectors because the field is characteristic zero and the nodes are pairwise distinct as rational functions. Balance removes the zeroth index, and all moment counts are below graph order. The projection onto D_C uses full K exhaustion and disjoint-coordinate cyclic pieces, not an assumption of actual twins. Even-class support follows from the binary cross edges and class mean, not from equality of diagonals. The d=3 internal biregular block argument uses symmetry and invariance of the whole class-difference space; the small H_C eigenvalue list is for an induced structure forced by the result, not a graph-order restriction. Finally the auxiliary transposition affects no full response class, and weighted sums are equal for any labeling using each graph's own full x; no claim of preserved actual card assignment is used. 
The general conjecture remains open. Spectator cases (2,1)+one spectator and invariant (1,1) with two spectators, and non-rank-two cases after weak realignment, require separate treatment. Direct written self-audit only; no independent review or formal verification. Keep on research, preserve the earlier Rutz overlap and attribution.
