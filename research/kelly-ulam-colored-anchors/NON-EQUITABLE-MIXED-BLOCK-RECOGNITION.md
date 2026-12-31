# Recognition of non-equitable mixed blocks up to literal pair transpositions

31 December 2026. Partial research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The earlier class-balanced reduction was for actually aligned rank-two differences. This file gives **arbitrary discrepancy-rank recognition** of the mixed blocks for singleton/pair response classes, using weighted stars and an adaptive support argument. It does not require original equitability. General Kelly–Ulam remains open. We use [Rutz's earlier pinned Section 2 positive weighted homomorphism-count lemma](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex).

## 1. Common class compression and possible mixed supports

Let A,A' be actual aligned ordinary deck mates with corresponding full ones responses x. Suppose all response classes are singletons or pairs, m pairs, s singletons, n=2m+s>=3, r=m+s distinct class values. Let S be their common class-constant subspace, D its perpendicular, and use its orthonormal constant and signed-pair bases. Without assuming equitability, write

    A=[[C,M],[M^T,F]],   A'=[[C',M'],[M'^T,F']].

Assume C=C'. This is already an ordinary-deck fact whenever s<=3, regardless of whether A preserves S: the class-aggregate weighted edge polynomial proof in [recognition of equitable response classes](RESPONSE-PAIR-SINGLETON-RECOGNITION-AND-LINEAR-SEPARATION.md) uses a polynomial of degree <=s−2, with singleton diagonal roots yielding a squared difference factor. It vanishes for s<=3 before any equitable variance argument is used. The same common compression holds for arbitrary s if there are enough degree-isolated classes to make the product of row/column factors and squared difference degree exceed s−2 (in that file, 2b0+2>s−2). Thus the following is applicable within a directly recognized class of ordinary deck comparisons, not an assumption of class-labelled card access.

For a paired class i, let R_i be the set of other response classes j for which the bipartite adjacency block between i and j is neither empty nor complete. These sets are common to both graphs, since C_ij is the total number of edges between the two classes divided by sqrt(|C_i||C_j|). In the constant basis coordinates, both M_i and M'_i (their signed-pair columns) have support contained in R_i: an empty/full block has equal paired-vertex neighbor counts, and within its own pair the symmetric zero-diagonal adjacency has equal row sums. Write d_i=|R_i|, and let P0 be the potential-pin set of pairs with R_i nonempty, of size k0. Every other mixed column is zero in both graphs.

In fact both M_i,M'_i lie in the same constant vector space

    N = (class-normalized full walk span)^perp in S.

Indeed each walk vector A^j 1 is constant in every response class by definition, and its image A^(j+1)1 remains so. The D coordinate of A applied to that S vector is zero, proving M^T annihilates the walk span. The corresponding walk vectors and their values agree in A'. Thus the same statement holds for M'. Define N_i to be N intersected with the class-coordinate support R_i. This space is common, and may be considerably smaller than the mere support size.

For each class-coordinate response power put f_a(C_j)=sqrt(|C_j|) x_j^a. Define tau_i as any nonnegative integer such that

    v in N_i and v^T f_a identically zero for a=1,...,tau_i
       implies v=0.

Here v is a constant vector; the equalities are rational functions of the common resolvent parameter, not evaluations at a single numerical value. Existence follows from Vandermonde since f_0 is already annihilated by N. In particular, for d_i>=1 one may safely choose tau_i=d_i−1; if N_i=0 take tau_i=0. Smaller tau_i may follow from independence of the Laurent coefficients of early power functions. This is a concrete condition on the existing full response and walk span, not on a guessed mate.

## 2. Weighted mixed Gram recognition

Let U_i(a)=f_a^T M_i and U'_i(a)=f_a^T M'_i. Both vanish for a=0,1 (degrees and the walk equation). For a,b,t positive integers with a+b+t<n, compare ordinary weighted homomorphism counts of a two-leaf star with leaf exponents a,b and center exponent t. In the (S,D) basis its value is the inner product of A x^a and A x^b with diagonal center weights x^t. These weights preserve the orthogonal S,D split, and multiply each signed-pair direction i by its response value x_i^t. The common quotient compression means the S components of A x^a and A' x^a equal C f_a, and similarly for b. Thus their contribution cancels and we obtain

    sum_i x_i^t [U_i(a) U_i(b)−U'_i(a) U'_i(b)] = 0.          (1)

Any column known to agree up to one fixed sign may be removed from this sum for every a,b,t. Let P consist of the remaining possible differing columns, k=|P|. For fixed a,b with a+b<=n−k−1, take t=1,...,k. Strict total exponent <n holds, and positive-power Vandermonde on the k distinct nonzero paired response values implies

    U_i(a) U_i(b)=U'_i(a) U'_i(b)   for every i in P.          (2)

Suppose i in P satisfies 2 tau_i<=n−k−1. Then all moments up to tau_i have their full pairwise product matrix equal. If M_i=0, the diagonal cases force every U'_i(a)=0 up to tau_i; injectivity on N_i gives M'_i=0 too. If M_i nonzero, choose a<=tau_i with U_i(a) nonzero. Its squared equality gives U'_i(a)=epsilon_i U_i(a) for one constant epsilon_i in {+1,−1}, since the rational function field has characteristic zero and no zero divisors. The cross-products with every b<=tau_i then give U'_i(b)=epsilon_i U_i(b). Injectivity on N_i gives

    M'_i=epsilon_i M_i.

Thus column i may be removed from (1) at all exponent choices, not merely at the truncated ones. No sign choice is made pointwise in the resolvent parameter.

## 3. Adaptive formal reduction

Initially k=k0. Repeatedly choose any unresolved column with 2 tau_i<=n−k−1 and resolve it by the preceding proof, decreasing k by one. If all possible columns peel, compare A' after the literal transposition of precisely those pairs with epsilon_i=−1. In the orthonormal basis this fixes S and negates the selected signed directions. Consequently the new comparison has common C,M and a discrepancy supported on D (both sides). It retains the ordinary deck and common full x. This is the exact class-balanced setup of the earlier [pinned switching analysis](RANK-TWO-PAIR-TRANSPOSE-AND-PINNED-PATHS.md), with no constraint on the original discrepancy rank.

A convenient sufficient condition is to sort the potential pins so that tau_(1)<=...<=tau_(k0) and require

    2 tau_(j) <= n−k0+j−2    for j=1,...,k0.

Using only support sizes and tau_i=d_i−1, it is enough that the sorted possible mixed support sizes satisfy

    2 d_(j) <= n−k0+j        for j=1,...,k0.

In particular the uniform support bound 2 max d_i<=n−k0+1 suffices. The adaptive version is stronger when smaller supports can be recognized first. Every statement is at arbitrary order and walk corank. We do not assume the possible-pin set is the actual pin set.

## 4. Complete mixed recognition at one missing class-walk direction

There is a complementary criterion that can hold even when possible support sizes are large. Suppose the full walk span has rank r−1, so N is a line spanned by a nonzero constant class-coordinate vector w. Then

    M_i=mu_i w, M'_i=mu'_i w

for real constants mu_i,mu'_i. Both are zero if w_i!=0, by the within-pair mixed coordinate at its own class. Hence their possible support as a family of columns is confined to the k1 paired class indices where w_i=0. Let d be the number of nonzero coordinates of w over all response classes. Since w annihilates f_0 and is nonzero, choose the least positive exponent a with w^T f_a nonzero, with a<=d−1.

Apply (1) with both leaf exponents a, and t=1,...,k1, on just these possible pins. If

    2(d−1)+k1<n,

the strict weight bound and Vandermonde give mu_i²=mu'_i² for all i; cancel the common nonzero function (w^T f_a)^2. Thus each mixed column agrees up to sign, and a literal pair-transposition reduction gives common M as before.

In the all-pairs case n=2m, r=m, d+k1=m, this cost condition is **automatic**:

    2(d−1)+k1 = 2m−k1−2 < n.

Common C in this case was proved directly from the weighted edge identity. Therefore every ordinary deck comparison of an all-pair response graph with full walk rank m−1 reduces to a class-balanced signed switching problem, at arbitrary discrepancy rank and without equitability. The full walk rank m case has M=0, already known. For mixed pair/singleton class sizes, the displayed strict cost suffices whenever C is recognized.

This is not a proof that every resulting signed switching problem is trivial: when M is nonzero, its pin signs must be fixed, and general cycle signs or costly pinned paths can still obstruct the conclusion. The significance here is eliminating the entire unknown mixed block up to literal relabeling for these structural classes.

## 5. Audit and attribution

All weighted identities use positive integer exponents of strict total <n; f_0 is used only for the exact common walk relation and Vandermonde support bound. The star formula is in the orthonormal block basis, where the diagonal weights preserve the split because full response functions are constant within classes; it does not require A preserving S. The common C lemma is invoked only through its class-aggregate part, prior to any equitable hypothesis. Possible mixed supports are deduced from total edge counts, not actual adjacency labels inside cards. The product matrix determines mixed moments up to sign globally in the rational function field; the reduction uses an actual vertex permutation and does not require the original card matching to survive.

The ordinary weighted count lemma is credited to Rutz's exact 28 Dec pinned source, with no reliance on the all-distinct theorem. Classical signed switching and previous primary source review are documented in the pinned paths/layer files and #156 four-hour checkpoint. No identical arbitrary-rank non-equitable mixed recognition criterion located in the bounded source review; no novelty or priority certification. Self-audited structural partials only, no independent or formal verification. The unrestricted named conjecture remains open. Retain on research pending the review gate.