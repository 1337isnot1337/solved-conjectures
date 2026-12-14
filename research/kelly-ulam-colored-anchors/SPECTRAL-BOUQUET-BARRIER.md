# Kelly–Ulam reconstruction: a barrier for degree-indexed spectral data

**Status:** Working result about information lost by a particular reconstruction method. This is not a counterexample to the Kelly–Ulam conjecture or to polynomial reconstruction of the characteristic polynomial. Direct written self-audit only; no independent review, formal verification, or priority claim.

The [pseudoforest spectral reconstruction theorem](SPECTRAL-PAIRED-DEGREES.md) uses the ordinary deck to recover class-indexed traces of the resolvent on the nonconstant subspace. It identifies one matching permutation around each unicyclic component. Cactus components with several cycles cannot be handled by an unrestricted extension of that spectral method. Below, an unbounded family has the same ordinary characteristic polynomial and the same vertex-deleted characteristic polynomials indexed by the omitted vertex's degree, while the actual vertex decks differ. The common link graph is a bouquet of triangles. Up to an overall reversal, an independent inversion choice on each cycle is lost.

## 1. Inverting a cycle in a bouquet

Let the base graph consist of simple cycles meeting only at a common root class o. Suppose all base classes have the same size r and their nonconstant blocks are permutation matchings. Let all other blocks vanish on the zero-sum spaces of these classes, and let internal blocks act by a known scalar on each zero-sum space. For example, complete joins and empty joins vanish, and uniform internal blocks meet the scalar condition. Let T be adjacency restricted to the sum of all class zero-sum spaces. In each cycle, independently choose the within-class orders so that only the edge back to o carries a possibly nonidentity permutation P. Its action on the zero-sum space is orthogonal; we write P for that restriction.

For purposes of characteristic polynomials work with xI-T as a rational block matrix over the variable x. Delete the root block. Each remaining arm is a path of scalar blocks times the identity on the fiber space. Thus its inverse consists of scalar entries times the same identity. The connection from the root to an arm has two terms, one an identity map and the other P or its transpose, with real signs that may be absorbed into the scalar coefficients. The arm contribution to the root Schur complement is therefore a scalar multiple of the identity plus a scalar multiple of P+P-transpose. All scalar functions depend on the path lengths and the known scalar blocks, not on the direction of the cycle permutation.

Consequently the Schur complement Z at the root, its determinant, and the root resolvent block Z-inverse are invariant when any subset of the cycle permutations is replaced by their inverses. The determinant of xI-T is the determinant of Z times that of the arms, so its characteristic polynomial is unchanged. These identities hold for large real x and then as rational identities.

For a nonroot class i in an arm carrying permutation P, the i-th diagonal resolvent block consists of the scalar arm diagonal plus the correction from the root. In one choice of orientation this correction is

> (f I + g P-transpose) Z-inverse (f I + g P),

where f and g are scalar rational functions from the inverse arm. Its trace equals the trace of Z-inverse times

> (f^2+g^2) I + f g (P+P-transpose),

by cyclicity and orthogonality. The same expression is obtained if the orientation in the block formula is reversed. This proves invariance of the classwise trace at every class, without assuming the cycle permutations commute with one another or with Z. It does not generally imply invariance of every individual diagonal entry.

## 2. Degree tags give ordinary graph examples

Fix k at least two, and use a bouquet L of k triangles on m=2k+1 base vertices. Fix r greater than 2m and a cyclic permutation pi of the r points in each matching fiber. For each triangle, choose the nontrivial holding permutation to be pi or pi-inverse, independently, with the other two matchings identity. Choose an order of the m fiber classes of nondecreasing degrees in L, breaking ties in some fixed way, and let h_i in {1,...,m} be the rank of class i. No class has internal edges.

Add m new singleton vertices x_1,...,x_m with no edges among them. Join x_j to every vertex of every class i with h_i at least j. Then each original fiber class i has degree deg_L(i)+h_i, strictly increasing in the chosen rank and less than r. Each singleton x_j has distinct degree r(m-j+1), at least r. Thus the actual degree classes of the ordinary graph are exactly the named fibers and the individual tags. They cannot be permuted by isomorphisms.

The degree partition is equitable. Its quotient Q is unchanged by the signs of the cycle exponents, and the singleton tags vanish on the zero-sum spaces. The original characteristic polynomial is the product of those of Q and T, so it is unchanged. The degree-class sum of the diagonal resolvent of the ordinary adjacency matrix is the corresponding entry of the quotient resolvent plus the trace of the fiber block of the zero-sum resolvent, exactly as in the reconstruction note. Both terms are invariant under the independent inversions proved in Section 1. Finally, the simultaneous cyclic permutation pi of all fibers is an automorphism, because every link uses a power of pi and singleton tags are complete or empty to entire fibers. It acts transitively on each fiber. Thus the individual diagonal resolvent entries are all equal within a fiber and equal to the class trace divided by r; the same invariance holds for the singletons. Multiplying a diagonal resolvent entry by the common characteristic polynomial gives the characteristic polynomial after deleting its vertex. This proves equality of the degree-indexed polynomial decks, not just of their class sums.

## 3. Nonisomorphism and actual deck distinction

Since degree labels fix the base classes, every isomorphism acts by a permutation independently in each fiber. Normalize along the common spanning tree of L given by deleting one holding edge per triangle. With the identity matchings on this tree a putative isomorphism must use the same permutation at every fiber. Hence it must simultaneously conjugate the indexed cycle tuple

> (pi^(e_1), ..., pi^(e_k)), with each e_i in {1,-1}.

A simultaneous conjugating permutation either sends pi to pi or to pi-inverse, as tested by the image of the first member of the tuple. Since pi and pi-inverse are distinct, the two exponent lists must agree coordinatewise or be simultaneous negatives. Conversely a cycle reversal in the fiber coordinates conjugates pi to pi-inverse everywhere, realizing simultaneous negation. The construction therefore gives exactly 2^(k-1) nonisomorphic ordinary graphs for fixed k,r, with the same degree multiset, quotient, full characteristic polynomial, and degree-indexed vertex-deleted polynomial deck. Their true ordinary vertex decks are different: deleting x_1 is recognizable from its unique original degree, and in that card all fiber degrees drop by one while all remaining singleton degrees stay fixed. The classes still have distinct degrees. Every fiber matching remains, so the same simultaneous-conjugacy obstruction distinguishes these cards. The example is a limitation of the spectral compression, not a counterexample to reconstructibility from the original deck.

## Attribution and checks

Graph coverings with permutation voltages, Schur complements, and spectral ambiguity of graph invariants are established subjects. The preceding [spectral reconstruction note](SPECTRAL-PAIRED-DEGREES.md) cites signed determinant and polynomial reconstruction literature. [Dufresne et al., arXiv:2604.16567](https://arxiv.org/abs/2604.16567) give general reconstruction context. The contribution here is the explicit independent-inversion invariance for a bouquet, its preservation at the class-indexed diagonal level, and the degree-tag construction that makes those traces determine each deleted polynomial while preserving nonisomorphism and distinguishable ordinary decks. No priority for this exact combination is claimed.

The written checks separately cover arbitrary arm scalar signs, the possible noncommutation of P with the root inverse, the use of fiber transitivity for individual polynomials, recognition of unique singleton x_1, the common-tree normalization, and the distinction between polynomial recovery, spectral graph recovery, and ordinary vertex reconstruction.
