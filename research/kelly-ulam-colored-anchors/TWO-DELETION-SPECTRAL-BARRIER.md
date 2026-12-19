# Kelly–Ulam reconstruction: a barrier for degree-tagged two-deletion spectra

**Status:** Counterexamples to sufficiency of a spectral invariant, not counterexamples to ordinary vertex reconstruction. The graphs below have distinguishable full vertex decks. They do not contradict polynomial reconstruction of the parent characteristic polynomial. Direct written self-audit only; no independent review, formal verification, or priority claim.

The [degree-tagged two-deck theorem](DEGREE-TAGGED-TWO-DECK.md) makes all two-deleted characteristic polynomials with their original degree-pair tags available from the ordinary vertex deck. Those data distinguish the earlier permutation bouquets. They are not sufficient in general, even on simple connected graphs with equitable degree classes and matching blocks.

## 1. Two labeled conference signings

A symmetric conference signing on m labels is a real symmetric matrix S with zero diagonal, off-diagonal entries in {+1,-1}, and S²=(m-1)I. Such signings are classical. It is enough here to take m=6: index one label by infinity and the other five by residues modulo five, put all signs from infinity equal to one, and use the quadratic character of the difference between residues on the remaining block C. Its first row is (0,1,-1,-1,1), the row sums vanish, and the cyclic correlations give diagonal four and off-diagonal minus one in C². Thus C²=5I-J and the bordered matrix satisfies S²=5I.

In any such S with m at least four, fix an edge ij. The zero in the ij entry of S² says that the sum over the other labels k of s_ik s_jk is zero. Hence both signs occur among the products on triangles containing ij. Choose a permutation of the m labels carrying a positive triangle to a negative triangle, and let S' be the relabeling. These two signings of the **same labeled** complete graph do not have the same products on every labeled cycle, even though both are conference signings and are isomorphic if the labels are ignored. This deliberate distinction between labeled and unlabelled signings will be enforced by original graph degrees.

## 2. Ordinary graphs with degree tags

Fix any even r greater than 2m, and a fixed-point-free involution tau on r sheets. On each of the m labeled fibers put an independent set of r vertices. Between fibers i and j, use the identity matching if s_ij=+1 and the matching tau if s_ij=-1. Its reverse-order map is the same since tau is an involution. Add m independent singleton tags x_1,...,x_m. Join x_j to every member of fiber i precisely when j≤i. Do this separately for S and S'.

Each vertex of fiber i has degree m-1+i, and x_j has degree r(m-j+1). These are distinct across different fibers and singleton tags because r>2m. The graphs are connected via x_1 and have the same equitable degree quotient Q. In any graph isomorphism their fibers and tags are fixed as named sets. But the product of the matching permutations around the selected labeled triangle is identity in one graph and tau in the other. Reordering sheets in individual fibers only conjugates the product based at a chosen fiber, which cannot turn identity into tau. Thus the parent graphs are not isomorphic.

## 3. Full, single-deletion, and double-deletion polynomials

Let U be the permutation matrix of tau and put P_+=(I+U)/2 and P_-=(I-U)/2. The sheet space splits into the class constants, the zero-sum part of the +1 eigenspace of U, and the -1 eigenspace of U. On the graph's union of fiber spaces this gives the following invariant subspaces, together with the tags:

- The class-constant space with the tags has matrix Q.
- On the zero-sum +1 part, either matching (identity or tau) acts identically. The factor on fiber indices is the ordinary adjacency matrix A of the complete graph of order m, with multiplicity r/2-1.
- On the -1 part, the factor on fiber indices is S, with multiplicity r/2. For the other graph it is S'.

Therefore the parent characteristic polynomials agree: Q and A are identical and S,S' have identical characteristic polynomials. In fact the resolvent of S is

> (xI-S)^(-1) = (xI+S)/(x²-(m-1)),

and likewise for S'. Their diagonal resolvent entries are equal, and each off-diagonal entry agrees up to sign.

For any two fibers i,j, the corresponding r-by-r block of the full parent resolvent is

> (R_Q)_ij J/r + (R_A)_ij (P_+ - J/r) + (R_S)_ij P_-,

where R denotes the resolvent of its subscripted matrix and the tags are included in Q. This follows directly by projecting onto the three invariant subspaces. For any i, its i,i block is the same in both graphs since the signed diagonal resolvent entry is unchanged. The tags' resolvent entries with tags, and their entries with fibers, come solely from Q and are unchanged, in the latter case with the constant-sheet normalization. Thus each original degree class has exactly the same single-deletion characteristic-polynomial multiset, by multiplying the relevant diagonal entries by the common parent polynomial. Within each fiber these diagonal entries are also constant, because tau is fixed-point-free and the three projectors in the formula have constant diagonals.

When i≠j the only possible change in the displayed block is reversal of the sign multiplying P_-. This just permutes its columns by U: both J/r and P_+ are unchanged under right multiplication by U, and P_- U=-P_-. Hence the **multiset** of cross-resolvent entries agrees between the two actual named degree classes, even though their sheet assignments may differ. If both vertices belong to the same fiber, the block itself is identical, so restricting it to distinct unordered pairs causes no problem there. For a pair including a tag all relevant entries already agree.

The two-deletion cofactor identity states

> chi_(G-{u,v})/chi_G = R_uu R_vv - R_uv².

The diagonal entries are constant within each degree class and agree between the graphs. In each degree pair, the multiset of squares of the cross entries agrees as well, by the preceding argument. It follows that **the entire degree-pair-indexed multiset of exact two-vertex-deletion characteristic polynomials** agrees. This is stronger than agreement of the parent and degree-indexed single-deletion polynomials. It does not imply that the corresponding induced graphs agree.

## 4. The actual decks distinguish the graphs

The singleton x_1 is the unique vertex of original degree rm, so its card is recognized by its lost edge count. In that card every fiber vertex loses one edge, all remaining singleton degrees stay fixed, and the distinct fiber degrees become m-2+i. Consequently a card isomorphism must still fix the named fiber sets. The same triangle product obstruction persists because all the fiber matching blocks survive. Hence the x_1 cards are nonisomorphic and the ordinary decks differ.

The construction works for every even r>2m with a fixed conference seed and can also use larger conference seeds. It demonstrates a concrete limit to recovering matching-cycle data from the degree-tagged two-deletion **polynomial** invariant. The [indexed two-deletion comparison](SPECTRAL-BOUQUET-BARRIER.md) remains effective for the earlier long bouquets; the present obstruction has a different, denser matching graph.

## Attribution and checks

Symmetric conference matrices are classical; see [Paley, On orthogonal matrices](https://onlinelibrary.wiley.com/doi/10.1002/sapm1933121311) for the construction framework. Equitable spectral decompositions, signed switching, permutation lifts, and resolvent cofactor formulas are also established. The specific combination here preserves degree-tagged two-deletion spectra under a label-obstructed change of conference signing. Exact priority is uncertain. The arguments were checked for unordered equal-degree pairs, transpose symmetry of tau, constant tags, the two projectors' diagonals, the role of column permutation rather than entrywise equality, and direct ordinary deck distinction.
