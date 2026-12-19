# Kelly–Ulam: mixed clique and controllable cards

18 December 2026, 15:21 UTC. Restricted theorem and direct self-audit. The ordinary vertex reconstruction conjecture remains open. No priority claim or independent review.

## Statement

Let a finite simple graph G of order n at least 3 have a card C that is the disjoint union of D and a nonempty union K of cliques of sizes s_i. Suppose the all-ones vector is cyclic for the adjacency matrix A_D (its iterated images span), and no s_i−1 is an adjacency eigenvalue of D. Then G is reconstructible from its ordinary multiset of vertex-deleted cards. D can itself have multiple components. The result also applies to complements. For empty D use [the clique-union argument](CLIQUE-UNION-CARD-EXTENSION.md).

## Step 1: recover the part of the apex neighborhood in D

Identify any chosen copy of C with the card obtained by deleting an apex v. Write A for its adjacency matrix, b for the apex neighborhood indicator, R=(xI−A)^{-1}, and j for an all-ones column of the appropriate order. The deck supplies both parent characteristic polynomials, for G and its complement, by [Hagos](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r12). For any adjacency matrix M of order m, the determinant lemma gives
`det(xI−M+jj^T)=det(xI−M)(1+j^T(xI−M)^{-1}j)`;
the determinant on the left is (−1)^m times the complement polynomial at −x−1. Thus the deck supplies the rational function U_G=j^T(xI−A_G)^{-1}j. Compute U_C directly. Schur complement gives
`S=x−b^TRb=det(xI−A_G)/det(xI−A)` and
`U_G−U_C=(1+b^TRj)^2/S`.
The square root is unique as a rational function tending to 1 at infinity. Consequently f=b^TRj is deck-determined in the chosen copy of C.

The clique summands in f are a_i/(x−(s_i−1)), where a_i denotes the number of apex neighbors in clique i. The remaining summand is f_D=b_D^T(xI−A_D)^{-1}j. Recover f_D by partial fractions at the eigenvalues of D, with no polynomial part since f_D tends to 0. Its expansion at infinity gives b_D^T A_D^k j for every k. Cyclicity now gives b_D uniquely. Also compute Y_D=|N(v)∩D| and Y=|N(v)∩K|, the latter from apex degree minus Y_D.

## Step 2: recover the clique part without assuming distinct sizes

Let J be induced on K and v. For every proper-order motif F in the clique-union proof, we can compute the number of its induced copies in J containing v. Start from the count in G minus that in C, known by Kelly double-counting. Subtract those in D+v, known by Step 1. For the four motif types the remaining mixed copies, those containing v and vertices of both D and K, are as follows.

- A clique of order at least two or a 2-connected almost-clique: zero, because v would separate the copy or the copy would be disconnected.
- A three-vertex path: Y_D Y. The middle vertex must be v.
- A clique on k+1 vertices with one pendant vertex, k at least 2: v must be the unique cut vertex. The other k clique vertices are either all in D, with the pendant in K, or all in one clique of K, with the pendant in D. Hence the mixed count is Y times the number of k-cliques in D[N(v)] plus Y_D times the sum of binom(a_i,k).

The last sum is already determined by the apex-containing clique count in J; no mixed term feeds back into it. In the linked clique-union proof, every chosen motif has order at most 1+max_i s_i, which is strictly below n since D is nonempty. Thus that argument applies even with only one clique in K. In detail, the corrected counts determine every mixed binomial moment sum_i binom(a_i,l) binom(s_i−a_i,k) with l≥1; the known component size multiset accounts for the zero-neighbor cliques. Join the recovered clique-side rooted extension and the known D-side extension at v to obtain G. If another parent has the same deck, choose the same fixed isomorphic copy of C in it; every step agrees, so the parents are isomorphic.

## Comparison and audit

[Wang–Wen–Guo](https://doi.org/10.37236/13610), in particular their Theorems 3–5 and their citation of Hong's controllable-card theorem, supply closely related spectral context. The statement here does not require the *whole card* to be controllable or almost controllable. In fact, adjoining two equal sufficiently large cliques to any controllable D gives a common-card walk-space deficiency of twice the clique order minus one. Their theorem and this condition are not claimed to be comparable as general graph classes. Bondy's [separable theorem](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf) already covers connected parents here with no pendant vertices; disconnected parents are also already known.

For the earlier pure clique-union lemma, the primary-source screen found Bondy's leafless theorem and [Vince–Yang, Theorem 2](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf), which recovers the rooted branches off the pruned center except for a stated two-branch case. Branch recovery does not on its own determine all attachments on a central block. No claim is made that either clique-card statement is novel or falls outside all earlier reconstruction criteria. The added content is an explicit component-local spectral extraction followed by mixed-count subtraction, not a new general solution. Audit checked the complement sign, square-root normalization, pole separation, cross-component placement of the cut vertex, and treatment of repeated clique sizes. No computational check, formal proof, or independent review performed. Keep on research; no main publication candidate.
