# Kelly–Ulam: two-sided cofactor transport through common subcards

2 January 2027. **Research only; the general conjecture remains OPEN.** A further arbitrary-order sufficient reconstruction certificate based on two-sided local tests and common-subcard color transport. Self-audited only; no independent or Lean verification; no priority claim. Continues [cofactor matching](ORDINARY-COFACTOR-MATCHING-CERTIFICATE.md) and [affine neighborhood constraints](ORDINARY-COFACTOR-AFFINE-NEIGHBORHOOD.md).

## 1. Two-sided local lifting of a possible match

Let G have order N≥3, let C be a chosen ordinary card G−r, and let D be another deck occurrence. The prior cofactor test associates a possible match e=(y,D), with y a vertex of C, to a bit a_e and two off-diagonal adjugate polynomials Q_e and Qbar_e. In a true matching D=G−z, where y denotes z in C; the bit is A_G(r,z).

Any true match has a further witness w in D, namely the vertex corresponding to r. There are then two actual labeled common subcards H=C−y and J=D−w. Require a candidate triple (y,D,w) to pass:

1. deg_D(w)=d(C)−a_e, p_J=p_H, and p_barJ=p_barH.
2. The **reciprocal open-response identity**

       p_G B_D(w)=p_D B_G(r)−Q_e B_G(z)

   and its complement version, where B_G(z) is attached to occurrence D by the rooted Godsil–McKay reconstruction.
3. The common-neighbor census test of Section 2 below.
4. Optionally, equality of any computable isomorphism invariant of H and J; in particular compare their canonical stable color-refinement class sizes. One may instead check H≅J exactly (no general polynomial complexity assertion for this isomorphism step).

Proof of necessity: for the true match choose w=r in D. The first and fourth conditions follow from the actual double deletion. For the second, remove z from the parent resolvent rather than r as in the preceding note: (R_D 1)_w=(R_G1)_r−(R_G)_(rz)(R_G1)_z/(R_G)_(zz). Multiply through by p_G p_D using R_(rz)=Q_e/p_G, R_(zz)=p_D/p_G. Complete the same calculation in the complement.

## 2. Common-neighbor degree census, independently from both sides

The ordinary deck extracts d(C), d(D), and h_t(C), h_t(D), the numbers of neighbors of the omitted roots having **parent** degree t. See Section 2 of the affine checkpoint for the descending degree-count recursion. For a graph F and its actual vertex v let L_t(F,v) count its neighbors of **degree in F** equal to t.

For a true pair let k_t count the common neighbors of r,z having parent degree t, with k_N=0. Then

    L_t(C,y)=h_t(D)−a_e[d(C)=t]−k_t+k_(t+1),
    L_t(D,w)=h_t(C)−a_e[d(D)=t]−k_t+k_(t+1).

For the first relation take the neighbors of z in G, remove r when adjacent, and decrease the degree of each common neighbor by one on deleting r. The second follows by exchanging the two roots. The unknown k_t can be computed independently by descending recursion from each side. Reject if they differ at any t or have negative entries. One can also impose the obvious upper bounds k_t≤h_t(D)−a_e[d(C)=t], k_t≤h_t(C)−a_e[d(D)=t]. All data are available without aligning the cards. The true triple passes every test. This strengthens the previous one-sided census by the existence of an actual witness vertex in the other ordinary card.

If a candidate is retained, its k_t can also be used to count parent degree-t vertices adjacent only to one root (subtract k_t and the other root if adjacent), or to neither (subtract both root vertices and the union of their neighborhoods). A negative count rules out the triple. Comparing degree histograms of H and J remains a necessary consistency check. None of these marginal counts alone implies an actual common-subcard isomorphism.

## 3. Transport through invariant colors

Retain triples passing the necessary tests. For H=C−y and J=D−w choose any graph-isomorphism-invariant vertex coloring with meaningful common color labels; e.g. canonical 1-WL colors at a common round. If their color histograms differ the triple is excluded. For a color t of H let S_(y,t)={v∈C−y:color_H(v)=t}. Define b_(y,D,w,t) as the number of neighbors of w in D belonging to color t in J.

In a true match an isomorphism H→J induced by the parent maps the vertices of S_(y,t) to that color in J; each such vertex is adjacent to r exactly when its image is adjacent to w in D. Thus every true match satisfies

    Σ_(v∈S_(y,t)) a_v = b_(y,D,w,t).

This is stronger than comparing whole-subcard fingerprints: it transports the *missing neighborhood* to a specific part of the chosen card. It does not assume an arbitrary isomorphism of H and J preserves adjacency to the two removed vertices.

To combine different possible triples, introduce nonnegative assignment variables u_(y,D,w) with sum 1 along each y and each occurrence D. Their sum over w is the previous edge variable u_(y,D); lift the previous affine spectral and neighbor-degree conditions by substituting these sums. Add

    Σ_(v∈S_(y,t)) a_v = Σ_(D,w) b_(y,D,w,t) u_(y,D,w)

    Σ_(v adjacent y in C) [deg_C(v)+1=t] a_v
        = Σ_(D,w) k_t(y,D,w) u_(y,D,w).

The second equality counts common neighbors of r,z of degree t in G: an actual common neighbor v is adjacent to y in C and must be adjacent to r, hence its parent degree is deg_C(v)+1. These are linear equations, since their coefficients are computable on the labeled card C and the candidate witnesses. The second set is already implied by the previous neighbor-degree equation and descending recursion on the C side; it is displayed to clarify the relation, not claimed as independent once all prior degree rows are present.

Canonical color labels can be obtained by encoding each successive pair (old color, sorted multiset of neighbor colors) deterministically. For example use N rounds on graphs of order N−2, comparing equal refinement-round encodings, or refine H and J jointly until the partition stops refining. In implementation, take canonical labels from H, and use its signatures to label J at every round, rejecting differing signature multiplicities. This guarantees all triples with fixed y use the same color labels for H. Polynomials and refinement steps are polynomial time (encode only integer ranks of common signatures rather than recursively expanded strings). More expensive graph invariants or exact rooted isomorphism-type colors are optional.

**Lifted sufficient criterion.** If all feasible assignments give a single bit vector, or all integral feasible assignments give bit vectors in one orbit of Aut(C), then G is reconstructible. The proof is the same as before: every ordinary-deck realization gives an integral feasible assignment, with its actual missing neighborhood. The bit-invariance criterion has polynomial-time LP and row-span versions with at most (N−1)^3 variables when using only polynomial-time filters; the orbit condition is a finite certificate, not a polynomial-time general claim.

A particularly simple special case: if H's invariant color partition is discrete, each triple passing the color-histogram test determines **every** other missing-neighborhood bit by its unique matching color, and a_y is already fixed. If for any single y all retained triples predict the same neighborhood, or one Aut(C)-orbit of neighborhoods, this alone suffices. This is a two-card rooted attachment condition, not a claim that all graphs possess such a common subcard.

## 4. Exact examples and the remaining ambiguity in the previous checkpoint

Take the explicit two 16-vertex paired spectral shadows from the preceding notes, obtained by adding false-twin copies 14 of 0 and 15 of m=2 or 3 to the 14-vertex graph K. No change to that construction. The following counts apply to both m values when choosing the root r=0 or r=m. The original one-sided cofactor support has 23 edges, 4 ambiguous rows, 16 perfect matchings, and 4 distinct neighborhood patterns.

| Cumulative filter | Triples | Projected edges | Ambiguous rows | Perfect matchings | Distinct neighborhoods |
|---|---:|---:|---:|---:|---:|
| reciprocal degree + two deletion polynomials | 48 | 23 | 4 | 16 | 4 |
| reciprocal open-response (also complement) | 48 | 23 | 4 | 16 | 4 |
| common-neighbor census agreement | 40 | 19 | 0 | 4 | 1 |
| exact H≅J | 36 | 18 | 0 | 2 | 1 |

Projected edges mean (y,D) occurrences surviving via at least one witness. All true edges survive; the common-neighbor census alone now gives a direct local matching certificate on these cards, without solving the previous affine equations. The same result holds when deleting the corresponding false twin by symmetry.

At r=12 or 13, none of these local tests (including exact nested isomorphism) discarded edges: there are respectively 37 and 27 projected edges, each with a unique surviving witness, and 37 and 27 triples. Color transport rows also did not increase the original affine ranks 30 and 24, respectively. This negative result is explicit and not presented as resolution by the LP criterion.

However the **remaining two integral feasible bit patterns at each fixed site are in fact equivalent under Aut(C)**, for both parents:

- r=12: neighborhoods {0,1,14} and {2,3,15}. For m=2 an automorphism of C in increasing vertex order excluding 12 maps to the list [2,3,0,1,8,9,10,11,4,5,6,7,13,15,14]. For m=3 the image list is [3,2,1,0,9,8,11,10,5,4,7,6,13,15,14].
- r=13: neighborhoods {4,5,8,9} and {6,7,10,11}. In either parent the transpositions (4 6)(5 7)(8 10)(9 11), with all other vertices fixed, give the required automorphism of C.

Thus these apparent ambiguities do not produce distinct rooted extensions. The finite orbit version of the preceding affine certificate already resolves these two fixed cards, and the new local certificate handles deleting a doubled original or its copy. There are 16 vertices, six listed exceptional sites (two original doubled, two copies, two fixed) and ten remaining vertices; their original one-sided cofactor test was bit-forced (see predecessor computations). Thus every card in either example has a reconstruction certificate. This is an observation about the displayed examples, not a result about all spectral shadow pairs or a full conjecture resolution.

Reproduction: use the original edge list in ORDINARY-COFACTOR-MATCHING-CERTIFICATE.md and Faddeev–LeVerrier recurrence there to compute characteristic polynomials and B. Iterate all (y,D) surviving the prior test and all actual vertices w of D. Test the equations in Sections 1 and 2 by exact integer polynomial equality and descending census subtraction; no numerical spectral tolerances. For exact nested isomorphism use joint color refinement, then exhaustive color-preserving partial bijection backtracking, checking adjacency with every already mapped vertex and choosing the unassigned vertex with fewest consistent images. For the orbit check, enumerate integral matchings and evaluate the previous affine equality rows (right sides evaluated on the actual matching, equivalent by necessity). Distinct bit patterns are the two displayed per fixed root. Check automorphism lists directly by adjacency preservation; color refinement assisted finding those lists but is not used as an isomorphism proof. The root histograms in the illustrative count were taken from the displayed parent and are recoverable exactly from cards by the already-proved recursion. The polynomial and ordinary-subcard proof is independent of these examples.

## 5. Attribution and limitations

Harary–Plantholt's reconstruction-number framework and reconstruction from multiple cards are classical; compare [Reconstruction from smaller cards, West et al.](https://dwest.web.illinois.edu/pubs/krecon.pdf), introduction and definitions. [Stacho, Reconstruction of graphs with certain degree-sequences](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/AMUC/_vol-61/_no_2/_stacho/stacho.pdf) gives degree-based extension criteria. [Reconstruction from one labelled card and more](https://www.sciencedirect.com/science/article/pii/S0024379523003142) studies labeled-card spectral supplements. The underlying cofactor and rooted response identities are classical (Tutte, Hagos, Godsil–McKay, Jacobi); prior notes give citations. Neighbor-degree reconstruction is classical Nash-Williams; see also [Arvind–Köbler–Verbitsky, arXiv:2406.09351](https://arxiv.org/abs/2406.09351). Color refinement is standard. No identical combined two-sided/affine transport certificate was located in the material inspected in the direct searches, not an exhaustive priority determination.

General reconstruction is still open. Neither necessary local conditions nor feasible integral assignments are generally proven sufficient to realize the entire ordinary deck. The exact isomorphism and orbit versions cannot be claimed to run in polynomial time. Unfinished campaign remains on research under #2397; independent review has not been obtained.
