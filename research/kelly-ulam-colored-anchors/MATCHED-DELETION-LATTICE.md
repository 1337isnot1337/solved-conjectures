# Kelly–Ulam reconstruction: exact profiles across a matched deletion lattice

**Status:** Working structural reduction and candidate audit on the ordinary vertex-deck conjecture. Not an unrestricted reconstruction result. Direct written self-audit only; no independent review, formal verification, or priority claim.

## 1. Colored profile data from two matched cards

Consider a finite simple graph with named old colors. A full type is an old color and a vector of neighbor counts in the old colors. From the colored vertex deck, the full type of each deleted vertex and the full type multiplicities are known by edge counts. In one card the split of surviving full types that are or are not adjacent to its omitted vertex is known by the [line recurrence](DECK-SAFE-REFINEMENT.md). These data are counts, not identifications of surviving vertices.

Suppose the card indices v,w and a candidate two-deletion card F have been matched. The proposed value of adjacency between v,w is obtained from their single cards and the edge count of F. Subtract v,w from the global full type counts, and subtract each from the other's neighbor counts if they are proposed adjacent. For each label t consisting of an old color and a vector, this gives:
- N(t), number of full-type-t surviving vertices;
- A(t), number among them adjacent to v;
- B(t), number among them adjacent to w.

The only missing overlap is H(t), the number adjacent to both. Let E_a be the shift of a count array defined by (E_a f)(t)=f(t+e_a), where e_a adds one to the coordinate for the old color a of v. Define E_b for the old color b of w. The type label's old color is held fixed. The histogram Y of colored neighbor-count vectors measured within F must satisfy

> Y = N + (E_a-I)A + (E_b-I)B + (E_a-I)(E_b-I)H.

Indeed for a full-type-t survivor, deleting neither of its neighbors leaves its vector at t; hit by one deletion it shifts the appropriate coordinate down one, and hit by both it shifts both, or the same coordinate twice. Inclusion–exclusion gives the displayed expression. When the omitted colors coincide, the last factor is the square of a single shift-minus-identity, not a distinct-coordinate assumption.

This solves uniquely for H by descending total degree of the count vectors: the coefficient of H(t) is one and all other terms involve larger total degree. The reconstructed H must lie pointwise between max(0,A+B-N) and min(A,B); its support must respect the nonnegative degree coordinates. A violation rejects the candidate F for the pair. The overlap counts are exact for a genuinely matched pair.

There is a further necessary check from colored triple counts, for parent order at least four. For each choice of old color j of the third vertex, and for each induced edge pattern on three vertices, compute the number containing **both** v and w as the parent count minus the two single deletion counts plus the count in F. All four graph counts can be grouped by the same multiset of three old colors; removing the two omitted colors determines j even if some colors repeat. If v,w are adjacent, the resulting triangle count with third color j must equal the old-color sum of H, and the induced two-edge path count equals the sum of A+B-2H for that color. If v,w are nonadjacent, the two-edge path count equals the sum of H and the one-edge triple count equals the sum of A+B-2H. These checks can be included in [two-deletion factor support](TWO-DELETION-INCIDENCE.md) without treating a candidate passing them as a verified subcard association.

## 2. Profile inversion on an arbitrary matched deletion lattice

**Theorem.** Fix a set D of named deleted vertices and suppose, for every subset S of D, the colored graph type of G-S is correctly matched to S. Include the full graph type only through its full type histogram; the actual labeled parent graph is not assumed known. The full types of the vertices in D are given, and their internal adjacency is given or recovered by edge counts in the one- and two-deletion cards. Then this data determines, for every full type t and every subset A of D, the number of vertices outside D of type t whose exact neighborhood in D is A. The same computation gives necessary checks on a proposed lattice of card types, without promising that every candidate lattice is realized by a graph.

**Proof.** In each G-S, measure old-color neighbor-count vectors. Remove the contributions to its histogram from the vertices of D minus S, not their edges to other survivors. For each such vertex its type in G-S is known: subtract its vector of old-color neighbor counts into S from its full vector. That subtraction is possible because internal adjacency of D and its old colors are given. Denote the adjusted histogram for the common survivor universe V(G) minus D by Y_S. In particular Y_empty is the full type histogram of those survivors, computed by subtracting the full types of D from the global histogram. Thus no type of G itself is needed.

For a subset T of D, let h_T(t) count common adjacency of all vertices in T among survivors of full type t. The empty-subset case is the complete survivor histogram. For each v in D define E_v as shift by the unit coordinate of its old color and put L_v=E_v-I. For one survivor adjacent to exactly A inside D, deleting S applies a product of E_v over v in A intersect S to its whole histogram contribution. Since E_v=I+L_v, summing after expanding this product gives

> Y_S = sum over T contained in S of (product over v in T of L_v) h_T.

All products commute, including identical shifts for vertices of the same old color. Ordinary subset Möbius inversion extracts the value of (product over v in T of L_v) h_T for each T from the array of Y_S. Each product is injective on finitely supported arrays on the nonnegative degree vectors. In fact its same-index coefficient is (-1) to the power |T|, and every other shift increases total degree when evaluating the input array at an index. Use a descending recursion from the known bound on full degrees. One obtains h_T uniquely for every T, and after a second subset Möbius inversion obtains the histogram for exact neighbor sets A. At each step the arrays remain indexed by the same old colors. This proves exact recovery of the claimed data.

In an implementation one should check the inversion identity at every index relevant to the degree range, including indexes just below a coordinate boundary if one extends the arrays by zero to all integer vectors. A guessed lattice can fail by producing negative multiplicities, impossible supports, incorrect totals, or failing the forward identity. Passing these tests yields a profile histogram, not an identification of the survivors inside any particular unlabelled card.

## 3. Using neighbor-type quotas in sparse ambiguity

From the single-deletion line recurrence the deck gives, for each omitted vertex, exact counts of its neighbors of every full type. Consequently the degree-based uncertainty peeling of the [incidence note](TWO-DELETION-INCIDENCE.md) can use these more detailed quotas. Partition the unresolved index pairs according to the unordered pair of their full types. In each part, the neighbor quotas after subtracting already known edges are separate degree constraints. Leaf peeling or the odd-cycle argument applies within each part even if the union of the ambiguity edges is not a pseudoforest. Edge totals for different parts do not interfere in this deduction.

If even cycles remain after using these classwise constraints, they need not be vertex-disjoint across parts. Thus the previous simple linear triangle argument is not automatically valid: two selected uncertain edges from different parts can share a vertex and jointly close a triangle. It remains valid when the surviving uncertain cycles are vertex-disjoint. Otherwise keep the higher-degree terms or use the overlap and factor-support restrictions; this note does not assert a universal exact solver.

## Attribution and verification

[Bartha and Shuva, Proposition 4.2 and Theorem 4.3](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf) establish uncolored relative-degree sequence recovery for one and two identified deletions. This note explicitly credits that overlap. The profile formula here keeps named old-color neighbor vectors, the exact double overlap, and an arbitrary already matched deletion lattice via two subset inversions. Standard deck counting, subset Möbius inversion, and finite-difference triangularity are not new. Priority for the precise combination is uncertain.

The direct audit checked the subtraction of other omitted vertices in single and higher cards, equal-color shifts, signs of both inversions, finite-support boundary conditions, and the distinction between recovery after matching and recovery of the matching itself. The latter remains the main obstacle to using these profiles to attack the unrestricted conjecture.
