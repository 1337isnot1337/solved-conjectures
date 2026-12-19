# Kelly–Ulam: a cubic degree test for four-vertex spectral alternatives

**2026-12-15.** Conditional ordinary and colored reconstruction tests for the [missing-row symmetry quotient](MISSING-ROW-SYMMETRY-QUOTIENT.md). Written proof and self-audit only; no unrestricted solution, independent review, formal verification or priority claim.

## 1. A rank-one residue forces a four-vertex switch

Use a fixed card H and its simple-hidden-spectrum Seidel sign choices, with all projectors quarter-integral. A competing sign row is obtained from a binary row a by a regular orthogonal reflection Q=I-2 sum P_f over the flipped factors. It fixes ones and commutes with the card Seidel matrix, hence also with the card adjacency matrix. Its entries are half-integral. Suppose 2Q mod 2 is nonzero of rank one.

A fractional row of Q has precisely four nonzero entries, each of magnitude 1/2: that is forced by integrality of 2Q and squared row norm one. Since Q fixes ones, three signs are positive and one is negative. The symmetric binary rank-one matrix 2Q mod 2 has the form w w^transpose. Its nonzero rows are therefore all on one common four-set B, and supported there. All other rows are integer signed coordinate vectors off B, and fixing ones makes them positive. Within B the negative entries themselves form a permutation matrix P_B, since the same row argument applies to columns. Consequently Q=P T, where P is a permutation preserving B and

    T restricted to B = J_4/2 - I_4,
    T fixes the exterior pointwise.

Let A_H be the card adjacency and A'_H=T A_H T. This is an adjacency matrix because Q commutes with A_H and Q=P T. In the B-by-B block its diagonal at b equals the average original induced degree in B minus the degree of b in B; a zero diagonal forces regularity on B. In an exterior-to-B row x it replaces x by (sum(x)/2) 1 - x, so integrality forces the row sum even. Hence B is a classical Godsil–McKay switching set. The same calculation applies to the added vertex: its transformed row is binary by hypothesis, so it has 0, 2 or 4 neighbors in B. Up to the permutation P on the card, the two completed graphs are related by Godsil–McKay switching on B in the full graph. This argument does not assume P or T separately preserves the card.

In particular, if the common image code W of the quarter-projector residues has dimension one, every nonzero residue direction has rank one. A nontrivial remaining row orbit in that case can be tested by this switch criterion.

## 2. Exact degree-profile test for a four-set switch

Choose the three complementary pairs of two-subsets of B. In each pair call the member containing one reference vertex plus, and the complement minus. Every half-neighbor outside B (a vertex meeting exactly two members of B) has one of these three types and one orientation. Let delta_i be the number of plus half-neighbors of type i minus the number of minus half-neighbors of that type, for i=1,2,3.

All exterior degrees stay fixed in the switch and B induces a regular subgraph. The four degrees in B, after subtracting their common center, are

    (epsilon_1 delta_1 + epsilon_2 delta_2 + epsilon_3 delta_3)/2

for the four sign triples epsilon of product +1. To see this, each complementary pair contributes the same baseline at every vertex, plus half of its imbalance with sign set by whether that vertex belongs to the plus member. The four plus-membership patterns have positive product by the choice of reference vertex. Switching negates all three imbalances. The centered cubic sum is 3 delta_1 delta_2 delta_3, because only the mixed term with one occurrence of each coordinate survives the four sign patterns. Thus the ordinary degree multisets differ exactly when delta_1 delta_2 delta_3 is nonzero. If one coordinate vanishes, flipping its sign bijects the positive-product patterns with the negative-product ones and proves equality. As the ordinary deck determines the degree multiset, this is an exact test for when degree alone exposes this four-set switch.

A colored version works if B is a single recoverable color class and the exterior colors are retained. Replace each delta_i by the vector of its imbalances in each outside color. Center the resulting full neighbor-count vectors of B. The profile multisets coincide exactly when one of the three imbalance vectors is zero. For sufficiency use the same sign-pattern bijection. For necessity pick rational weights on exterior colors outside the three orthogonality hyperplanes; the projected cubic sum is then nonzero and changes sign under switching. The profile multiset for the B color is known from the colored deck: for each missing B card, take the deficit in the parent colored edge totals. In the reflection application Q fixes color indicators; when B is monochromatic, T fixes them as well and hence P also preserves those colors.

## 3. Conditional reconstruction and an explicit ordinary case

Suppose the fixed-card arithmetic test leaves only one alternate row orbit, and a representative of the relative reflection has rank-one residue. If the three resulting half-neighbor imbalances are nonzero in one of its candidate parents, the other orbit cannot share the true degree data. The same certificate holds with the recovered vector profiles of Section 2 where available. A convenient card-side condition is that exactly one of the three scalar imbalances is zero on the card and the added vertex is a half-neighbor of that type. The other two are nonzero, the missing vertex changes the zero entry by one, and the two parent degree multisets differ. The card's switch being isomorphic to the card already forces at least one zero imbalance on the card; the new vertex can remove it.

Example. In path order let H be P5 on coordinates 1 through 5 plus an isolated coordinate 6. Its hidden adjacency factors relative to ones are simple with eigenvalues 1,-1,0. For the first two, the eigenvectors are the sum and difference of e1-e5 and e2-e4. For zero a hidden vector is w=(1,0,-1,0,1,-1); it has sum zero and lies in the adjacency kernel. To check there are no other hidden dimensions, the even path eigenvalues are sqrt(3),0,-sqrt(3), and their three eigenspaces (adding coordinate 6 at zero) all meet the ones vector; the nonzero even eigenvectors may be written (1,lambda,2,lambda,1,0). The hidden Seidel factors are the same spaces with eigenvalues -1-2lambda. All three of these rank-one projectors are quarter-integral.

Join the missing vertex to coordinates 3 and 6 only. The two odd path factors are inactive; its only active hidden projection is along w. The two binary rows join the new vertex to {3,6} or to {1,5}. The reflection across w has rank-one residue supported on B={1,3,5,6}. The old half-neighbors at coordinates 2 and 4 have pairs {1,3} and {3,5}, of different types. The new pair {3,6} belongs to the third type. The first completion has degrees 3,2,2,2,1,1,1, while the second has six degree-two vertices and one isolate. Thus the ordinary deck rejects the alternate spectral row. This illustrates the interaction, not a finite-order solution claim or a new family count.

## Audit and prior art

- The four-vertex half-integral normal form is classical in level-two switching; see [Abiad and Haemers, Cospectral Graphs and Regular Orthogonal Matrices of Level 2](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i3p13), [Godsil–McKay](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf), and [Abiad–Brouwer–Haemers](https://arxiv.org/abs/1406.4170). The calculation here uses it on the fixed-card row quotient and gives an exact cubic test for its alternate. No priority is claimed over other analyses of four-set switch degree data.
- The spectral alternate in the example is on the same card and fixes its spectral transfer data, but not its ordinary degree multiset. This is exactly why the extra deck invariant is necessary.
- A zero scalar or vector imbalance means only the specified degree profiles agree; it does not establish equal ordinary decks or even isomorphism. The unrestricted status described by [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) is unchanged.

**Next test.** When a zero imbalance lets degree data survive, look for deck-derived weights on exterior half-neighbors that detect orientation without requiring new colors to be supplied.
