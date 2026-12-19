# Kelly–Ulam: compress table weights without losing individual columns

**2026-12-15 | Status:** Partial reconstruction theorem and an unbounded separation example. Written proof and self-audit only; no independent review or priority claim. The general conjecture remains open.

## Refined criterion

Use the aligned skeleton and k selected liftable columns of [SPARSE-POLYNOMIAL-COLUMN-BOUND.md](SPARSE-POLYNOMIAL-COLUMN-BOUND.md). Each possible column bit-vector has an additive contribution v_i to the labelled weight table w, and W is the deck-visible set of full tables. Let L be an integer linear functional on the space of weight tables. It need not distinguish full tables. Require only that, separately for each selected column i, the map from its complete bit-vector to L(v_i) be injective.

**If |L(W)|<=k, the full colored deck reconstructs the graph.** This can hold when |W|>k. Through the asymmetric-anchor transfer it also supplies an ordinary-deck criterion.

### Proof

If two inequivalent full arrays give the same deck, condition their signed orbit-measure difference on a fixed outside pattern for which it is nonzero. The k one-column marginals in this slice vanish. Separately encode the possible i-th column vectors by the integers L(v_i); shift them all by a column-specific constant if necessary so that the exponents are nonnegative. The generating polynomial F(z_1,...,z_k) of the signed slice is nonzero because encoding remains injective in each coordinate. It vanishes when any z_i=1 by the corresponding zero marginal. For generic distinct positive u_i, the polynomial F(u_1 t,...,u_k t) is nonzero and has the k distinct positive roots 1/u_i. Its degrees are the values of L(w) shifted by the fixed outside contribution and the shifts of individual encodings. There are at most |L(W)| nonzero terms. The sparse positive-root bound proved in the preceding note then forces |L(W)|>=k+1. Notice that it is the tuple encoding before specialization that must be injective, not the sums of its exponents.

## A linear algebra recipe for valid compression

For any selected column let its difference set consist of the differences between two distinct possible contributions from column bit-vectors. In the full binary domain these are exactly the nonzero sums of the column's row-and-mask coordinate vectors with coefficients in {-1,0,1}. Let D be the union of these finite difference sets.

Partition W into p proposed groups and let V be the rational span of the differences within those groups. If **V contains no element of D**, one can choose a rational functional in the annihilator of V which is nonzero on every element of D. In fact, for each difference outside V its vanishing removes just a proper hyperplane of that annihilator; finitely many such hyperplanes do not cover a rational vector space. Clearing denominators gives the requested integer L. It compresses each proposed group to one value and remains separately injective on each selected column. Consequently p<=k proves reconstruction. This recipe allows equal projected values across different groups as well; it never needs to force their separation.

Conversely, for any valid L the grouping by its equal projected values has span in its kernel and that span avoids D. Thus this criterion can also be stated purely as the existence of such a grouping of the finite deck-visible W. All statements concern the sufficient projection test, not necessity for graph reconstruction.

## An unbounded family using four views for six tables

Let H be the complete balanced tripartite graph with t>=2 vertices per part, all of one color, and take B=H. Let R be an independent set of four vertices of another color. Both deletion families lift: H is regular, with the missing neighbors visible as the degree-drop vertices in each H-card, and R consists of isolated vertices in the erased skeleton. Give the rows on the three H parts cross degrees 0,1,2 respectively, with otherwise arbitrary attachments. The scalar table orbit W has exactly six labelled tables, one for each permutation of (0,1,2) across the parts. All cross positions fall in a single skeleton orbit.

On row degrees choose L with positive integer coefficients lambda_b and denote their sums on the three parts by L_0,L_1,L_2. Require that these form an arithmetic progression, i.e. L_0-2L_1+L_2=0. The normal to this hyperplane in coefficient space is the vector constant 1,-2,1 on the three parts. It is not proportional to any nonzero ternary vector, so the hyperplane is not contained in any hyperplane forbidding a signed relation among the lambda_b. Its positive part is relatively open and nonempty (the all-ones point is in it). Choose a rational positive tuple in it avoiding the finitely many forbidden ternary relations, then clear denominators. The resulting weights have distinct subset sums, so each full column bit-vector is encoded injectively. The common difference delta=L_1-L_0 is nonzero by the same subset-sum property applied to two distinct parts.

Writing the part values as a permutation (p_0,p_1,p_2) of (0,1,2), the projected table values are

    3 L_0 + delta (p_1 + 2 p_2),
    with p_1 + 2 p_2 in {1,2,4,5}.

There are just four projected values. The four genuine column marginals now suffice, whereas the uncompressed test |W|<=4 fails. The group has order 24 times 6(t!)^3, above the previous two-sided order threshold 2^(3t) and the previous row-only count bound 6 times 2^(3t-1) for every t>=2 (check t=2, then multiply the left side by (t+1)^3>8). The one-column possible confusion graph on W is the six-cycle given by swapping values 0 with 1 or 1 with 2; it has no isolated vertices. Its two parity parts have the same barycenter, so the earlier linearly separated bipartition certificate also fails. This compares those sufficient tests, not all possible reconstruction methods.

## Audit and attribution

- Repeated labels across full table projections are intentional. Column encodings are separately injective on the entire binary domain, so specialization cannot accidentally zero the underlying multivariate generating polynomial before choosing the generic scalings.
- Avoidance tests require rational spans, not merely the absence of a forbidden difference among a chosen list of generators. The example uses a one-dimensional span of differences and its annihilating hyperplane; the ternary vectors are differences of full column bit-vectors.
- [Tao and Vu, Additive Combinatorics](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf), Definition 4.32, is standard prior art for dissociated weights and distinct subset sums. [Hajdu and Tijdeman](https://math.unideb.hu/sites/default/files/inline-files/dtbook.pdf) give the algebraic switching context for the zero-marginal polynomial. The graph-specific addition here is compressing the weight-table orbit while preserving column encodings. No claim is made about original development of these underlying tools.
