# Kelly–Ulam: use the opposite-side cards to break the row-deck obstruction

**2026-12-14 | Status:** Partial reconstruction theorem. Written proof, direct self-audit, and no independent review or priority claim. This is not a general solution to Kelly–Ulam.

## Result

Use the setting and H-side deletion-lift hypothesis of [EXTENDIBLE-SKELETON-INTERFACES.md](EXTENDIBLE-SKELETON-INTERFACES.md). Thus B is the m-row set, R the column set, S the erased skeleton, and A the effective color-preserving skeleton group on B x R. Assume additionally that S admits a nonempty class C subset R specified by a color and a degree in S, such that every color-preserving isomorphism S-c -> S-c' for c,c' in C extends to S by sending c to c'. The class C can have size one.

**The full colored deck reconstructs G if |A|<2^m.** In particular it covers the equality |A|=2^(m-1) where the row-deletion packet alone may fail. A second certificate does not require the group bound: it suffices that different realized labelled row-weight vectors differ by at least two in some coordinate. The weight vectors and both conditions are recoverable from the appropriate decks and the common skeleton.

## Opposite-side extraction

Look at cards missing a vertex of R. The complete H-side now survives, so B is already recognizable from its H color and degree. In each such card save the B by surviving-R cross array and erase those edges to obtain S-c if c was the card's omitted vertex. Compare the edge count of this erased card with the known complete S to read deg_S(c). Together with the missing color (determined from the full deck) this selects exactly the occurrences deleting a member of C.

Align each selected erased card to a model S-c for the appropriate c in C. Any two alignments differ by an isomorphism between two such deleted skeletons and hence lift to S. Thus the retained cross array with its one column absent is given modulo A. As in the row averaging identity, for a test on column set V, average the values over all elements of A whose action on a given card retains the tested columns. Sum over all |C| extracted cards and divide by |C|-|V intersect C|. The reason is that A preserves C, and each term in the group average misses exactly the |V intersect C| forbidden deletions. This works when |V intersect C|<|C|. In particular for any fixed c0 in C one can recover the orbit-averaged indicator of every complete pattern on **all columns except c0**. Only the omitted columns in C need to be recognizable and liftable.

## Common edge sum and row-weight slices

Suppose two different array orbits give the same colored deck. Let f be the difference of their uniform A-orbit measures on binary arrays in the fixed skeleton model. The original row records show that all one-row marginals of f vanish. The new opposite-side records give a zero one-column marginal for each deleted column c0 in C.

All support points of f have the same total number t of ones: each orbit preserves the count and the parent edge count minus e(S) gives the common value t. This common count is also computable solely from the row packet by summing the number of surviving ones and dividing by m-1. For any vector w of labelled row sums, restrict f to arrays of weight vector w. The restriction still has all one-row marginals zero: fixing all other rows in a fiber fixes their weights, and the remaining row's weight is forced by t. Thus a fiber stays in one weight vector or misses that vector entirely. Every nonzero weight slice has support at least 2^m by the zero-marginal lemma in [ROW-PARITY-BOUNDARY.md](ROW-PARITY-BOUNDARY.md).

If the support of f has fewer than 2^(m+1) points there can therefore be only a single nonzero weight slice. On that slice, deleting one column is an injective projection: given the remaining entries, the missing bit in row i is w_i minus the residual row sum. A nonzero signed measure on that slice cannot project to zero. This contradicts the opposite-side data, since |supp(f)|<=2|A|<2^(m+1) under the stated bound. Thus no two different array orbits can give the same colored deck in that range.

### Further weight certificates

The set W of realized *labelled* row-weight vectors is available: choose any deleted row position, use the proper-row data for the distribution of the other rows, and restore the missing weight by subtracting their sum from t. The same W is forced for any same-deck candidate. It is a single A-orbit because the full arrays are, and the cross-array action permutes row coordinates and within-row column positions. If the two full array orbits are disjoint, every w in W contributes a nonzero slice: supports cannot cancel at identical arrays. Therefore |A|<|W| 2^(m-1) already forces reconstruction from the row records alone.

If any two distinct w,w' in W differ by at least two in some coordinate, a complete pattern with one column missing is consistent with at most one vector w. Each possible w lies coordinatewise in the two choices residual sum and residual sum+1. Thus deletion of c0 is injective on the union of all candidate support points, not just a single weight slice. Its exact marginal gives uniqueness with no group order bound. This includes constant row-degree patterns, and more generally a known palette of row weights with no consecutive values. The condition is stronger than just knowing the multiset of row degrees when that palette has adjacent values.

## Check against the parity example

Use the CFI-side example in [ROW-PARITY-BOUNDARY.md](ROW-PARITY-BOUNDARY.md) and select C as the vertices w_s of the even-label color. They form one color-and-degree class in S. Any isomorphism after deleting a member of C fixes the named pairs of endpoint vertices as sets. Its pair flips must have even parity, because some w labels survive and their translated neighborhoods must still be even. The shift of the complete even label set extends the isomorphism, sending the deleted label to the other deleted label by complement. H is unchanged on this deletion side, and its singleton leaf colors fix its incidences. The new lift condition therefore holds and |A|=2^(m-1)<2^m. In this example all rows have weight one as well. Both criteria explain why the opposite packet breaks the exact ambiguity of the row-only method.

## Ordinary-deck transfer and prior art

As before, take the named shaded side colors from a unique asymmetric anchor when working from an ordinary deck. Exactly the anchor-preserving cards give the colored residue deck. The reconstructed colored residue determines its edges to the anchor, hence the ordinary graph. Not all ordinary graphs are asserted to admit an eligible anchor or skeleton.

[Kelly-style group-action deck counting, Alon–Caro–Krasikov–Roditty](https://www.sciencedirect.com/science/article/pii/0095895689900166), [Radcliffe–Scott](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903), and the distinct [bipartite incidence-deletion problem of Tsoukalas et al.](https://arxiv.org/html/2605.22763v2) provide relevant context. The present two-sided criterion is for vertex deletion with a recoverable skeleton: the extra data are an entire aligned column marginal and not merely a degree sequence. The proof uses the weight-slice property of fixed-total binary arrays. Exact priority for the criterion is unverified.

**Audit:** only full H-cards are used to locate B on the R-deletion side; the omitted degree on that side must be computed *after* erasing cross edges. The orbit-averaged column indicator is counted once per group term for a pattern omitting only c0. Row slicing uses the common total t and no assumption of globally named individual rows. Projection injectivity is applied either within the sole nonzero slice or under the explicit coordinate-gap test. No conclusion is asserted for the general conjecture or for equality in the new group bound.
