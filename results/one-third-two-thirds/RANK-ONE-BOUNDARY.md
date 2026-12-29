# Poset balance: exact boundary mixtures have a rank-one constraint

**Scope.** A strengthened local sufficient certificate for the 1/3–2/3 conjecture, not a new numerical balance bound or a full proof. It is an exact finite reduction for each fixed reference window. Written self-audit only; no independent review, formalization, or priority claim.

**Earlier factorization.** [Kevin Fathi, Theorem 33.6](https://zenodo.org/records/23002022/files/Balanced_Pairs_in_Eight_Thin_Posets%20%281%29.pdf#page=109) already factors exterior multiplicities as a rank-one matrix indexed by left and right profiles. Corollary 33.8 uses that restriction in a test for feasible laws. Here the indices are two boundary ideals. The rank-one property concerns the weights after dividing by the number of bridge orders. We claim no priority for the factorization principle.

Use the two cuts and their buffer from the [locality theorem](PROOF.md). Suppose the cut distance is at least twice the maximum incomparability degree. Every candidate ideal I at the left cut is contained in every candidate ideal J at the right cut, through the deterministic reference core between the two buffers. Write E(I,J) for the number of linear extensions of the induced bridge J minus I. All these counts are positive and determined by the window.

Let W(I,J) be the joint boundary probability in the full poset. In addition to the lower bound from the reset argument, it obeys the exact identity

```math
W(I,J)=\frac{a(I) E(I,J) b(J)}
              {\sum_{U,V} a(U) E(U,V) b(V)} ,
```

where a(I) counts extensions of the left ideal I and b(J) counts extensions of the complement of the right ideal J. To prove this, split a full extension conditioned on its two ideals into the order in I, the bridge order, and the order after J. The two ideals guarantee that every concatenation respecting the three induced orders is valid; this gives the product count, and summing over the possible ideal pairs gives the denominator. Thus W divided entrywise by E is a positive rank-one matrix, although W itself need not be rank one. In particular its four-cell odds ratios are those of the bridge matrix, regardless of the unobserved exterior.

For each candidate comparison f among central elements, let E_f(I,J) count bridge orders in which that comparison is in its designated direction. The full probability is the ratio of the bilinear form with matrix E_f to the bilinear form with matrix E, both evaluated on the same positive side vectors a and b. Normalize each vector to sum to one. For any selected pattern of unbalanced directions, ask whether there exist such positive vectors with every comparison strictly below one third or above two thirds in its specified sense. Since the common denominator is positive, these are strict bilinear inequalities in the two side vectors with integer coefficients. To certify a window, exclude feasibility for all patterns. Adding the proven lower bound on every joint boundary weight is legitimate after clearing the common denominator. The resulting real-algebraic feasibility problems are finite and exact (and can be checked by quantifier elimination in principle). This is a sufficient test: a feasible pair of side vectors need not occur as counts from any actual exterior.

This refines the convex-hull outer approximation; each rank-one-weighted vector is in that hull, while not every joint weight matrix can satisfy the odds-ratio identities. Individual extrema over all positive side vectors, without state-weight floors, can still approach any chosen single bridge state by concentrating the side vectors. The extra restriction is most relevant when a certificate needs to rule out an unbalanced pattern of **several** comparisons simultaneously. No concrete improvement of the solved thinness threshold follows without finding windows that pass this test and proving every poset in the intended class contains one.

Source context: [Shepp's poset correlation paper](https://doi.org/10.1137/0604001), [Chan–Pak's survey of linear extensions](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), and [Aires–Chan–Pak–Panova v2](https://arxiv.org/abs/2609.30888v2). The three-part product is an elementary ideal decomposition; the proof above uses it only as an exact local feasibility constraint, not as a new correlation inequality.

[Immutable research checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/c1137d080b193288edd7aaa659bb55d7e7d880ea/research/one-third-two-thirds-rank-one-boundary.md).
