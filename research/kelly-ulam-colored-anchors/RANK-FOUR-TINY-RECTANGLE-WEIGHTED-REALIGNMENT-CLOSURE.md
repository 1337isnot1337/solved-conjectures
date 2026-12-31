# Tiny rectangle realignment: closing the exact rank-two handoff without aligning cards again

31 December 2026. Final bridge in the ordinary walk-corank-four campaign for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This treats the literal realignment in section 1 of [the coupled two-rectangle reduction](RANK-FOUR-TWO-RECTANGLES-COUPLED-ZERO-CROSS-CLOSURE.md). No assumption that the transposed vertices' individual deleted cards remain matched is required. No unrestricted reconstruction claim.

The recent weighted-profile results have proved that every rank-two discrepancy with a disjoint invariant cyclic splitting at walk corank four is an isomorphism, using the positive weighted homomorphism-count lemma from [Rutz's pinned Dec 28 manuscript](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex). A full actual-card alignment supplied the common full response x and the cyclic splitting in those notes; **the algebraic weighted-profile proofs thereafter use only the following data**:
- A and B are simple adjacency matrices with the same unlabelled ordinary deck, and their full walk functions coincide coordinatewise.
- Their common invisible space K has dimension four.
- B−A=pq^T+qp^T, with disjoint balanced signed p,q in K.
- A's cyclic pieces of p,q are disjointly supported, have orthogonal sum invariant and coupled only through −q p^T/2 and its transpose. Reflecting either piece conjugates A to B.

In particular the weighted-profile proofs do not use equality of vertex-indexed diagonal resolvents once those input facts hold. They compare weighted graph invariants intrinsic to the deck with its own full walk functions. This distinction will be used here.

## Direct construction of the cyclic splitting

In the two-rectangle core, K is the span of four disjoint balanced signed type indicators. By [the midpoint reflection](RANK-FOUR-FOUR-TYPE-MIDPOINT-REFLECTION.md), A' is obtained from A by negating either signed two-dimensional shore. Let the shore containing a tiny two-site type be span(u,p), where u is that tiny signed indicator and p the other signed indicator on the same shore. Since u has two opposite signs, its reflection T=Q_u is a literal transposition. Put B=T A' T, which is a simple binary adjacency with the same ordinary deck as A. As u and p are orthogonal, T Q_u Q_p=Q_p, hence

    B=Q_p A Q_p.

This simultaneously proves common walk responses: Q_p fixes M=K-perp pointwise, including ones, and x=(zI−A)^(-1)1 lies in M. Therefore (zI−B)^(-1)1=Q_p x=x. The common walk-invisible space is still K. This argument makes no claim about the individual deleted cards at the transposed u coordinates.

Write

    A p=a p+b,   b in K intersect p-perp.

In the orthogonal basis of the four disjoint signed lines, every vector of K intersect p-perp vanishes on the entire support of p. So b is supported off p, not merely orthogonal to it. The reflection difference is

    B−A=−2(p b^T+b p^T)/||p||².

If b=0 then B=A and the desired isomorphism is immediate. Otherwise define q=−2b/||p||². It is balanced because q in K; it is a signed indicator (nonzero coordinates exactly ±1) because p takes ±1 on its disjoint support and the corresponding binary changes are ternary. Thus B−A=pq^T+qp^T.

Let S denote the coordinate support of p and H=A[S^c,S^c]. The coordinate restriction of K intersect p-perp to S^c is H-invariant: for h in that subspace, A h lies in K, its p component is on S, and its remaining K component is on S^c and equals Hh. Let L_q be the internal cyclic span of q under H, embedded by zero on S. It is contained in K intersect p-perp, and is therefore disjointly supported from L_p=span(p). Internal action on L_p is a p, and the cross action from p to S^c is b=−||p||²q/2. By symmetry, the cross action from L_q to S is precisely −p q^T/2 (all K components on S are multiples of p). Hence L_p direct sum L_q is A-invariant and coupled just through this rank-one block. The orthogonal complement is invariant and unchanged under Q_p. Flipping L_q instead of L_p also yields B: their product negates this whole invariant cyclic space and commutes with A.

This is exactly the disjoint cyclic splitting needed in the weighted proofs, obtained directly from the four-type basis and the known reflection, **not inferred from hypothetical realigned diagonal resolvents**.

## Apply the correct weighted theorem

The dimension of L_q is one, two or three. If one, the discrepancy range is invariant and the [two-spectator weighted closure](RANK-TWO-WEIGHTED-INVARIANT-REPEATED-CLOSURE.md) applies. If two, [the one-spectator weighted closure](RANK-TWO-WEIGHTED-TWO-ONE-SPECTATOR-CLOSURE.md) applies with the names exchanged. If three, [the full (3,1) weighted closure](RANK-TWO-WEIGHTED-THREE-ONE-REPEATED-CLOSURE.md) applies with the names exchanged. All three proofs allow repeated full responses and all three use only the data enumerated above once the cyclic split is present. We have independently constructed those data for A,B. In each case A,B are isomorphic, and since B=T A' T, so are A,A'.

Thus every tiny-type rectangle case is reconstructed. Together with the all-four rectangle exclusions, the connected path, unbalanced four-cycle, and the other signed cores catalogued in the [rank-four ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md), this removes the last known weak-alignment obligation. A consolidated proof map is needed before promotion, with independent mathematical review of the full dependency stack.

Audit: the input cyclic pieces are proved from actual A and the disjoint signed basis, not from equality of B's indexed card polynomials; T is a literal permutation and preserves the unlabelled deck. The common x follows from conjugating the full resolvent by a reflector fixing M and ones. The ternary q normal form follows coordinate-by-coordinate from binary changes and disjoint support. The compression H preserves the restricted K complement exactly because the full K has one disjoint coordinate line on S. All possible cyclic dimensions exhaust the weighted branch list, without need for actual per-index matching in their subsequent weighted algebra. Credit Rutz for the weighted input and the earlier source and reflection geometry to Stanić, ProofAtlas and Wang–Wen–Guo as in the preceding stack. This bridge is self-audited only; independent review and formal verification absent, no priority certification. General Kelly–Ulam remains open.
