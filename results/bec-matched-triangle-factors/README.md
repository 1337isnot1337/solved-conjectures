# Bollobás–Eldridge–Catlin conjecture

**Lean status:** none.

**Unranked structural partial.** For sufficiently large even class size s and even class count L at least s + 2, arbitrary red graphs of maximum degree at most s pack against blue matched-cluster cycle factors. The cycle length profile, cluster interiors, and interface matchings may be arbitrary within this model. At L = s + 2, full interfaces and clique-minus-perfect-matching interiors reach the exact degree-product threshold with both degree caps s. A separate proof covers every prescribed quotient forest of fixed maximum degree, including branching trees, under the same conditions. Neither proof covers general branching quotients with cycles or settles the unrestricted conjecture.

- [Arbitrary cycle factors: theorem and proof](CYCLE-FACTORS.md)
- [Arbitrary bounded-degree forests: theorem and proof](FORESTS.md)
- [Triangle-factor case](GENERAL.md)
- [Sparse cuts and reservation transfer](CUTS.md)
- [Triangle product lemmas](ROTORS.md)
- [Original extremal-cut proof](PROOF.md)
- [Sources, priority, and verification scope](AUDIT.md)

Direct written self-audit. No independent review or Lean formalization.

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). When both edge sets are matchings, hard-list packing is polynomial-time solvable if every blue allowed cycle has at most four vertices, even with longer red allowed cycles. A six-vertex cap on both sides already allows NP-complete instances. If the blue edge set can contain two-edge paths, hardness already occurs with four-vertex allowed cycles. This does not resolve unrestricted BEC.

## Exact packing under robust common-neighborhood cuts

- [Initial candidacy and local edit stability](INITIAL-CANDIDACY-DENSITY.md).
- [Uniform candidacy after one legal fixing](ONE-ROUND-UNIFORM-RESIDUAL-CANDIDACY.md).
- [Exact robust-cut packing theorem](ROBUST-COMMON-NEIGHBORHOOD-PACKING.md), including infinite families with growing degree maxima on both sides.

- [Pair-only robust cut packing](PAIR-ONLY-ROBUST-CUT-PACKING.md): no cutwise upper bound on triple neighborhoods is required; the global triple bound remains.

- [Lower-pair-cut packing](LOWER-PAIR-CUT-PACKING.md): uses no triple-neighborhood hypotheses and covers smaller degree caps below the square root, subject to the stated host properties.

- [Balanced two-hit expansion theorem](BALANCED-TWO-HIT-PACKING.md): handles exact equality with equal growing degree maxima in its explicit host class, using neither pair nor triple codegree bounds.

- [Two-hit expansion without local clustering](TWO-HIT-PACKING-NO-CLUSTERING.md): removes the local neighborhood-density assumption and gives a spectral alternative to the singleton cut hypothesis.

Written self-audits only. The general conjecture is not resolved.

## Robust asymptotic list packing

[Written theorem and exact-product corollary](ASYMPTOTIC-LIST-PACKING.md): a sparse forbidden board is allowed at fixed residual degree-product slack. In the original exact BEC problem this extends a legal exceptional prepack when the remaining target has a fixed degree gap, without requiring any cut estimate or local neighborhood condition. Direct self-audit only; unrestricted BEC remains open.

## Exact packing with a locally sparse input

[Written theorem](LOCALLY-SPARSE-INPUTS.md): with growing degree caps, it suffices that each nearly full neighborhood in one graph has a fixed positive fraction of missing pairs. There is no local or cut hypothesis on the other graph. The [uniform-board list theorem](UNIFORM-FORBIDDEN-BOARD.md) is the completion input. This includes balanced triangle-free examples and remains a structured result only. Direct written self-audit; no independent review or Lean.

[Fixed product gain](LOCALLY-SPARSE-PRODUCT-GAIN.md): the same local condition permits a fixed multiplicative gain above the BEC product and an arbitrary initial forbidden board of maximum degree o(n). The earlier logarithmic triangle-free theorem is stronger in its stated smaller-degree range.
