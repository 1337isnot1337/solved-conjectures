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

- [Separate expanding components](SEPARATE-EXPANDING-COMPONENTS.md): uses a small local product margin to pack disconnected targets at the exact global threshold.

Written self-audits only. The general conjecture is not resolved.
- [Expanding blocks with sparse interfaces](EXPANDING-BLOCKS-SPARSE-INTERFACES.md): low-degree links need not be absent; local packings respect earlier cross-block placements.
- [Dense islands and an expanding core](DENSE-ISLANDS-EXPANDING-CORE.md): equitable independent sets handle arbitrary internal island graphs, with a separate many-island transfer for equitably frugal sources.
- [Spectral interfaces](SPECTRAL-INTERFACES.md) and [quadratic placement margins](QUADRATIC-SPECTRAL-INTERFACES.md): separate cut and pointwise budgets permit larger cross-block degrees than arbitrary interfaces.
- [Fixed-relative-degree interfaces](FIXED-RELATIVE-DEGREE-INTERFACES.md): supports uniform marginals on the legal board so that regular spectral interfaces can consume a fixed fraction of the degree cap.
- [Finite biregular interfaces](FINITE-BIREGULAR-INTERFACES.md): the packing transfer works across finitely many unequal expanding blocks.
- [Irregular interfaces](IRREGULAR-INTERFACES.md): the row and cut degree budgets can differ; large-cut discrepancy replaces a spectral norm bound, with no local clustering at a smaller cut scale.
- [Growing irregular partitions](GROWING-IRREGULAR-BLOCKS.md): one weighted fixing test per row handles all earlier interfaces, with nearly square-root many blocks in exact-degree examples.
