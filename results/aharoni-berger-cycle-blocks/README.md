# Aharoni–Berger conjecture: two-pattern cycle blocks

**Status:** Partial result on an open problem.

**Lean status:** partial. The case in which the support is a disjoint union of even cycles has a [Lean proof](FORMALIZATION.md) using only the standard axioms; forest parts are not formalized.

The exact full-rainbow threshold holds on pseudoforest supports when every color offers an entire alternating pattern or nothing on each cycle. Colors may skip different cycles; forest edges are unrestricted. The general conjecture is open.

The proof gives a polynomial-time algorithm by safe deletion, a sharp counting inequality, and capacitated Hall. No independent mathematical review or priority claim.

[Proof, sources and audit](PROOF.md) · [Coordination issue #2296](https://github.com/1337isnot1337/solved-conjectures/issues/2296)

The [one-hole theorem](ONE-HOLE-PATTERNS.md) allows a missing edge in each offered alternating pattern. The [cactus-pivot theorem](CACTUS-PIVOT-BUDGETS.md) handles arbitrary cycle slices under explicit loss budgets, and the [feedback-edge certificate](FEEDBACK-THREAT-MATCHINGS.md) applies to general supports but fails on a positive dense family. [Certificate recognition](PIVOT-RECOGNITION.md) is NP-complete on disjoint 6-cycles and reduces to 2-SAT on disjoint 4-cycles. The [modular Hall reduction](MODULAR-NEAR-PERFECT.md) assembles verified near-perfect local packings across arbitrarily many cycle blocks.
