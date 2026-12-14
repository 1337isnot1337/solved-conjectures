# Aharoni–Berger conjecture: two-pattern cycle blocks

**Status:** Partial result on an open problem.

**Lean status:** none.

The exact full-rainbow threshold holds on pseudoforest supports when every color offers an entire alternating pattern or nothing on each cycle. Colors may skip different cycles; forest edges are unrestricted. The general conjecture is open.

The proof gives a polynomial-time algorithm by safe deletion, a sharp counting inequality, and capacitated Hall. No independent mathematical review or priority claim.

[Proof, sources and audit](PROOF.md) · [Coordination issue #2296](https://github.com/1337isnot1337/solved-conjectures/issues/2296)

The [one-hole theorem](ONE-HOLE-PATTERNS.md) allows one unrestricted missing edge per offered alternating pattern and shows why two holes break the local packing capacity. The [cactus-pivot theorem](CACTUS-PIVOT-BUDGETS.md) handles arbitrary cycle slices under a bounded per-color pivot loss. The [feedback-edge certificate](FEEDBACK-THREAT-MATCHINGS.md) permits general support topology and has an explicit dense-family limitation. [Certificate recognition](PIVOT-RECOGNITION.md) is NP-complete on disjoint 6-cycles and reduces to 2-SAT on disjoint 4-cycles.
