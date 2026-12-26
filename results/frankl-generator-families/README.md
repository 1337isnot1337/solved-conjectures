# Frankl’s union-closed sets conjecture — two classes of generating families

**The full conjecture remains open.** We prove the half-frequency bound when the ground set has a cyclic order in which each generator fits inside four consecutive positions. The number of positions is arbitrary. Generators may skip positions, vary from site to site, and overlap across the end of the order. The proof uses a finite list of local frequency certificates. [Proof, prior theorems and replay](PROOF.md) · [Background on Frankl’s conjecture](https://epubs.siam.org/doi/10.1137/25M180874X)

We also obtain a quantitative bound under a different hypothesis. If every generator has the same size $k\ge3$, each point is in exactly three generators, and the incidence graph has girth at least 16, then **every** point occurs in at least 51.8208% of the unions. For $k\ge15$, pairwise intersections of size at most one suffice for a 65.7% bound. [Proof](HIGH-GIRTH.md)

Run `python3 tree_messages.py` and `python3 message_audit.py` for the frequency bound. Run `python3 span_four.py` here with NumPy, SciPy and a C++20 compiler. It constructs the overlap graph and checks every claimed weight vector by explicitly enumerating the compatible unions. No priority is claimed.

**Lean status:** Partial. Both frequency bounds are fully formalized: `518208/1000000` under incidence girth at least sixteen for every `k ≥ 3`, and `657/1000` under linearity for `k ≥ 15`. The full cyclic span-four formalization remains incomplete. The [high-girth receipt](../../docs/verification/frankl-components-44516856625/high-girth-theorem.json) records its exact 64-module strict-source, all-owned-axiom, and stock-kernel checks. See the [authoritative scope and remaining gaps](../../docs/lean-checkpoints-2.md#complete-frankl-high-girth-frequency-theorem).

The integer local checker and its maximal-cover equivalent have passed strict Lean source checks, the axiom audit, and independent kernel replay. These theorems establish checker semantics and soundness. The finite window weight tables remain a separate obligation. [Checker scope and reproduction](../../docs/frankl-fc-formalization.md#local-maximal-cover-checker)

The full Vaughan shortcut and all cyclic span-four families on at most six sites are now checked in Lean. The period-seven-through-ten residual results retain an explicit graph-membership hypothesis. The remaining window and graph data are required for the complete span-four theorem. [Exact checked packet](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/frankl-fc-packet-6544adcc.json)

The exact mask checker and finite-domain constructor are also checked and registered. They support literal short-cycle generator masks. Their [hosted receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/frankl-mask-domains-a632fc82.json) records the ten-module gate. The [reproduced candidate rows](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/frankl-generator-families/width_four_weight_candidates.json) and [independent literal replay](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/frankl-generator-families/replay_small_cyclic_weight_candidates.py) remain candidate-data evidence until their full Lean batches pass.

The Lean packet also includes the conditional all-period span-four
assembly, a 48-case short-period weight pilot, and exact injective transport.
The complete finite tables remain pending. The
[orbit scope](../../docs/frankl-cyclic-weight-orbits.md) distinguishes checked
generic theorems from candidate data; the
[formalization status](../../docs/lean-checkpoints-1.md#frankl-cyclic-assembly-and-weight-helpers--19-november-2026)
records all five hosted receipts.

## Prove2Me submissions

**Supporting statements**

- [All points have frequency at least 657/1000](../../integrations/prove2me/missions/frankl-generator-high-girth/linearity.lean) · [@vincentmele](https://prove2.me/submissions/ef498e14-1077-46b4-801f-b25cd610ba0e) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/frankl-generator-high-girth/linearity.lean)

  For a finite family of k-element sets with k ≥ 15, each point in exactly three sets and any two distinct sets sharing at most one point, every point belongs to at least 657/1000 of the distinct unions, including the empty union in the count. @vincentmele ported Cinna Davis’s 16 Lean modules for large generators and indexed the generators by the members of the family. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FranklLargeTheorem.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
