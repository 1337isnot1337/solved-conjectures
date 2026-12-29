# Frankl’s union-closed sets conjecture — two classes of generating families

**The full conjecture remains open.** We prove the half-frequency bound when the ground set has a cyclic order in which each generator fits inside four consecutive positions. The number of positions is arbitrary. Generators may skip positions, vary from site to site, and overlap across the end of the order. The proof uses a finite list of local frequency certificates. [Proof, prior theorems and replay](PROOF.md) · [Background on Frankl’s conjecture](https://epubs.siam.org/doi/10.1137/25M180874X)

**A claim about the general case.** [Jamolidin Abdurakhmanov’s proposed proof](https://zenodo.org/records/18407785/files/Frankl_Conjecture_Proof.pdf#page=4) invokes a heavy-column criterion for binary matrices. [Nelson Daniel Spence](https://github.com/Fieldnote-Echo/frankl-conjecture-audit/blob/e86880271babdeab1eae75e467431d94b08d6145/frankl-conjecture-audit.tex#L132-L193) gives a five-row example against that criterion. Each column has just two ones. The rows are not closed under unions, so this objection concerns the proof mechanism. Our two results concern the specified classes of generators.

We also obtain a quantitative bound under a different hypothesis. If every generator has the same size $k\ge3$, each point is in exactly three generators, and the incidence graph has girth at least 16, then **every** point occurs in at least 51.8208% of the unions. For $k\ge15$, pairwise intersections of size at most one suffice for a 65.7% bound. [Proof](HIGH-GIRTH.md)

**How many generators can contain a point?** [David Ganz, 28 December](https://hexagonmath.org/pdf/2612.10657v1#page=1) proves the half-frequency conclusion when every point lies in at most four generators and two distinct generators meet in at most one point. [Andres Aguilera, Theorem 1, 29 December](https://hexagonmath.org/pdf/2612.10788v1#page=1) allows arbitrary intersections when each point lies in at most three generators. These are existence results for one frequent point. The quantitative result above gives a larger frequency for **every** point under additional hypotheses. The cyclic span condition alone permits more than three generators at one point.

**An extension property.** [Shenhao Huang, Theorem 1](https://hexagonmath.org/pdf/2612.10848v1#page=1) considers linear systems of seven-element sets, where two sets intersect in at most one point. Average point degree at least $`95025/9068`$ guarantees that every union-closed extension has an original point in at least half its members. Our regular systems have degree three, and our frequency bound concerns every point in the family of unions they generate.

**Other tests of the conjecture.** [Andres Aguilera, Theorem 1](https://hexagonmath.org/pdf/2612.10796v1#page=1) proves the half-frequency conclusion with probability tending to one for independent uniform $k$-set generators, uniformly in $k$ and the number of generators. [Shenhao Huang, Theorem 1](https://hexagonmath.org/pdf/2612.10847v1#page=1) reports that every counterexample has at least 731 members and at least three distinct incidence columns of degree at least 365. The two classes treated here have structural hypotheses and no upper bound on family size.

**Density and mean size.** With the empty set adjoined, write $`m`$ for the number of sets on a nonempty union of size $`n`$. [Andres Aguilera, Theorem 1](https://hexagonmath.org/pdf/2612.08211v1#page=1) proves the half-frequency conclusion at $`m\ge(5/48)2^n`$. [Christopher D. Long, version 2](https://hexagonmath.org/pdf/2612.08301v2#page=1) lowers that sufficient density to $`3/50`$. At the other end, [Shenhao Huang, Theorem 1](https://hexagonmath.org/pdf/2612.11168v1#page=1) proves the conclusion if mean set size is at most $`\tfrac{1}{2}\log_2 m+15/8`$. Huang also allows the test before adjoining the empty set. Long uses a certificate checked by rational arithmetic. Huang’s estimates use 5,069 certificate leaves. We have not replayed either check.

**Unrestricted frequency.** [Bogdan Dumitru, version 2](https://hexagonmath.org/pdf/2612.04815v2#page=1) reports a universal frequency above $`0.4043`$ using a computer-assisted proof and estimates of Shao and Zhou. [Kaibo Wang](https://hexagonmath.org/pdf/2612.09929v1#page=1) reports a bound above $`0.404659`$ with a computer-assisted argument that relies on an earlier archive. We did not replay those certificates. Neither estimate reaches one half.

Run `python3 tree_messages.py` and `python3 message_audit.py` for the frequency bound. Run `python3 span_four.py` here with NumPy, SciPy and a C++20 compiler. It constructs the overlap graph and checks every claimed weight vector by explicitly enumerating the compatible unions. No priority is claimed.

**Lean status:** Full for both classes of generators. [@Nickrobbins95](https://prove2.me/submissions/4262f401-976f-477c-a34f-409083b5582d) proved the [half-frequency bound](https://prove2.me/theorems/df483039-f1b6-582d-93e7-65d8b3ba98e3?view=graph) for cyclic windows of four positions at every cycle length. The proof counts each distinct union once, including the empty union, and requires a nonempty generator. Prove2Me checked the proof and its [four supporting proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#cyclic-generators).

The shared Lean package proves both all-point frequency bounds. The [64-module verification](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/frankl-components-44516856625/high-girth-theorem.json) covers the high-girth proof. The [earlier report](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-checkpoints-2.md#complete-frankl-high-girth-frequency-theorem) describes the separate effort to formalize the written certificate argument.

### Earlier certificate checks

The integer local checker and its maximal-cover equivalent have passed strict Lean source checks, the axiom audit, and independent kernel replay. These theorems establish checker semantics and soundness. The finite window weight tables remain a separate obligation. [Checker scope and reproduction](../../docs/frankl-fc-formalization.md#local-maximal-cover-checker)

The full Vaughan shortcut and all cyclic span-four families on at most six sites are now checked in Lean. The period-seven-through-ten residual results retain an explicit graph-membership hypothesis. That approach still needs the remaining window and graph data. The accepted Prove2Me proof covers these lengths directly. [Exact checked packet](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/frankl-fc-packet-6544adcc.json)

The exact mask checker and finite-domain constructor are also checked and registered. They support literal short-cycle generator masks. Their [hosted receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/frankl-mask-domains-a632fc82.json) records the ten-module gate. The [reproduced candidate rows](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/frankl-generator-families/width_four_weight_candidates.json) and [independent literal replay](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/frankl-generator-families/replay_small_cyclic_weight_candidates.py) remain candidate-data evidence until their full Lean batches pass.

The Lean packet also includes the conditional all-period span-four
assembly, a 48-case short-period weight pilot, and exact injective transport.
The complete finite tables remain pending. The
[orbit scope](../../docs/frankl-cyclic-weight-orbits.md) distinguishes checked
generic theorems from candidate data; the
[formalization status](../../docs/lean-checkpoints-1.md#frankl-cyclic-assembly-and-weight-helpers--19-november-2026)
records all five hosted receipts.

## Prove2Me submissions

**Incidence girth at least sixteen**

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/frankl-generator-high-girth/goal.lean) · [@Nickrobbins95](https://prove2.me/submissions/ee86512d-e987-4a62-949b-b24278625f6f) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/frankl-generator-high-girth.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#generator-frequency)

Every point occurs in at least 51.8208% of the distinct unions, including the empty union in the denominator. This requires uniform size at least three, three generators per point and incidence girth at least 16. Prove2Me verified this proof on 28 December 2026.

**Cyclic span four**

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/frankl-generator-families/goal.lean) · [@Nickrobbins95](https://prove2.me/submissions/4262f401-976f-477c-a34f-409083b5582d) · 27 December 2026 · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/frankl-generator-families.lean) · [Dependencies](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#cyclic-generators)

**Supporting statements**

- [All points have frequency at least 657/1000](../../integrations/prove2me/missions/frankl-generator-high-girth/linearity.lean) · [@vincentmele](https://prove2.me/submissions/ef498e14-1077-46b4-801f-b25cd610ba0e) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/frankl-generator-high-girth/linearity.lean)

  For a finite family of k-element sets with k ≥ 15, each point in exactly three sets and any two distinct sets sharing at most one point, every point belongs to at least 657/1000 of the distinct unions, including the empty union in the count. @vincentmele ported Cinna Davis’s 16 Lean modules for large generators and indexed the generators by the members of the family. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FranklLargeTheorem.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
