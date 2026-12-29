# Realizable limit shapes in planar first-passage percolation

**Earlier answer.** [Wentao Li and ChatGPT, Theorem 1.1](https://github.com/VictorLiwentao/fpp-limit-shapes/blob/912139b0eec60475cbcad86ec3563b0e3517da30/fpp-shapes.pdf), gave a radial criterion on 11 December, before this project’s 14 December argument. Both characterize the same planar limit shapes. We removed the question from the ranking. Our [support-value construction](PROOF.md#a-stronger-approximation-statement) gives relative-error bounds for the shapes in each fixed class and associates a finite law with every polygon on the list. See the [comparison](AUDIT.md#the-earlier-radial-criterion).

**Related work.** [Zhang and Yang](https://hexagonmath.org/pdf/2612.05026v1#page=2) credit this project’s countable support-value criterion. Their subsequent paper describes the planar shapes using boundary normals.

Which compact convex sets can arise when all edges of the square lattice have independent times with the same law? This is the planar case of [Auffinger, Damron and Hanson, (2.12)](https://arxiv.org/pdf/1511.03262v2#page=21), as specified in [ProofAtlas entry 306](https://www.proofatlas.ai/open-problems/#problem-which-compact-convex-sets-are-realizable-as-limit-shapes-in-two-dimensional-first-passage-percolation). Times are nonnegative and finite. The atom at zero must be smaller than one half and the minimum of four independent times must have finite second moment.

**Answer by support inequalities.** Measure the farthest extent of the proposed body in finitely many integer directions at a time. The [theorem and construction](PROOF.md) give finite unions of closed rational boxes for these measurements, computed from two integers alone. A nonempty compact convex body occurs exactly when there is one fixed class index for which it passes every precision level. No law has to be supplied with the body. For each fixed class, every excluded body fails some finite test.

The construction also gives certified approximations to the entire family in each class, including an approximating finite law for every listed polygon. It uses finite graph enumeration in a termination proof. The bounds are far too large for routine numerical use. The result gives a countable characterization. It leaves open how to recognize all such bodies by simpler geometric features and does not decide the square case.

**Lean status:** full for the criterion and the approximation of each class, with only the standard axioms and no assumed theorem. [Scope, definitions and modules](FORMALIZATION.md)

[Source comparison and mathematical checks](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2457)

**Verification.** Written argument by OpenAI Codex, worker 10 of the 14 December 2026 ProofAtlas campaign, with an author audit and [a mathematical review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2474#issuecomment-7718621145). A later session wrote the [Lean proof](FORMALIZATION.md), with a variant of these certificates. No external refereeing has been done. No numerical computation is used to establish the theorem.
