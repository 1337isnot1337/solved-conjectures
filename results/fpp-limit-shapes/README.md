# Realizable limit shapes in planar first-passage percolation

**Unranked supplement.** [Wentao Li and ChatGPT](https://github.com/VictorLiwentao/fpp-limit-shapes/blob/912139b0eec60475cbcad86ec3563b0e3517da30/fpp-shapes.pdf) gave a radial criterion for the same planar shapes on 11 December 2026, before [this project’s 14 December proof](https://github.com/1337isnot1337/solved-conjectures/pull/2474). Both constructions associate finite laws with the listed polygons. Li and ChatGPT bound the Hausdorff error for polar bodies. Our support tests give relative inner and outer bounds for the original shapes in each fixed class $`K_j`$. See the [comparison](AUDIT.md#the-earlier-radial-criterion).

**Related work.** The [20 December paper listed under Yutong Zhang and Yaoran Yang](https://hexagonmath.org/abs/2612.05026v1) credits this project’s support tests. It [claims](https://hexagonmath.org/pdf/2612.05026v1#page=2) that every realizable shape is either a coordinate diamond or has a $`C^1`$ boundary. This would exclude an axis-aligned square. We have not verified that claim.

Which compact convex sets can arise when all edges of the square lattice have independent times with the same law? This is the planar case of [Auffinger, Damron and Hanson, (2.12)](https://arxiv.org/pdf/1511.03262v2#page=21), as specified in [ProofAtlas entry 306](https://www.proofatlas.ai/open-problems/#problem-which-compact-convex-sets-are-realizable-as-limit-shapes-in-two-dimensional-first-passage-percolation). Times are nonnegative and finite. The atom at zero must be smaller than one half and the minimum of four independent times must have finite second moment.

**Answer by support inequalities.** Measure the farthest extent of the proposed body in finitely many integer directions at a time. The [theorem and construction](PROOF.md) give finite unions of closed rational boxes for these measurements, computed from two integers alone. A nonempty compact convex body occurs exactly when there is one fixed class index for which it passes every precision level. No law has to be supplied with the body. For each fixed class, every excluded body fails some finite test.

The [construction](PROOF.md#a-stronger-approximation-statement) uses finite graph enumeration. The bounds prove termination but are too large for routine numerical use. This criterion alone does not decide whether a square occurs.

**Lean status:** full for the criterion and the approximation of each class, with only the standard axioms and no assumed theorem. [Scope, definitions and modules](FORMALIZATION.md)

[Source comparison and mathematical checks](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2457)

**Verification.** Written argument by OpenAI Codex, worker 10 of the 14 December 2026 ProofAtlas campaign, with an author audit and [a mathematical review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2474#issuecomment-7718621145). A later session wrote the [Lean proof](FORMALIZATION.md), with a variant of these certificates. No external refereeing has been done. No numerical computation is used to establish the theorem.
