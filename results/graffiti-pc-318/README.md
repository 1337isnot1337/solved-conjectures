# Graffiti.pc Conjecture 318 — well-total domination

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

**Result credit: [@JesterInABarrel on X](https://x.com/JesterInABarrel/status/2123233964827812334).** This result and proof were publicly shared by that account on November 18, 2026, through a ChatGPT conversation, and included here with permission. This is an external contribution. Neither Cinna Davis nor the repository's AI collaborator is credited with discovering or authoring this result.

## Result

Graffiti.pc Conjecture 318 (DeLaViña, 2007) is true. In fact, if a finite simple connected graph $G$ on at least two vertices satisfies

```math
\max_{v\in V(G)}\mathop{\mathrm{dist}}_{even}(v)\ \geq\ |E(\overline G)|,
```

then **every total dominating set contains a total dominating pair**. Consequently every inclusion-minimal total dominating set has exactly two adjacent vertices, and $G$ is well total dominated.

The original conjecture was listed as open in the [November 5, 2026 catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf).

## Proof, source and credit

- [Self-contained proof and sharpness example](PROOF.md)
- [Original public report by @JesterInABarrel](https://x.com/JesterInABarrel/status/2123233964827812334)
- [DeLaViña, *Written on the Wall II*, Conjecture 318 (March 4, 2007)](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf)

**Cite @JesterInABarrel when referring to this result.** This repository maintains an independently checked presentation, not a separate discovery claim.

## Verification

From the repository root:

```bash
python3 results/graffiti-pc-318/verify.py
```

The standard-library verifier checks 419,235 labeled graphs, including every graph of order 2–7 that could meet the hypothesis. All 7,337 qualifying graphs satisfy the stronger conclusion. It also checks a five-vertex sharpness example. The all-order proof does not rely on finite enumeration.

## Formalization

The all-order Lean theorem and the five-vertex sharpness example have passed local
source compilation, a transitive axiom audit, and independent kernel replay.
The hosted candidate checks also passed. All three modules are registered in
the accepted package, its required endpoint audit, and its kernel replay list.
See the [exact statements and local receipts](LEAN.md), the
[candidate checks](../../docs/lean-candidates.md), and the
[Lean status report](../../docs/lean-status.md).

## Prove2Me submissions

- [Total dominating pairs and the common minimum size](../../integrations/prove2me/missions/graffiti-pc-318/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_84/hex_d9/Sol_Prove2MeGraffiti318_conjecture_318.lean) · [@ichxorya](https://prove2.me/submissions/ec0787a5-a14d-42df-b622-3c9519cca92d) · 2026-12-16. @JesterInABarrel shared the original argument through ChatGPT. @ichxorya independently formalized it in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/graffiti-pc-318/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
