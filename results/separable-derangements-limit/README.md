# Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement conjecture

**Proved in writing.** The derangement proportion tends to zero, with every fixed diagonal count diverging in probability. [Partial Lean verification](FORMALIZATION.md) covers the displacement and diagonal-count identities and the finite spine-record counts. An [external Lean proof](#external-lean-proof-of-a-mission-statement) of a lower bound, that $`n^{\varepsilon}`$ times the proportion tends to infinity for every $`\varepsilon>0`$, is recorded separately; it does not give the limit.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #441](https://github.com/1337isnot1337/solved-conjectures/issues/441)

**Quantitative supplement:** [Matching-scale occupation estimates and two-sided inverse-polylogarithmic probability bounds](LOGARITHMIC-BOUNDS.md).

## External Lean proof of a mission statement

[The proportion decays more slowly than every inverse power](../../integrations/prove2me/missions/separable-derangement-limit/slower-than-every-power.lean) · [Lean proof](../../integrations/mission-proofs/slower_than_every_power.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every $`\varepsilon>0`$, $`n^{\varepsilon}`$ times the proportion of derangements among separable permutations of length $`n`$ tends to infinity. This is the consequence that the [power-law refutation](../separable-derangements-asymptotic/PROOF.md) draws from its estimate $`\exp(-o(\sqrt{\log n}))`$ for the proportion; that estimate, the inverse-polylogarithmic bounds in [LOGARITHMIC-BOUNDS.md](LOGARITHMIC-BOUNDS.md) and the limit zero proved in [PROOF.md](PROOF.md) are not part of the statement. The seven modules in [FORMALIZATION.md](FORMALIZATION.md) use their own definitions and do not define pattern avoidance or the proportion. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
