# Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement conjecture

**Proved in writing.** The derangement proportion tends to zero, with every fixed diagonal count diverging in probability. [Partial Lean verification](FORMALIZATION.md) covers the displacement and diagonal-count identities and the finite spine-record counts. An [external Lean proof](#external-lean-proof-of-a-mission-statement) of a lower bound, that $`n^{\varepsilon}`$ times the proportion tends to infinity for every $`\varepsilon>0`$, is recorded separately; it does not give the limit.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #441](https://github.com/1337isnot1337/solved-conjectures/issues/441)

**Quantitative supplement:** [Matching-scale occupation estimates and two-sided inverse-polylogarithmic probability bounds](LOGARITHMIC-BOUNDS.md).

**Application to enumeration.** [Zixuan He’s 30 November 2026 abstract](https://api.datacite.org/dois/10.5281/zenodo.24665800) uses both estimates on the proportion of separable derangements, namely convergence to zero and decay slower than every fixed inverse power, to argue that the counting series is not D-finite. The generating-function question is separate from the two limits. The [deposit](https://zenodo.org/records/24665801) was removed on 18 December. This comparison uses only the surviving abstract.

**Later estimates.** [Hrishikesh Huilgolkar’s 3 December draft](https://github.com/hrishikeshio/math-proof-collection/blob/af3cc586a35b40b81eae784be554934db08aaa43/derangement-proportions/separable-derangement-constant.md#L3-L14) reports that the proportion is asymptotic to $`C/(\log n)^2`$ for a positive constant $`C`$. It credits the project’s tree and random walk representations and two-sided bounds. [F1Justin’s equation (2)](https://github.com/F1Justin/MathLab/blob/53ef110c72325f7b9aad09b8b042034da73202ca/research/phase-twelve/separable-asymptotics/README.md#L28-L44), [reported on 26 December](https://github.com/1337isnot1337/solved-conjectures/issues/442#issuecomment-8092431325), adds a relative correction of order $`\log\log n/\log n`$. Both manuscripts credit the earlier work. The project’s Lean statements do not include either refinement.

## External Lean proof of a mission statement

[The proportion decays more slowly than every inverse power](../../integrations/prove2me/missions/separable-derangement-limit/slower-than-every-power.lean) · [Lean proof](../../integrations/mission-proofs/slower_than_every_power.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every $`\varepsilon>0`$, $`n^{\varepsilon}`$ times the proportion of derangements among separable permutations of length $`n`$ tends to infinity. This is the consequence that the [power-law refutation](../separable-derangements-asymptotic/PROOF.md) draws from its estimate $`\exp(-o(\sqrt{\log n}))`$ for the proportion; that estimate, the inverse-polylogarithmic bounds in [LOGARITHMIC-BOUNDS.md](LOGARITHMIC-BOUNDS.md) and the limit zero proved in [PROOF.md](PROOF.md) are not part of the statement. The seven modules in [FORMALIZATION.md](FORMALIZATION.md) use their own definitions and do not define pattern avoidance or the proportion. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
