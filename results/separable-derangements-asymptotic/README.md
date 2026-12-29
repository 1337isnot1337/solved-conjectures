# Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement asymptotic conjecture

**Lean status:** partial. Multiplying the derangement proportion by any positive power of the length gives a sequence tending to infinity. Converting this to a statement about the counts also uses the growth of the total number of separable permutations. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-285).

**Disproved.** Refutes every proposed fixed power exponent by exact finite two-branch counting and saturation of the occupation loss.

**Application to enumeration.** [Zixuan He’s Theorem 2](https://worldresearchstate.com/research/papers/WRS-P000070/v/1/paper.pdf#page=5) uses the two estimates here to show that the ordinary generating function for separable derangements is not D-finite. The [introduction](https://worldresearchstate.com/research/papers/WRS-P000070/v/1/paper.pdf#page=1) and [references 4 and 5](https://worldresearchstate.com/research/papers/WRS-P000070/v/1/paper.pdf#page=8) credit the project for convergence of the proportion to zero and decay slower than every fixed inverse power. See the [30 November registration](https://api.datacite.org/dois/10.5281/zenodo.24665800).

**Earlier prediction.** [Eric Cowan, 21 August 2026](https://zenodo.org/records/22044502/files/separable-derangements.pdf#page=1) derived a nonlinear recurrence for exact counts and gave numerical evidence for a zero limit. He proposed decay proportional to $`1/\log n`$. That rate was a prediction. The project proved convergence to zero and ruled out decay by a fixed positive power of $`n`$. The subsequent inverse-square logarithmic estimates predict a different rate.

**Later estimates.** [Hrishikesh Huilgolkar’s 3 December draft](https://github.com/hrishikeshio/math-proof-collection/blob/af3cc586a35b40b81eae784be554934db08aaa43/derangement-proportions/separable-derangement-constant.md#L3-L14) reports that the proportion is asymptotic to $`C/(\log n)^2`$ for a positive constant $`C`$. It credits the project’s tree and random walk representations and two-sided bounds. [F1Justin’s equation (2)](https://github.com/F1Justin/MathLab/blob/53ef110c72325f7b9aad09b8b042034da73202ca/research/phase-twelve/separable-asymptotics/README.md#L28-L44), [reported on 26 December](https://github.com/1337isnot1337/solved-conjectures/issues/442#issuecomment-8092431325), adds a relative correction of order $`\log\log n/\log n`$. Both manuscripts credit the earlier work. The project’s Lean statements do not include either refinement.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #442](https://github.com/1337isnot1337/solved-conjectures/issues/442)

## Lean proof of the power estimate

[Jaaaayden](https://github.com/Jaaaayden), using Claude Opus 5.6, [proved](https://github.com/1337isnot1337/solved-conjectures/pull/2916) that multiplying the proportion of separable derangements by any positive power of the length gives a sequence tending to infinity. This is the power estimate used to disprove the proposed count asymptotic. Whether the proportion itself tends to zero is a [separate question](../separable-derangements-limit/).

[Mission statement](../../integrations/mission-proofs/../prove2me/missions/separable-derangement-limit/slower-than-every-power.lean) · [Lean proof](../../integrations/mission-proofs/slower_than_every_power.lean) · [Checks](../../integrations/mission-proofs/README.md#reproduce-the-checks)
