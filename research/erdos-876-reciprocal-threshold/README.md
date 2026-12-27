# Reciprocal sums after a fixed initial block

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

[Yang’s Problem 5.3](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) asks whether a sequence of distinct increasing positive integers can have reciprocal sum greater than $`2.10`$ if no term is a sum of distinct earlier terms. It is part of [Erdős problem 876](https://www.erdosproblems.com/876). The [original question](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10) asks for the full maximum.

**Partial result.** Fix a block of the first $`r`$ powers of two, starting at 1. Let $`d=2^r`$. Among all valid extensions with next term at least $`N`$, the supremum of the whole reciprocal sum tends to
```math
 2-\frac2d+\max_{k\ge1}\frac{\log(k+1)}{d-1+k}
```
as $`N`$ tends to infinity. This is always less than $`2.01`$. For example, after the single term 1 the limiting tail is $`\log(3)/3`$, attained in the limit by taking the terms congruent to 1 modulo 3 from $`N`$ up to but excluding $`3N`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) works for every integer $`d\ge1`$ when the forbidden remainders form the interval from 0 to $`d-1`$. A single congruence class in an interval gives the sharp lower bound. For the upper bound we translate neighborhoods at prescribed distances in the limiting support. Coupling adjacent unit intervals turns their different reciprocal weights into one common path inequality.

The case with no prefix recovers [Levine’s limit](https://doi.org/10.1016/0022-314X(80)90061-X). A [recent manuscript on correction terms](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/main/paper.typ) studies that case more precisely. [Puniru’s report](https://github.com/Puniru01/erdos-876-note/blob/d1e7198a05528409fdef8ccdedf8c413380ba39c/REPORT.md) gives bounds on the unrestricted problem and studies fixed initial terms. Our proof uses ideas from both, with the dependencies specified in the text. We have not independently verified the report’s full numerical certificate.

**Scope.** The bound is asymptotic for each fixed $`d`$. It supplies no numerical cutoff for $`N`$ and leaves Yang’s threshold and the maximum open.

## Checks

Two independent internal readers checked the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/865057ce91d38e707fb280ead30934b6a521c078/research/erdos-876-reciprocal-threshold/PROOF.md) on 27 December 2026. Both checked the normalization, the choice of distinct approximating terms, the offset differences, the coupling and the envelope argument. One also reproduced all fifteen rows of the finite table by exact rational arithmetic. The other checked the tight row at $`D=4`$. Both flagged the same typesetting problem, since corrected by restoring the math fences on two displays. These are internal written checks. There is no formalization or external referee report, and priority is unverified.
