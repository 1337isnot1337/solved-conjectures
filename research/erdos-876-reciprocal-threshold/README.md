# Reciprocal sums after a fixed initial block

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

[Yang’s Problem 5.3](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) asks whether a sequence of distinct increasing positive integers can have reciprocal sum greater than $`2.10`$ if no term is a sum of distinct earlier terms. It is part of [Erdős problem 876](https://www.erdosproblems.com/876). The [original question](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10) asks for the full maximum.

**Partial result.** Fix a block of the first $`r`$ powers of two, starting at 1. Let $`d=2^r`$. Among all valid extensions with next term at least $`N`$, the supremum of the whole reciprocal sum tends to
```math
 2-\frac2d+\max_{k\ge1}\frac{\log(k+1)}{d-1+k}
```
as $`N`$ tends to infinity. This is always less than $`2.01`$. For example, after the single term 1 the limiting tail is $`\log(3)/3`$, attained in the limit by taking the terms congruent to 1 modulo 3 from $`N`$ up to but excluding $`3N`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) works for every integer $`d\ge1`$ when the forbidden remainders form the interval from 0 to $`d-1`$. A single congruence class in an interval gives the sharp lower bound. For the upper bound we translate neighborhoods at prescribed distances in the limiting support. Coupling adjacent unit intervals turns their different reciprocal weights into one common path inequality.

**Stability.** The [classification of sequences approaching the limit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) recovers the arithmetic structure from the weight. For $`d\ge2`$, let $`k`$ be the maximizing index and put $`q=d-1+k`$. If the first term of the tail is $`M`$ and $`M`$ tends to infinity, approaching the optimum forces nearly all of one residue class in each interval $`[iM,(i+1)M)`$ for $`1\le i\le k`$. The residue is $`1+i(M-1)`$ modulo $`q`$. Away from the endpoints even a single term in another residue is eventually impossible. At $`d\ge3`$ the only possible minima modulo $`q`$ are 0 and 1. At $`d=2`$ all three residues are possible. Conversely trimmed progressions realize every one of these cases.

The case with no prefix recovers [Levine’s limit](https://doi.org/10.1016/0022-314X(80)90061-X). A [recent manuscript on correction terms](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/main/paper.typ) studies that case more precisely. [Puniru’s report](https://github.com/Puniru01/erdos-876-note/blob/d1e7198a05528409fdef8ccdedf8c413380ba39c/REPORT.md) gives bounds on the unrestricted problem and studies fixed initial terms. Our proof uses ideas from both, with the dependencies specified in the text. We have not independently verified the report’s full numerical certificate.

**Scope.** The bound is asymptotic for each fixed $`d`$. It supplies no numerical cutoff for $`N`$ and leaves Yang’s threshold and the maximum open.

## Checks

Two independent internal readers checked the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/865057ce91d38e707fb280ead30934b6a521c078/research/erdos-876-reciprocal-threshold/PROOF.md) on 27 December 2026. Both checked the normalization, the choice of distinct approximating terms, the offset differences, the coupling and the envelope argument. One also reproduced all fifteen rows of the finite table by exact rational arithmetic. The other checked the tight row at $`D=4`$. Both flagged the same typesetting problem, since corrected by restoring the math fences on two displays. These are internal written checks. There is no formalization or external referee report, and priority is unverified.

Two further independent readings on the same date checked the [stability proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) at SHA-256 `9c4e113f03f5fe59cfd18196fb54a68e8c38e42a13f66757d4b9d86545acdf9b` against the preceding theorem. Both covered the median normalization, possible coincident source intervals, equality in the coupling, recovery of the translated indicators, the diameter bound, the two exclusions of individual exceptions and the converse construction. Neither found a gap. The two readers were the same as for the limiting theorem.
