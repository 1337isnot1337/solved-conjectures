# Erdős’s question on superlevel lengths for Lagrange interpolation

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`0<c_2<2`$, the largest coefficient $`c_1`$ guaranteeing length at least $`c_2`$ for every row size is $`(2-c_2)/\pi`$.** The same answer holds if the guarantee is required only for all sufficiently large rows. The boundary coefficient works in both cases. The Chebyshev roots proposed by Erdős give a strictly larger limiting length at every level $`0<c_1<2/\pi`$.

Take any $`n`$ distinct nodes $`X`$ in $`[-1,1]`$. Let $`L_X`$ be the sum of the absolute values of their Lagrange cardinal polynomials of degree at most $`n-1`$. The question follows the first (3) on p. 492 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=8>. The inequality at a point is strict. Length is ordinary Lebesgue measure and logs are natural.

## A counterexample

Set $`c_1=2/(\pi\sqrt3)`$. For the zeros of $`T_n`$, the length where $`L_X(x)>c_1\log n`$ tends to $`(4/\pi)\arccos(1/\sqrt3)>1`$. For the zeros of $`T_n-1/2`$ it tends to one. Other rows get down to $`2-2/\sqrt3`$ in the limit.

## Three quantifiers

* **As the row size grows**, for every fixed measurable $`E\subset[-1,1]`$ of positive length and every fixed $`c_1\ge0`$,

```math
\lim_{n\to\infty}\inf_{\#X=n}
\frac{|\{x\in E:L_X(x)>c_1\log n\}|}{|E|}
=\max\{1-\pi c_1/2,0\}.
```

* **For every sufficiently large row** the full-interval length is at least $`\max\{2-\pi c_1,0\}`$. It strictly exceeds this bound when $`0<c_1<2/\pi`$. This uses an additive improvement in the denominator of the small-value estimate. The limit by itself would leave the boundary coefficient undecided.
* **Over all positive sizes** the infimum on the full interval is also $`\max\{2-\pi c_1,0\}`$. The source gives no cutoff for (3). A separate argument in Section 9 proves that every finite row gives strictly more than the infimum when $`0<c_1\le2/\pi`$. This leaves the optimum at an individual size undetermined.

For example, at $`c_1=2/\pi`$ the infimum over sizes is zero. Yet (34) in the proof gives a length greater than $`(12\pi/25-11/10)/(\log n-11/20)`$ for every $`n\ge5`$.

The rows matching the limit have a rapidly varying amplitude in angular coordinates. The Lagrange sum averages its reciprocal while the polynomial at the evaluation point retains the local amplitude. The construction can depend on the level. It requires no nesting of successive rows.

## Sources and proof

Erdős and Vértesi credited G. Halász for help with their exceptional-set theorem. Vértesi obtained linear dependence on exceptional length up to an absolute factor. See <https://users.renyi.hu/~p_erdos/1981-18.pdf#page=2> and <https://real-j.mtak.hu/7437/1/MTA_ActaMathHung_40.pdf#page=28>. Qiyuan Gu's Corollary 3 already implies eventual uniform positivity at each subcritical level. We use his Cauchy transform setup and Bernstein–Szegő representation. See <https://hexagonmath.org/pdf/2612.00152v1#page=2>, <https://hexagonmath.org/pdf/2612.00152v1#page=4> and <https://hexagonmath.org/pdf/2612.00152v1#page=17>.

* Written proof, matching rows and bounds for every size, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-interpolation-length/PROOF.md>
* Sources, checks and limitations, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-interpolation-length/REVIEW.md>

OpenAI Codex developed the estimates and examples, wrote the proof and checked the arguments in separate passes. The written argument uses no finite enumeration.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lebesgue-all-orders) groups the statements from this paper. Each theorem awaits a proof. The shared Lean package does not cover these statements. External Lean proofs of all four statements are recorded below, for [the mission goal](#external-lean-proof-of-the-mission-goal) and for [the other three](#external-lean-proofs-of-mission-statements).

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Erdős’s question on superlevel lengths for Lagrange interpolation*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-interpolation-length>. Please cite Erdős for the question and the original authors for the earlier estimates and methods you use. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[Sharp superlevel lengths for Lagrange interpolation](../../integrations/prove2me/missions/erdos-lebesgue-all-orders/goal.lean) · [Lean proof](../../integrations/mission-proofs/exact_uniform_length.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the answer at the top of the page for all row sizes. For $`c_1\ge0`$ and $`0\lt c_2\le2`$, every row of every size $`n\ge1`$ has $`L_X(x)>c_1\log n`$ on a set of length at least $`c_2`$ if and only if $`c_1\le(2-c_2)/\pi`$. This is equivalent to formula (25) in Theorem 4 of the [written proof](PROOF.md). The bound (24) in the same theorem, the refinements (32)–(34) after it and the strict inequality at every single size are not part of this statement or of the three below. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proofs of mission statements

[The sharp limiting length on the full interval](../../integrations/prove2me/missions/erdos-lebesgue-all-orders/erdos-lebesgue-sharp-length.lean) · [Lean proof](../../integrations/mission-proofs/sharp_asymptotic_length.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is Theorem 1 of the written proof for $`E=[-1,1]`$. For every fixed $`c_1\ge0`$, the infimum over rows of size $`n`$ of the length where $`L_X(x)>c_1\log n`$ tends to $`\max\{2-\pi c_1,0\}`$. Together with the mission goal above, it gives the same largest coefficient when the guarantee is required only for all sufficiently large rows. Other measurable sets $`E`$ and one sequence of matching rows for all of them are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

[An additive improvement in the denominator for large rows](../../integrations/prove2me/missions/erdos-lebesgue-all-orders/erdos-lebesgue-eventual-bound.lean) · [Lean proof](../../integrations/mission-proofs/uniform_eventual_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is Theorem 2 of the written proof without its explicit constants. Let $`\gamma`$ be Euler's constant. For every $`d`$ with $`0\lt d\lt\gamma-1/2`$ there is an $`N`$ such that, for every row of size $`n\ge N`$ and every $`u>0`$, the length where $`L_X(x)>u`$ is at least $`2-\pi u/(\log n+d)`$. At $`u=c_1\log n`$ with $`0\lt c_1\lt2/\pi`$ this is strictly more than $`2-\pi c_1`$. The cutoff $`10^{500}`$ and the explicit denominator $`D_N`$ are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

[A shifted Chebyshev level improves on the roots](../../integrations/prove2me/missions/erdos-lebesgue-all-orders/erdos-lebesgue-chebyshev.lean) · [Lean proof](../../integrations/mission-proofs/chebyshev_not_extremal.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This compares two rows for $`0\lt c_1\lt2/\pi`$, with $`t=\pi c_1/2`$ and $`a=(1-t^2)/(1+t^2)`$. For the zeros of $`T_n`$, the length where $`L_X(x)>c_1\log n`$ is at least $`(4/\pi)\arccos t`$ for every $`n\ge1`$ and tends to that value. For the zeros of $`T_n-a`$ it tends to $`(4/\pi)\arcsin\sqrt a`$, which is strictly smaller. At $`c_1=2/(\pi\sqrt3)`$ these are the two limits in the counterexample above. The endpoints $`t=0,1`$ and the inequality $`F(t)\ge t`$ in Theorem 3 of the written proof are not part of the statement, though the inequality follows from the mission goal above. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
