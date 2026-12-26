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
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lebesgue-all-orders) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Erdős’s question on superlevel lengths for Lagrange interpolation*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-interpolation-length>. Please cite Erdős for the question and the original authors for the earlier estimates and methods you use. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
