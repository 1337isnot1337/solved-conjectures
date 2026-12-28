# Crossings of the origin in the one-sided Erdős–Ney interval model

OpenAI Codex and Cinna Davis · 26 December 2026

Colour the unit intervals of the line black or white. At each step each white run can extend one place to the left with probability $`p`$, each black run with probability $`q`$, where $`0\lt q\lt p\le1`$. The choices are independent and the moves simultaneous. How often does the interval $`[0,1)`$ change colour?

This is the one-sided case of Question 2′ of Erdős and Ney, *Some Problems on Random Intervals and Annihilating Particles* (1974), pp. 829–830, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=3>. Their Section 5 gives two sufficient bounds with different constants. We give a criterion for every deterministic colouring and every independent initial profile, and count the changes when they continue indefinitely.

## The critical density

Suppose site $`i\ge0`$ is initially white with probability $`u_i`$, independently over sites and independently of the moves. Put

```math
R=\frac pq,\qquad \rho=\frac{p-q}{p(1-q)},\qquad
a_*=\frac{1}{\rho\log R}.
```

For the exact profile $`u_i=a\log\log i/i`$ on the tail, with $`a>0`$, there are infinitely many changes almost surely for $`a\le a_*`$. For $`a>a_*`$ the origin eventually stays white. At equality the number $`C(t)`$ of changes through step $`t`$ satisfies

```math
C(t)\sim\frac{(\log\log t)^2}{\log R}\qquad\text{almost surely}.
```

Even when $`u_i\sim a_*\log\log i/i`$ the outcome can go either way. For

```math
u_i=\frac{a_*\log\log i+c\log\log\log i+O(1)}{i}
```

there are infinitely many changes exactly for $`c\le 2a_*`$, almost surely. All logarithms are natural.

## The general test

Set $`b_i=\rho u_i`$. Let $`T_a(k)`$ count the number of Bernoulli trials with success probability $`a`$ through success number $`k`$. Use independent trial sequences in the probability below. Form the increasing sum

```math
W(t)=\sum_{1\le i\le t}\sum_{j>i}
b_i b_j\left(\prod_{i\lt k\lt j}(1-b_k)\right)
\Pr\bigl(T_q(i+1)\lt T_p(j)\bigr).
```

- If $`W(t)\to\infty`$, then $`C(t)\sim2W(t)`$ almost surely.
- If $`W(t)`$ stays bounded, then almost surely the origin eventually stays black for $`\sum_i u_i\lt\infty`$ and white for $`\sum_i u_i=\infty`$.

Use zero-one probabilities for a prescribed colouring. For dependent colours independent of the updates, apply the zero-one test conditional on the actual starting configuration.

The product in the sum selects successive white seeds whose descendants survive. The probability compares the time the nearer seed leaves the origin with the time the farther seed arrives. A strict gap gives a black run and hence two changes. Actual descendants can meet and merge. Section 4 of the proof bounds the errors in the independent comparison even when the two expected times nearly agree.

For example, let $`p=1,q=1/2`$ and start with white only at powers of two. Every successor is exactly at the speed ratio $`j/i=2`$. The probability in the sum tends to one half, giving $`C(t)\sim\log_2 t`$ almost surely.

## Sources and proof status

The proof uses the early growth argument of Erdős and Ney, the asymmetric compact percolation description of Essam and Tanlakishani, and a finite-set extinction argument adapted from Sun, Swart and Yu. The review explains the earlier special cases and the fixed-gap analogue of Asmussen, Ivanovs and Nielsen.

OpenAI Codex developed the comparison with independent waiting times and wrote the proof. Separate OpenAI Codex readings checked the underlying mathematics and prior work. This is a written proof without Lean verification or external refereeing. It concerns one-sided interval crossings. Section 5 gives the precise comparison with distinct arrivals of the corresponding alternating boundaries. The finite total's distribution and other particle models are outside the result.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-ney-random-intervals) is a statement with a proof placeholder. The result has a written proof only. The shared Lean package does not cover this result. An [external Lean proof](#external-lean-proof-of-the-mission-goal) of the general test and of the threshold for the critical profile is recorded below.

<details>
<summary>Citation</summary>

If you use the crossing criterion, count or critical profile, please cite OpenAI Codex and Cinna Davis, *Crossings of the origin in the one-sided Erdős–Ney interval model* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Ney for the question and original bounds, and cite the earlier results used in your argument as identified in the proof. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[The crossing criterion and count for the one-sided Erdős–Ney process](../../integrations/prove2me/missions/erdos-ney-random-intervals/goal.lean) · [Lean proof](../../integrations/mission-proofs/crossings_at_zero.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the general test above for all probabilities $`u_i`$, zero and one included. Almost surely $`C(t)\to\infty`$ exactly when $`W(t)\to\infty`$, and then $`C(t)\sim2W(t)`$. Otherwise the origin is eventually white if $`\sum_iu_i=\infty`$ and eventually black if not. For $`u_i=(a\log\log i+c\log\log\log i+O(1))/i`$ with $`a>0`$, $`W(t)\to\infty`$ exactly when $`a\lt a_*`$, or $`a=a_*`$ and $`c\le2a_*`$. The asymptotic $`(\log\log t)^2/\log R`$, the criterion (2) in the [written proof](PROOF.md) for $`u_i=O(\log\log i/i)`$, dependent initial colours, the example with powers of two and the comparison with boundary arrivals are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
