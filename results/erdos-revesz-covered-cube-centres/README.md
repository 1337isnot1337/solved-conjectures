# Where is the largest cube covered by a transient random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

A simple symmetric random walk starts at zero in $`\mathbb Z^d`$, with $`d\ge3`$. Among all coordinate cubes $`z+[-r,r]^d`$ with integer centre and integer radius whose lattice points the walk visits at times $`1,\ldots,n`$, take those of largest radius. Write $`\mathcal C_n`$ for their centres.

**Every maximising centre escapes at distance $`n^{1/2+o(1)}`$ almost surely.** The error in the exponent is uniform over all ties. At scale $`\sqrt n`$ the distance can fluctuate much more. Almost surely, for every $`v\in\mathbb R^d`$, there are record times $`n_j`$ along which

```math
\max_{z\in\mathcal C_{n_j}}\left|z/\sqrt{n_j}-v\right|\longrightarrow0.
```

The same times work for every way of choosing among the tied centres. They depend on the path and on $`v`$.

## Two ways of observing the walk

At a fixed time $`n`$, draw $`Z_n`$ uniformly from the distinct centres in $`\mathcal C_n`$. Let $`\sigma_n`$ be the first visit to any point of the chosen cube. For a uniform $`U`$ on $`[0,1]`$ and an independent standard Gaussian vector $`G_d`$,

```math
(\sigma_n/n,Z_n/\sqrt n)\ \Rightarrow\ (U,\sqrt{U/d}\,G_d).
```

The same law holds if we record when the walk finishes covering the chosen cube, or when it last visits the cube through time $`n`$. The mean squared distance divided by $`n`$ tends to $`1/2`$.

Now stop at $`\mathcal T_r`$, the first time the largest radius reaches or exceeds $`r`$. Any choice of maximising centre works here. The waiting time divided by its mean and the centre divided by $`\sqrt{\mathcal T_r}`$ converge jointly to independent limits, a mean-one exponential variable and $`G_d/\sqrt d`$.

## How much time does coverage take?

For a prescribed cube of radius $`r`$, Theorem A gives the logarithmic probability of coverage by time $`\alpha r^d\log r`$. The rate is infinite at speed $`r^{d-2}\log r`$ up to and including $`\alpha=2^{d+1}G(0)`$. The strict inequality case already follows by projection to the torus and Li, Shi and Xu, (0.6), <https://arxiv.org/pdf/2411.16398v3#page=2>.

Theorem B determines how much of the unrestricted radius a walk can cover in a window of $`\lfloor\beta b_n^d\log b_n\rfloor`$ steps, where $`b_n`$ is the unrestricted radius scale. In dimensions three and four the limiting fraction is below one for every finite multiplier. In dimensions at least five it reaches one at a finite threshold. Both the radius law and the escape exponent for every maximising centre hold almost surely for all positive multipliers at once. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/DEADLINE.md>.

## The question and earlier work

P. Erdős and P. Révész ask how fast the centre escapes in Question 17(b) of *Problems and Results on Random Walks* (1987), §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. We continue their convention for coordinate squares. The planar question is separate.

Their 1991 Theorem 1* gives the logarithmic radius exponent for balls and hence for cubes, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>. The unrestricted volume equivalent and logarithmic escape estimate here follow from earlier covering estimates. X. Li, J. Shi and Q. Xu stated the sharp single-cube cost at <https://arxiv.org/pdf/2411.16398v3#page=4>. The proof gives the deduction from Li and Shi's interlacement theorem at <https://arxiv.org/pdf/2611.14448v1#page=5> using Li's comparison method at <https://arxiv.org/pdf/2612.08989#page=3>.

## Proof and review

* The centre laws and their proofs are in Theorem C and §§2–7 of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/PROOF.md>.
* The review checks the tie rules and the record times, and gives a second route to the distributional laws using elementary estimates. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/REVIEW.md>
* A companion proof treats coverage by a prescribed deadline and the largest cube covered within a time window. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/DEADLINE.md>

OpenAI Codex developed the written arguments and checked them in separate review passes. There is no external referee report.
**Lean status:** none. The escape rate, record times and cost of covering by a deadline still rely on written proofs. A separate Lean proof gives the joint limit law at a fixed time for a uniformly selected centre. [Fixed-time law](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/README.md#external-lean-proof-of-a-mission-statement)

[erdos-revesz-cube-centres-records](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-cube-centres-records) · [erdos-revesz-cube-deadlines](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-cube-deadlines)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Where is the largest cube covered by a transient random walk?*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-revesz-covered-cube-centres>. Please credit Erdős and Révész for the question and cite the specific earlier probability estimates you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of a mission statement

[Joint first-hit and position law for a uniformly selected maximizing centre](../../integrations/prove2me/missions/erdos-revesz-cube-centres-records/erdos-revesz-cube-centres-uniform-law.lean) · [Lean proof](../../integrations/mission-proofs/joint_entry_and_uniform_centre_limit.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the displayed joint limit law of $`(\sigma_n/n,Z_n/\sqrt n)`$ in every dimension $`d\ge3`$, for $`Z_n`$ drawn uniformly from $`\mathcal C_n`$. It is not the statement on escape and record times at the top of the page. That statement, the same limit for the completion time and the last visit, the limit $`1/2`$ of the mean squared distance divided by $`n`$, the limits at $`\mathcal T_r`$, and Theorems A and B are not part of what is proved. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
