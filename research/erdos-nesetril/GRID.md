# A walk comparison for smaller even degrees

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate proof without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339

**Candidate theorem.** Every finite simple graph of maximum degree at most an even integer $`d\ge960`$ admits a strong edge coloring with at most $`5d^2/4`$ colors.

Use the notation and proofs of Transfers, Incidence and Balls.

* https://github.com/1337isnot1337/solved-conjectures/blob/3508394fb329a1843f95e5dcb8373efec55bc49e/research/erdos-nesetril/TRANSFERS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/9714657f3a70b2437da65c381880e0a1f283acdb/research/erdos-nesetril/INCIDENCE.md
* https://github.com/1337isnot1337/solved-conjectures/blob/d238b3ec978c6f2bdcb6179c498f57965b55cf9a/research/erdos-nesetril/BALLS.md

We use Jiawei Cheng and Runze Wang (CW), *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, https://arxiv.org/html/2612.29989v1, including Lemma 3.1, and Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, https://arxiv.org/html/2610.40691v1, Theorem 1.1. We give a fresh comparison grid of width $`1/500`$ and sharpen the endpoint factor in the conditioning estimate.

## 1. The new grid

In Transfers §§1–3 use $`n=960`$, $`a=2.4`$, $`\alpha=0.01625`$ and $`\lambda(u)=3.417+7.573u`$. Keep the update for $`m_j`$, initial value $`0.065d`$, stopping thresholds, and functions $`\beta,K,\rho`$. Replace $`A`$ by
```math
 A=4.21-0.794\beta-0.79(1.598\beta-10.42)_+ .
```
We prove the walk bounds of CW §2.2 for these parameters.

Write $`s=m_j/d`$ at time $`v=(j-1)/d`$ and use $`\delta=1/500`$. At the right endpoint of cell $`i`$, starting with cell zero, take the values $`A_i,K_i`$ of $`A,K`$. With $`z_{-1}=z_0=0.065`$ consider the increments
```math
 z_{i+1}-z_i=\gamma\delta
   \left[z_{i-1}(A_i+1.594z_{i-1})-0.00002\right]. \tag{1}
```
Throughout the grid calculations round $`A_i,K_i`$, the product $`1.594z_{i-1}`$, and the resulting increments down to multiples of $`10^{-10}`$. For $`\gamma=1`$ all increments through the first crossing of 100 are positive, and the crossing is at index 1771.

Linearly interpolate the actual $`s`$. Every step meeting the interior of cell $`i`$ begins no earlier than the previous cell, since $`1/d<\delta`$. Its initial value is at least $`z_{i-1}`$ by induction. The rate in (1) before rounding is increasing in that value wherever positive, $`A`$ is nonincreasing, and the additional control $`K\rho`$ is nonnegative. This yields monotonicity and the grid lower bound. After $`s`$ reaches 100 the update gives $`m_{j+1}\ge m_j+1.56m_j^2/D`$ through time $`3.8`$ since $`A\ge-2.6`$. As in CW, $`1/m_j`$ then decreases by more than $`0.37/D`$ per step until stopping. The inequality $`0.05d-2>d/37`$ suffices for the remaining time.

For nonempty conditioning we need the additional bound on the accumulated $`\rho`$. Before stopping, $`s<1.2`$ and $`A+K+1.594s<7.1`$. Thus $`\log(1+x)\ge0.996x`$ for the nonnegative relative increments $`x\le7.1/d`$. Interpolate $`\log s`$ linearly and take $`\gamma=0.996`$. The grid (1) now reaches $`1.2`$ at index 1411. In particular the actual walk stops by time $`2.9`$.

Suppose the cumulative control, obtained by integrating the step values of $`\rho`$, reaches $`0.57`$ before stopping. Delay this amount to the final interval of length $`0.57`$ ending at its first attainment, at unit intensity. Since $`0\le\rho\le1`$, the delayed cumulative amount is at most the original at every earlier time. The same holds after weighting by the nonnegative nonincreasing step function $`K_i`$, by integration by parts. Discard the fraction before the next grid point. There are at least 284 full cells left.

At this delayed start switch from (1) to the increments
```math
 z_{i+1}-z_i=\gamma\delta z_i
 (A_i+K_i+1.594 z_{i-1}-0.00031). \tag{2}
```
For clarity, at each grid point integrate the lower bound on the actual logarithmic rate over the full prefix. The starting values on the cells are at least $`z_{i-1}`$ by induction. The control contribution dominates its delayed sum on this prefix. In the remaining term use that $`A_i+1.594s-0.00002/s`$ increases with $`s`$. Before the switch the resulting bound dominates the logarithmic increment in (1) by $`\log(1+x)\le x`$ and $`z_{i-1}\le z_i`$. After the switch use $`0.00002/0.065<0.00031`$ and the same logarithm inequality for (2). Thus the logarithmic grid comparison is valid without ordering the actual controls. The verifier tests every start preceding the crossing in (1). The maximum number of cells to reach $`1.2`$ is 284. This contradiction proves the cumulative bound $`\sum_{i=2}^{j}\rho_{x_i}<0.57d`$ before the final step.

## 2. Exchange and conditioning

Use Transfers §§3–4 with $`\beta'=\beta-1`$. The endpoint tests give $`w_e\le q_e+\beta' q_e^2/d`$ and $`w_e\le1.014q_e`$. When $`K>0`$ we have $`a+v+1/d<5.53`$, giving $`w_e\le1.0125q_e`$, enough for the bound $`1.35u+0.12L_8`$ on the term multiplied by $`K`$. In the chord estimate use $`Q\le1-3.417/n+0.07L_8`$. For $`u\le0.79`$,
```math
 \lambda(u)-0.794\beta'-(1.598\beta'-1.25)u
 \ge4.21-0.794\beta+(10.42-1.598\beta)u
 \ge A+1.35Ku .
```
For $`u>0.79`$ use the bound $`2.028(0.46+1.54/62.4)<1-6/960`$.

As in Incidence use $`q_e\ge0.8`$ for the forward count and the subtraction of the free members of $`S`$. Thus (B) uses $`1.6m^2`$ in place of $`1.598m^2`$ and $`2.4m`$ in the additional small-set factor. Here $`-A(A+1.594s)\le0.006sd`$ since $`A\ge-2.6`$. Use $`m\ge62.4`$, $`w_e\le2.028`$, $`w(\mathcal B)\le4.056D`$, and replace $`71.5`$ by $`62.4`$ in $`g`$. Then $`g(c)\ge0.967`$ for $`c\ge2`$. The grouped charges and the coefficient $`0.08`$ for the excess in (B) are unchanged.

Set $`a_{\rm prob}=e^{-0.884d}`$. To bound the error in Transfers §5, take a walk $`x_1,\ldots,x_{k+1}`$ of $`k\ge1`$ transitions before or at stopping. Relative to simple random walk in $`Y`$ the product of $`q_{x_{i+1}}/D`$ has ratio
```math
 \frac{d_Y(x_1)q_{x_{k+1}}}{D}
 \prod_{i=2}^{k}\frac{d_Y(x_i)q_{x_i}}D
 \le 4\cdot4^{0.57d}.
```
Only the interior vertices need the cumulative bound. For nonempty conditioning we have $`k\le2.9d+1`$, and the logarithm of the accumulated ratio of $`w`$ to $`q`$ is at most
```math
 1.012\{0.8\cdot2.902(2.4+1.452)+1.2\cdot5.303\cdot0.572\}<13 .
```
By induction on the number of conditions each $`B_x`$ has expectation at most $`2(2D)^3a_{\rm prob}`$ since the radius-three ball has size at most $`(2D)^3`$. Summing over at most $`2.9d+2`$ depths, including depth zero, gives the error bound
```math
 1120d^9 e^{-0.884d+13}4^{0.57d}<0.02 .
```
Use this at $`d=960`$ and then monotonicity. With empty conditioning the error is zero.

Now $`4(0.065d+0.02)/(1-4.8/d)<0.2616d`$. Also $`t-1\ge1.2d-1.8>1.198d`$ by integrality. The factorial moment argument gives exponent coefficient at least $`1.198\log(1.198/0.2616)-1.198+0.2616>0.885`$. The checks $`4(2D)^4 e^{-0.884d}<1`$ and $`2 e^{-0.001d}<1`$ complete the induction and the exchange assertion.

## 3. Sampling and the local extension

For $`p\ge1.2495`$ the first case of Balls §1 already contradicts minimality. Its matching estimates and the subsequent local extension for even degrees use no ball-size assumption.

Otherwise apply Incidence §3 with $`\tau=\min(0.027b,0.022)`$. Keep the formula for $`H`$ with the new parameters. The auxiliary range becomes $`b\le\min(2.022-z,2.554-2z)`$. To bound the blue conflict term use the chord $`\psi(q)\le2(q-0.799)`$, giving
```math
 \mathbb E Q'\ge Q_0=\frac{1-H+2\cdot0.799z/n}{1+2/n}
```
since $`Q^{*'}\le(1+2/n)Q'-2\cdot0.799z/n`$. Thus use
```math
 z\mathbb E\nu'\ge
 \frac14\left(z(1.25-z)+(Q_0-0.8z)/1.6-0.35z/n\right).
```
Target $`2.420`$ instead of $`2.421`$ in Transfers §6, so the term from the pentagon bound is $`0.005\cdot0.133\xi`$. The upper bound is still piecewise convex in $`b`$ with the same two pieces, then at most cubic in $`z`$. The verifier checks all five rows, the preliminary estimates and the cancellation of the class excess. We obtain $`p>1.133`$ and $`\mathbb E(R'-2.420P')>0`$.

Use Transfers §7 with $`\ell\le1/960`$, $`\delta\le0.160`$ and lower bound $`0.420`$ on the part masses. The blue incidence bound becomes $`0.314+2.5\ell`$. The new bounds are
```math
 m_0<0.00042,\qquad E_U<0.0809,\qquad h<0.086,\qquad m<0.0063.
```
Keep the original quota. In the large opposite parts estimate use $`X(0.420-X)`$ and coefficient $`0.141+0.81X`$. In the remaining product test use $`0.417`$ in both factors in place of $`0.419`$. The cut costs and the initial bound $`L<0.143`$ still hold. Since the palette has mass $`1.25`$ exactly, CW (5.6) gives $`T+r+I+0.5m<L`$. In particular $`L>0`$. Use
```math
 F(L)=1.420-(0.0021+0.092\cdot0.086+L)/0.420,\qquad
 S_0\ge L F(L).
```
As $`LF(L)>0.0809`$ on $`[0.067,0.143]`$ by concavity and endpoints, we have $`L<0.067`$. But $`0.821F(0.067)>1`$ gives $`T\ge0.821S_0>L`$, the required contradiction.

## Numerical checks and scope

The accompanying Python verifier uses exact rational or integer arithmetic. On 25 December 2026 the grid indices were 1771 and 1411 with a maximum of 284 further cells in the delayed comparison. The largest sampling Bernstein coefficient was below $`-0.00006638`$. Floating-point conversion is only for display. The checks do not verify the combinatorial arguments or the preprints' original certificates. This even-degree improvement leaves smaller degrees unresolved in general.

OpenAI Codex derived these changes and prepared the note for Cinna Davis. If citing it, please credit the source papers separately and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
