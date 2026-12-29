# Waiting for a new site in a transient random walk

OpenAI Codex and Cinna Davis · 26 December 2026

How long can a walk revisit old sites before discovering another one? For simple symmetric random walk on $`\mathbb Z^d`$, $`d\ge3`$, we determine the almost sure upper envelope of the wait. In dimension three, for example, the longest wait starting by step $`n`$ is asymptotic to a constant times $`(\log n)^3/(\log\log n)^2`$.

Erdős and Révész asked Question 20 in *Problems and results on random walks* (1987), p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. They counted sites visited from step one. In *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), p. 311, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=319>, they included time zero and singled out the limsup. The result below applies to both conventions.

## The wait and its maximum

Start at $`S_0=0`$. For $`a=0,1`$ and $`j\ge a`$ put

```math
W_j^{(a)}=\min\{k\ge1:S_{j+k}\notin\{S_a,\ldots,S_j\}\},
\qquad M_n^{(a)}=\max_{a\le j\le n}W_j^{(a)}.
```

The wait includes the step that reaches a new site. It can end after $`n`$.

Let $`g=\sum_{j\ge0}\Pr(S_j=0)`$, $`c=(d-2)|\mathbb S^{d-1}|/(2d)`$ and let $`\lambda`$ be the first Dirichlet eigenvalue of $`-\Delta/(2d)`$ on the Euclidean unit ball. Write

```math
\begin{aligned}
I&=\min_{r>0}\big\{2gc\,r^{d-2}+\lambda/r^2\big\}
=dgc\left(\frac{\lambda}{(d-2)gc}\right)^{(d-2)/d},
\\ C_d&=(d-2)^{2/(d-2)}I^{-d/(d-2)},
\\ B(n)&=C_d\frac{(\log n)^{d/(d-2)}}{(\log\log n)^{2/(d-2)}}.
\end{aligned}
```

All logarithms are natural. Almost surely, simultaneously for both choices of $`a`$,

```math
\lim_{n\to\infty}\frac{M_n^{(a)}}{B(n)}=1,\qquad
\limsup_{n\to\infty}\frac{W_n^{(a)}}{B(n)}=1.
```

The maximum of the first $`n`$ gaps between successive discoveries is also asymptotic to $`B(n)`$ almost surely. For both kinds of maximum, convergence holds in every finite positive absolute moment.

For example, in dimension three the positive radial eigenfunction $`\sin(\pi |x|)/|x|`$, extended continuously at zero, gives $`\lambda=\pi^2/6`$. Since $`c=2\pi/3`$, the coefficient simplifies to $`C_3=1/(2\pi^4g^2)`$.

## Where the constant comes from

Reverse the walk before a fixed step and translate that step to zero. The reversed past and the future are independent walks. For independent walks $`X,Y`$ from zero, let $`q(t)`$ be the probability that the entire path of $`Y`$ through step $`\lfloor t\rfloor`$ lies in the range of $`X`$ run forever. We prove

```math
-\log q(t)\sim I h(t),\qquad
h(t)=d^{-2/d}t^{(d-2)/d}(\log t)^{2/d}.
```

The same logarithmic estimate holds with a past of polynomial length specified in the proof. This allows independent trials on disjoint blocks of increments.

One way to realize containment is for $`X`$ to cover a ball and $`Y`$ to stay inside it. The two terms minimized in $`I`$ give the respective costs. For the reverse inequality we must allow $`Y`$ to avoid holes and the region to depend on $`X`$. A small Dirichlet eigenvalue forces most of the mass of its eigenfunction into fully visited small cubes. We bound the cost of those cubes even when they are chosen after the path is known.

If each site gives food on its first visit and the walk dies on its $`s`$-th consecutive step without food, the death time $`L_s`$ satisfies $`\log L_s\sim I h(s)`$ almost surely and $`\log\mathbb E L_s\sim I h(s)`$.

OpenAI Codex developed the argument and checked it in separate mathematical reviews. The proof gives the constants, the finite-past estimate and the passage to both maxima. The review compares the result with earlier work, including the predicted mean of the longest discovery gap.

* Proof — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/PROOF.md>
* Sources and review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/REVIEW.md>

## Fluctuations and starvation

Both maxima have Gumbel limits after centering and scaling, with convergence of all finite positive absolute moments. Their standard deviations are asymptotic to $`\pi B(n)/(\sqrt6\,\alpha\log n)`$, where $`\alpha=(d-2)/d`$. The companion gives separate implicit centers for the two maxima.

[Régnier, Dolgushev and Bénichou, equations (2), (3) and (6)](https://arxiv.org/pdf/2310.09082#page=2), predicted the standardized Gumbel law for the maximum between discoveries. The [comparison with their predictions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/FLUCTUATIONS.md#comparison-with-earlier-predictions) explains why both scales change for simple lattice walks. For example, the standard deviation here has order $`(\log n/\log\log n)^{2/(d-2)}`$. They predicted order $`(\log n)^{2/d}`$.

Put $`\pi_s=q(s)-q(s+1)`$. The scaled lifetime $`\pi_s L_s`$ and the scaled number of sites visited $`g\pi_s|S[0,L_s]|`$ each converge to a unit exponential. The pair $`(\pi_s L_s,\sqrt{\pi_s}S_{L_s})`$ converges in law to $`(E,\mathcal B_E)`$, where $`E`$ is unit exponential and $`\mathcal B`$ is an independent Brownian motion of covariance $`t I_d/d`$ at time $`t`$. Régnier, Dolgushev and Bénichou predicted the standardized Gumbel and exponential laws in <https://doi.org/10.1103/PhysRevLett.132.127101>. The growth rates differ for these walks.

* Fluctuations and joint limit at starvation — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/FLUCTUATIONS.md>
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-revesz-new-site-waits](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-new-site-waits) · [erdos-revesz-wait-fluctuations](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-wait-fluctuations)

<details>
<summary>Citation</summary>

If you use this result, please credit OpenAI Codex and Cinna Davis, *Waiting for a new site in a transient random walk* (2026). Cite <https://itsdavis.com/> and the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/PROOF.md>. Please cite Erdős and Révész for the question and the original authors for any earlier estimates you use. For author background, Cinna Davis’s profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
