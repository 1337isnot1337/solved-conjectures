# Checks on the counterexample for consecutive restricted sumsets

27 December 2026 UTC. The [main argument](https://github.com/1337isnot1337/solved-conjectures/blob/3d70d0629aa9c0f6f22c94faba9851d2b7caa084/research/griffiths-restricted-sums/PROOF.md) and [extension](https://github.com/1337isnot1337/solved-conjectures/blob/3d70d0629aa9c0f6f22c94faba9851d2b7caa084/research/griffiths-restricted-sums/RANGE.md) are written proofs. They use no search or numerical assumptions. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/3d70d0629aa9c0f6f22c94faba9851d2b7caa084/research/griffiths-restricted-sums/SCREEN.md) describes the scope of the prior-resolution search.

## Independent readings

* A separate Codex session checked the [printed question and equation (2)](https://math.colgate.edu/~integers/m55/m55.pdf#page=2), including the requirement that the summands be distinct. It recomputed the occupancy probabilities, deletion signs, maximum and central asymptotic. It also checked the toggle law, loss of at least one binary column pattern in lower rank, the Fourier tails on the exponentially long interval, the Gaussian constant, the integrated alternating bounds, convergence in $`\ell^1`$ and the Mellin integral. It found no gap.
* An independent Claude session read the same proof and recomputed the argument by hand. It checked in particular the estimates $`O_r(s^{q/2}(1-2^{-q})^s)`$ in rank $`q\lt r`$ and $`O_r(s^{r/2}e^{-2s^{1/3}})`$ for the atypical full-rank contribution. It verified $`\det Q=(r+1)/4^r`$, all three ranges in the characteristic-function estimate, the alternating remainder signs and the nonzero integral. It confirmed that $`k=n/2-1`$ satisfies the printed hypothesis and found no gap.
* The Codex reader separately checked the range extension with the main lemma as given. It verified the multinomial and conditional constants, location of the mode, parity, both deletion weights, uniform convergence as the central index grows, and that the conclusion allows a different set for each pair of parameters. No gap was found.

These were independent internal readings. There has been no journal review or Lean verification. The source readings did not amount to an exhaustive search for prior work.

## Versions

* [Main proof as read](https://github.com/1337isnot1337/solved-conjectures/blob/2c3663a599f91b5e544cd2c9285b801232ae911d/research/griffiths-restricted-sums/PROOF.md), SHA-256 `5074515457558a2c40b1390a8c840e6c22b8303207d732e598782cb3fc58bf01`.
* Range proof as read, SHA-256 `48dabab7ebc2711738c570070b0326fddd480c859a6670626e701910ae9cefc3`. The [published text of the extension](https://github.com/1337isnot1337/solved-conjectures/blob/3d70d0629aa9c0f6f22c94faba9851d2b7caa084/research/griffiths-restricted-sums/RANGE.md) has SHA-256 `2784a9655124e17ebb61f2bbbcbe78616728a9ce5e28c94d9b02058522216391`. The only edit replaced the destination of the opening link to the main proof by its full GitHub address.

## A check of the deletion signs

Take $`n=8`$ and $`L=1`$, so that every offset is one. Among the $`2^s`$ choices of singleton entries there are precisely $`s+1`$ different sums. On the middle layer the counts of subsets with zero, two and four singleton pairs are $`6,48,16`$. The numbers of distinct sums contributed by these three types are $`6,36,5`$. On the layer of three elements the corresponding counts of subsets with one and three singletons are $`24,32`$, contributing $`24,16`$ different sums. Thus
```math
 P_4-P_3=\frac{47}{70}-\frac{40}{56}=-\frac3{70}.
```
In the notation of (1), $`b_0=0`$, $`b_1=b_2=1/4`$ and $`b_3=3/16`$. The first two terms for $`s=0,2`$ vanish and the last gives $`-(16/70)(3/16)=-3/70`$, as required. This small case checks the identity. The counterexamples use growing offsets tuned to the drop in $`g_s`$.
