# The real van der Waerden radius under an entry bound

**Lean status:** partial. [Lean checks the Hall obstruction](FORMALIZATION.md), which gives a strict upper bound on the radius. The entry-bounded lower bound remains a written proof.

**Later comparison.** [Lluis Eriksson’s 19 December manuscript](https://airr.science/papers/ARR-2026-4DTK2N1YEA86B810/ARR-2026-4DTK2N1YEA86B810-v1.pdf#page=1) reports $`b(n)>21/50`$ in every dimension and a limiting radius of at least $`109/200`$ without an entry bound. The theorem below reaches radius one subject to an entry bound. The unrestricted limit of one would require more.

**Partial theorem for Sinkhorn's problem.** Let $`J`$ have all entries $`1/n`$. For real $`n`$ by $`n`$ matrices $`A=J+X`$ with every row and column sum one, put $`r=\|X\|_F`$. The entries of $`A`$ may have either sign.

There is a constant $`a\gt0`$, independent of the order, such that if $`r\le1`$ and every entry of $`X`$ has absolute value at most $`a`$, then
```math
 \frac{\mathop{\mathrm{per}}(A)}{n!/n^n}\ge 1+\frac{r^2}{400}.
```
The rows and columns may have arbitrary norms compatible with these assumptions. There is no restriction on the rank or on the gap between the largest singular value of $`X`$ and one.

The radius one here is asymptotically sharp. For any fixed positive entry bound at most $`a`$, take the largest Frobenius radius guaranteeing the van der Waerden lower bound within that class. The radius tends to one. For the upper bound the [Hall construction](hall-bound.md) has zero permanent at distance $`H_n=1+O(1/n)`$. Its two row groups and two column groups have sizes asymptotic to $`n/2`$. Every entry is $`O(1/n)`$, so every row and column of its perturbation has norm $`O(n^{-1/2})`$. Thus the example lies in the class for all sufficiently large orders.

[Sinkhorn's problem](https://yair-lavi.com/mincs-list/problem-13/index.html) asks for the unrestricted radius in each order. [Yair Lavi, Conjecture 1.3](https://hexagonmath.org/pdf/2612.00614v1#page=2) asks whether the unrestricted radii tend to one. Both remain open in general. In the finite criterion for the latter, a counterexample must contain an entry of magnitude greater than $`a`$ in the perturbation.

## Proof and supporting results

* The [entry theorem](limit/entries.md) treats large rows and large columns together. A determinant and one joint Gaussian product give the asymptotics away from the spectral endpoint. If the operator norm tends to one, small entries force either the rows or the columns to be diffuse along subsequences.
* The [one-sided proof](limit/one-side.md) gives the stronger lower limit $`1/200`$ for the excess divided by $`r^2`$ when the maximum row norm tends to zero. It also applies to the sum of subpermanents in Lavi's Theorem 6.1.
* A [Gaussian product inequality](limit/phase.md) gives the lower bound for every positive semidefinite covariance of trace at most one. The [rational certificate](limit/one_side.py) verifies the integral inequalities. This is the computer-assisted part of the proof.
* The [uniform coefficient bound](hilbert_schmidt_limit.md#uniform-coefficient-estimate) controls the tails with a fixed operator gap. A [perturbation estimate](limit/README.md) using [Gaussian integration](limit/gaussian.md) and [rank-one monotonicity](signed_rank_two_unit_ball.md) handles a singular value tending to one.
* A separate [matching formulation](limit/matching.md) gives the sharp lower bound for nonpositive edge weights. Its signed example shows why general radial monotonicity fails even within the ball.

## Provenance and checks

[Research package](https://github.com/1337isnot1337/solved-conjectures/tree/f651791c605b06e18a721f4a10b186450adb8cca/research/minc/real-radius) · [Source and verification record](limit/audit.md) · [Issue 141](https://github.com/1337isnot1337/solved-conjectures/issues/141) · [Reproduction](../../docs/verification.md#the-real-van-der-waerden-radius-under-an-entry-bound)

The entry theorem, the one-sided theorem, the Gaussian inequality, the endpoint estimate and the matching reduction are from 12 December 2026. They build on the earlier rank-one, Hall and coefficient arguments in this repository. The [two-value argument](https://github.com/1337isnot1337/solved-conjectures/blob/d574b61d678ee87399ef10fd6bfb94bb1adb0aa1/research/minc/real-radius/rank_one_envelope.md) and the classical results it uses are credited in the proofs. There has been no independent review, external refereeing or Lean verification of this package.

## Citation

If you use these results, please credit Sinkhorn and Lavi for the questions and cite [Cinna Davis’s site](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/real-van-der-waerden-radius/limit/entries.md), [Gaussian argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/real-van-der-waerden-radius/limit/phase.md) or source record you use. Where author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).
