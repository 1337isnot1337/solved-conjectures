# Arista–Rivero's uniqueness conjecture

**Proposed proof in full.** Let $U$ be the renewal measure of a
real Lévy process $X$ with independent exponential killing, or drifting
to minus infinity in the absence of killing. If two probability
densities on the positive half-line solve
```math
 \int_t^\infty k(s)\,ds=\int_{\mathbb R} k(te^{-y})\,U(dy)
 \quad\text{for almost every }t>0,
```
then they agree almost everywhere. This answers the question
[after Theorem 3 in v1](https://arxiv.org/pdf/1510.01809v1#page=8)
and [in the introduction to v2](https://arxiv.org/pdf/1510.01809v2#page=3).

The [proof](proof.md) identifies the whole law without a moment
hypothesis. Laplace testing turns the renewal equation into one for
a potential. Weighting by survival under a second killing rate then
cancels that potential. The resulting transform is exactly that of
```math
 I=\int_0^\zeta e^{X_s}\,ds ,
```
where $\zeta$ is the lifetime. The measure version also covers a
deterministic integral. A uniform error $\varepsilon$ in the density
equation yields at most $`2\varepsilon`$ error in the Laplace transform.

[Source comparison and proof checks](audit.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1894)

This is an analytic proof. No independent review or external refereeing
is claimed.

**Lean status:** full. [`AristaRiveroUniqueness.lean`](../../lean/Conjectures/AristaRiveroUniqueness.lean) proves the theorem and the stability estimate with no assumed theorem. See the [formalization scope](FORMALIZATION.md).
