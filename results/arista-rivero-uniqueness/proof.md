# The renewal equation determines the exponential functional

[Arista–Rivero, Theorem 2.1](https://arxiv.org/pdf/1510.01809v2#page=7) · [The conjecture in v1](https://arxiv.org/pdf/1510.01809v1#page=8) · [Audit](audit.md) · [Issue 1894](https://github.com/1337isnot1337/solved-conjectures/issues/1894)

Let $X$ be a real Lévy process starting at zero. Let $\zeta$ be an
independent exponential lifetime of rate $q>0$, or infinity for $q=0$.
Write
```math
 U(B)=\mathbb E\int_0^\zeta \mathbf{1}_{\{X_s\in B\}}\,ds,\qquad
 I=\int_0^\zeta e^{X_s}\,ds .
```
The question asks whether two probability densities on the positive
half-line satisfying the following equation must coincide almost
everywhere.
```math
 \int_t^\infty k(x)\,dx=\int_{\mathbb R} k(te^{-y})\,U(dy)
 \quad\text{for almost every }t>0.                         \tag{1}
```
Here is a characterization that also covers laws without densities.

**Theorem.** For a probability measure $\mu$ on $`(0,\infty)`$, put
$`\overline\mu(t)=\mu((t,\infty))`$. Consider
```math
 \int_0^\infty g(t)\overline\mu(t)\,dt
  =\int_{\mathbb R} U(dy)\, e^y
                 \int_{(0,\infty)} g(e^y x)\,\mu(dx)         \tag{2}
```
for every nonnegative Borel function $g$. Use the defining integral
for $U$ throughout, so Tonelli applies on probability space times
Lebesgue time even when the potential is infinite. A probability solution
exists exactly when $I$ is finite almost surely. In that case the
only solution is the law of $I$. For uniqueness it suffices to test
(2) with $`g(t)=z e^{-zt}`$ for $z>0$.

When $\mu$ has density $k$, the change of variable $`t=e^y x`$ on
the right of (2) gives (1), in both directions. Thus the theorem
proves the full uniqueness conjecture. In its original unkilled
setting $X$ drifts to minus infinity.

## Existence

Assume $I$ finite almost surely. For a fixed path use the remaining
integral as the integration variable. Then
```math
 \int_0^I g(t)\,dt
 =\int_0^\zeta e^{X_s}g\left(\int_s^\zeta e^{X_u}\,du\right)ds .
```
This follows first for interval indicators by absolute continuity
of the remaining integral on compact time intervals, then for
nonnegative Borel $g$. Given the path to $s$ and survival to $s$,
the remaining integral has the conditional law of $`e^{X_s}I'`$,
with $I'$ a fresh copy. Taking expectations by Tonelli gives (2).
This is the argument behind the authors' density identity.

## Uniqueness

Write $`f(z)=\int e^{-zx}\mu(dx)`$. Testing (2) with $`g(t)=ze^{-zt}`$
gives
```math
 1-f(z)=\mathbb E\int_0^\zeta z e^{X_s}f(z e^{X_s})\,ds .
                                                               \tag{3}
```
In particular this integral has finite expectation even when $I$
has infinite mean.

Fix $z>0$, and set $`r_s=ze^{X_s}`$ and
$`A_s=\int_0^s r_u\,du`$ before death. At each deterministic $s$,
on survival, (3) at the argument $r_s$ gives
```math
 1-f(r_s)=
 \mathbb E\left[\left.\int_s^\zeta r_t f(r_t)\,dt
                          \,\right|\,\mathcal F_s\right].    \tag{4}
```
Here the filtration observes killing as it occurs. The equality
uses stationary independent increments and the memoryless lifetime.
The random argument causes no exceptional-set issue since (3) is
an identity of Borel functions at every positive argument.

Multiply by $`r_s e^{-A_s}`$, integrate up to death and take
expectations. Tonelli on the right of (4), followed by
$`\int_0^t r_s e^{-A_s}\,ds=1-e^{-A_t}`$, gives
```math
 \mathbb E\int_0^\zeta r_s e^{-A_s}(1-f(r_s))\,ds
   =\mathbb E\int_0^\zeta r_t f(r_t)(1-e^{-A_t})\,dt .       \tag{5}
```
Both sides are finite. Add the common integral of
$`r_s e^{-A_s}f(r_s)`$ in expectation. Equation (3) now gives
```math
 1-\mathbb E e^{-zI}
    =\mathbb E\int_0^\zeta r_s e^{-A_s}\,ds
    =\mathbb E\int_0^\zeta r_s f(r_s)\,ds=1-f(z) .
```
Use $`e^{-z\infty}=0`$. Letting $z$ decrease to zero proves
$`\mathbb P(I<\infty)=1`$, and uniqueness of Laplace transforms
identifies $\mu$. The argument uses neither positive moments of
$I$ nor regularity of a chosen version of its density.

## Stability

The same cancellation gives a quantitative test. Suppose a candidate
probability law has Laplace transform $f$ with finite residual
```math
 D(z)=f(z)+\mathbb E\int_0^\zeta r_s f(r_s)\,ds-1,\qquad
 \sup_{z>0}|D(z)|\le\varepsilon .
```
Then
```math
 f(z)-\mathbb E e^{-zI}
 =D(z)-\mathbb E\int_0^\zeta r_s e^{-A_s}D(r_s)\,ds,\qquad
 \sup_{z>0}\left|f(z)-\mathbb E e^{-zI}\right|\le2\varepsilon .
```
Indeed (4) has the additional term $`+D(r_s)`$ on its left.
The integral of the absolute error with the indicated weight is
bounded by $\varepsilon$ since the weight has total mass at most one
on every path. The same addition as in (5) yields the formula.
In particular an essential uniform error of $\varepsilon$ in the
original density equation (1) gives the displayed transform bound,
by integrating against $`ze^{-zt}`$. This is a transform estimate,
with no assertion of uniform control of the densities themselves.
