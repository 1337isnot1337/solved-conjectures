# G1 — Prove2MeErdos450DivisorWindows.uniform_density_and_log_threshold

The theorem asserts both of the following statements. Function and predicate names refer to the imported namespace Prove2MeErdos450DivisorWindows. Natural numbers include zero.

## Uniform density bounds

There exist real constants c, C and H₀ with c > 0, C > 0 and H₀ > exp(1). For every pair of positive natural numbers n and y, put h = windowScale(n, y). Whenever h ≥ H₀, all of the following hold simultaneously.

* c times densityOrder(h) is at most openDensity(n, 0, y).
* openDensity(n, 0, y) is at most worstDensity(n, y).
* worstDensity(n, y) is at most C times densityOrder(h).
* For every real x ≥ 0, halfOpenDensity(n, x, y) is at most C times densityOrder(h).

The same constants work for every eligible n, y and x. The lower bound concerns the open interval starting at zero. The last bound includes every nonnegative real starting point, including nonintegers.

## Logarithm of the threshold ratio

There exist real constants a, b and ε₀ with a > 0, b > 0 and 0 < ε₀ < 1. For every real ε satisfying 0 < ε ≤ ε₀, there exists a positive natural number N such that for every natural number n ≥ N there exists a natural number Y satisfying all three conditions below.

* IsWindowThreshold(n, ε, Y) holds.
* a times logThresholdOrder(ε) is at most log(Y/n).
* log(Y/n) is at most b times logThresholdOrder(ε).

Here log is the natural logarithm of the real quotient obtained by converting both Y and n to real numbers before division. N may depend on ε. The same Y must meet the threshold predicate and both inequalities for the given ε and n. The constants a, b and ε₀ are fixed before ε is chosen. This second assertion has its own hypotheses and does not require the scale condition of the first.
