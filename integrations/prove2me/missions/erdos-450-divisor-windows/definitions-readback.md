# D1 — Definitions in Prove2MeErdos450DivisorWindows

The natural numbers include zero. Counts are counts of distinct natural numbers, regardless of how many divisors witness membership. The interval conditions below make both counted sets finite. Natural numbers in real expressions are embedded in the reals, including counts before division. Every real quotient with denominator zero equals zero.

1. **Marked**. For any natural numbers n and m, m is marked at n exactly when there exists a natural number d strictly greater than n and strictly less than 2n that divides m. Divisibility means that m = d k for some natural number k. There is no separate positivity condition on m.

2. **openDensity**. For any natural numbers n, x and y, count the natural numbers m marked at n that satisfy x < m < x + y. Divide this count by y in the reals. Both endpoints are excluded. The denominator is the full length y, even when the interval contains fewer than y natural numbers. At y = 0 the value is zero.

3. **halfOpenDensity**. For any natural numbers n and y and any real x, including negative x, count the natural numbers m marked at n whose real values satisfy x < m ≤ x + y. Divide the count by y in the reals. The right endpoint is included and the left endpoint is excluded. The count still ranges only over natural numbers. At y = 0 the value is zero.

4. **worstDensity**. For any natural numbers n and y, take the real supremum of openDensity(n, x, y) over all natural numbers x, including zero. This is the least real upper bound of those values. The range is nonempty and bounded, and for y = 0 its supremum is zero.

5. **IsWindowThreshold**. For any natural number n, real ε and natural number Y, the predicate holds exactly when all three conditions hold.
   * Y is positive.
   * For every natural number y with y ≥ Y, worstDensity(n, y) ≤ ε.
   * For every positive natural number t, if worstDensity(n, y) ≤ ε for every natural number y ≥ t, then Y ≤ t.

   Thus Y must itself be the least qualifying positive length. If none qualifies, no Y satisfies the predicate. There is no restriction on ε in the definition.

6. **windowScale**. For any natural numbers n and y, take the smaller of the real numbers n and y/n. The quotient is real even for nonmultiples, and the result is zero when n = 0 or y = 0.

For the next three definitions, log is the real natural logarithm, extended by log(0) = 0 and log(u) = log(|u|) for u < 0. Powers denote real exponentiation. For positive base u and real exponent v, this means exp(v log(u)). For zero base the value is 1 at exponent zero and 0 at every other exponent. For negative base u the value is exp(v log(|u|)) cos(πv). These conventions apply at every nesting level.

7. **fordDelta**. The fixed real constant δ is
   `1 − (1 + log(log(2))) / log(2)`.

8. **densityOrder**. For every real h, the value is the reciprocal of the product of log(h) raised to δ and log(log(h)) raised to the real exponent 3/2,
   `1 / ((log(h))^δ · (log(log(h)))^(3/2))`.

9. **logThresholdOrder**. For every real ε, the value is the product
   `ε^(−1/δ) · (log(1/ε))^(−3/(2δ))`.

Neither of the last two functions imposes a domain restriction on its argument.
