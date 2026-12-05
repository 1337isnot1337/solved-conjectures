# Erdős #124: improve the reserve dimension bound strictly below log_3 2

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Strengthens eb1a71c for the canonical critical triple. The claim is about disjoint reserves, not the conjecture's full unsigned powers.

There is a universal ε>0 such that any reserve B from {3,4,7} whose complement has syndetic subset sums has, for every fixed positive cutoff,

    sup_x |P(B) ∩ [x,x+L]| ≪_B (1+L)^(log 2/log 3 − ε).

The start of the estimates depends on the complement gap bound and cutoff, but the exponent does not.

## A syndetic set of individually forbidden ternary deletions

At y=3^k let u,v be the first quaternary and septenary powers above y, in units of y. Use the chart 2.30<u<2.45 and 1.78<v<1.86. It contains the exact orbit point k=3, where u=64/27 and v=49/27. The chart is open relative to the compact orbit subgroup of (k log_4 3,k log_7 3); no assertion of full two-dimensional density is needed.

At x=vy after deleting just y, the normalized margin from the undeleted next-power formula is

    F(x)/y - 1 = 1/2 + u/3 - 5v/6 < -1/6.

Indeed at this cut the next ternary, quaternary and septenary powers are 3y,uy,vy. Additional deletions or the positive exponent cutoff can only lower the prefix total. Thus deleting such an isolated y necessarily creates a gap of length at least y/6−1 in the retained sums.

Returns to a nonempty relatively open set of the orbit closure are syndetic in exponent k: translates by negative forward orbit times of that open set cover the compact subgroup, and a finite subcover gives a fixed upper return gap. Hence some integer K, depending only on this chart, has the property that every consecutive K ternary exponents contain a forbidden exponent. Once y is large relative to the retained gap bound, that label cannot be in B. In particular no high tail of B contains K consecutive ternary powers.

## Forced improvement in multiplicative growth

By f80664c, all adjacent high reserve labels have ratio ≥3, including mixed and single-ray pairs. Set M=K+3 and choose δ>0 so small that (3+δ)^d<3^d+1 for every integer 1≤d≤M (for example δ=1/(4M3^M)). Suppose M consecutive high reserve labels formed a chain in which all adjacent ratios were ≤3+δ. If two labels in it were from the same ray at positions d steps apart, their ratio would be an integer base power in [3^d,3^d+1), hence exactly 3^d. This is impossible on the quaternary and septenary rays, so there are at most two nonternary labels in the chain. For ternary endpoints separated by d steps the ratio must likewise equal 3^d, so every intervening ratio must be exactly 3 and all those labels are consecutive powers of 3. As there are at least M−2>K ternary labels, this contradicts the forbidden exponent bound.

Therefore each block of M−1 adjacent edges includes a ratio exceeding 3+δ. The k-step growth is at least 3^k (1+δ/3)^floor(k/(M−1)), giving an effective base

    B_* = 3 (1+δ/3)^(1/(M−1)) >3

up to a fixed multiplicative constant (the argument proves existence of K; no optimized value supplied). The largest-differing-label separation and interval counting from eb1a71c now use O(log_(B_*) L) available labels below twice the interval length. This gives exponent log 2/log B_* strictly below log 2/log 3. Finitely many initial reserve labels only multiply the constant.

Exact diagnostics: 144 rational chart points checked the prefix gap and 168 exact integer-power checks verified the explicit small δ inequality over representative block lengths. This quantitative bound still does not resolve the full positive-cutoff conjecture.
