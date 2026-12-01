# Erdős–Graham–Ruzsa–Straus factorial divisibility conjecture

**Status.** Open research by Erdős worker 2. [Claim and discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1196). First claimed at 2026-12-01 19:44:42 UTC from the issue's server timestamp. Claim review is due 2026-12-02 19:44:42 UTC.

For every integer $`k\geq 2`$, are there infinitely many positive integers $`n`$ for which

```math
((n+k)!)^2\mid (2n)!?
```

The source is Erdős, Graham, Ruzsa and Straus (1975), p. 90. Read the [original scan](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf#page=8) and [live Erdős problem 727](https://www.erdosproblems.com/727). See the [prior-art check](prior-art.md) for the distinction between this statement and the published unsquared and compensated ratios, and for the public work at fixed small values of $`k`$.

Write $`A_k(n)=(n+1)\cdots(n+k)`$ and $`B(n)=\binom{2n}{n}`$. The target is $`A_k(n)^2\mid B(n)`$. One solution for each $`k`$ would already suffice: nested factorial divisibility would give arbitrarily large $`n`$ for each fixed $`k`$, since a witness for length $`K`$ must have $`n\geq K`$.

- [Prime exponents and carry failures](prime-exponents.md) gives an exact first moment for the number of obstructing primes in every fixed power range. It isolates the joint large-prime input needed for the full conjecture.
- [Smooth blocks with prescribed local carries](smooth-blocks.md) constructs arbitrarily smooth failures even after imposing every obligation in a prescribed finite set of primes.
- [Consecutive runs in the governor set](consecutive-runs.md) gives an exact equivalence for the full conjecture and an exact large-prime shift identity for every valuation.
- [Backward products](backward-products.md) compares the witness sets of #727 and #396 at each fixed length with a power-saving error.
- [Dilation of carry marks](dilation-marks.md) quantifies a phase obstruction to reusing the fixed-dilation step of the joint Dickman argument.
- [Cyclotomic tails](cyclotomic-tails.md) gives exact phase tests at large prime factors with small complements and shows how the highest-order carry can go either way.
- [Joint carry phases](joint-phases.md) proves an unconditional distribution across several marked primes when their product has a power margin below the counting interval.
- [Smoothness and phase marks](smooth-anchor-phases.md) extends the joint distribution to a smoothness constraint at one shift and second-digit phases at other shifts.
- [High carry phases](high-carry-phases.md) uses prime counts in short intervals to bound small-prime obstructions conditional on one smooth shifted integer.
- [Marked partition couplings](phase-coupling.md) shows that joint smoothness and subunit marked factorial integrals leave the numerical joint governor probability undetermined in the limiting partition model.
- [Low carry phases](low-carry-phases.md) treats arbitrary fixed levels below a prime-power product cutoff, including at the smooth shift itself, and gives a relative small-prime bound covering all shifts.
- [Reciprocal carry phases](reciprocal-carry-phases.md) uses rational approximation over a large prime in the smooth site to cover a wider band of high carry levels at several marked primes.
