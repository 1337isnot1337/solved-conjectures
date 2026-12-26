# Erdős–Graham–Ruzsa–Straus factorial divisibility conjecture

**Resolved externally.** For each fixed $`k\ge2`$, infinitely many positive $`n`$ satisfy the divisibility below. The notes here record earlier work by Cinna Davis and OpenAI Codex. See the [discussion and claim history](https://github.com/1337isnot1337/solved-conjectures/issues/1196).

[Tianyue Dai](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/README.md#result) identified how the [governor equivalence](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-727-factorial-divisibility/consecutive-runs.md) combines with [Elias’s proof of Erdős 396](https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5), which produces arbitrarily long governor runs. See [Dai’s Lean statements](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/lean/Theorem727.lean#L18-L27). The intermediate run theorem matters here. Infinitude at a single block length does not by itself yield the needed density.

[Rahil Banthia’s project](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/Runs/Main.lean#L64-L90) also proves positive lower natural density in every fixed residue class. For each fixed length and each class modulo $`d\ge1`$ there is a constant $`c>0`$ such that at least $`cx`$ positive witnesses in that class are at most $`x`$ for all sufficiently large $`x`$. The [definition](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/Challenge.lean#L27-L29), [source credits](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/formalization.yaml#L75-L106) and [Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000124-v1.json) specify the claim and provenance. The record is filed under Erdős 730 and its comparison includes both `Runs.erdos_727` and `Runs.factorial_progressions`. The external verification covers the registered Lean theorems. The earlier drafts below retain their original review status.

The original question asks whether for every integer $`k\geq 2`$ there are infinitely many positive integers $`n`$ for which

```math
((n+k)!)^2\mid (2n)!.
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
