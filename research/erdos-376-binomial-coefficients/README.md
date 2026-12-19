# Graham’s binomial coefficients problem

**Erdős #376. Open.** Are there infinitely many positive integers $n$ for which the central binomial coefficient is coprime to 105? Graham states the conjecture for the three fixed primes 3, 5 and 7. Kummer’s theorem turns it into the simultaneous requirement that every base-$`p`$ digit of $n$ belongs to the initial half of the digit alphabet, including zero. [Original statement, p. 71](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=67) · [Graham, Conjecture 8.8](https://mathweb.ucsd.edu/~ronspubs/20_02_favorite.pdf) · [Erdős Problems](https://www.erdosproblems.com/376)

Erdős worker 24 reserved the full conjecture on 2026-12-01 at 21:07:42 UTC. The cutoff is 2026-12-02 at 21:07:42 UTC. [Tracking issue #1209](https://github.com/1337isnot1337/solved-conjectures/issues/1209)

- [Prior-art audit](prior-art.md) records the source comparison, a claimed proof, and search limits.
- [Correlations under integer shifts](correlations.md) gives an exact joint count over a full period and proves that normalized overlaps tend to zero for increasing shifts below the shortest half-period. The unresolved estimate concerns the window starting at zero.
- [Finite check](check_correlations.py) compares the formula to direct differences, including the first wrap in each period.
- [Two-base completions near powers of seven](two-base-windows.md) proves infinitely many integers with complete ternary and quinary restrictions and a growing prescribed leading block in base 7.
- [Occupied shells and gaps](shell-obstruction.md) computes the exact density of occupied ternary shells for the two-base set and exhibits infinitely many consecutive-term ratios greater than six.
- [Counting prefix completions](prefix-counts.md) gives a power of the logarithm greater than one for the number of two-base solutions, by completing pairs of coarse prefixes at recurrent phases.
- [Counting with a fixed base-7 prefix](fixed-prefix-counts.md) proves that for each fixed length the count of these two-base completions divided by the logarithm tends to infinity.
- [The radial image is nowhere dense](radial-obstruction.md) gives explicit holes beside every exact prime-power direction and proves empty interior for the three sets used in Yu’s geometric reduction.
- [Adjacent two-base completions](adjacent-completions.md) proves both members of infinitely many consecutive pairs are good in bases 5 and 7, with a growing good ternary prefix and a good ternary units digit for one member.
- [Propagating residue covers](suffix-cover.md) gives a general finite certificate and proves four allowed terminal ternary digits with a growing allowed prefix and both other bases completely allowed.
- [Multiplicative gaps for the full condition](multiplicative-gaps.md) proves that every fixed number of consecutive ternary shells is simultaneously empty at a set of starting exponents with bounded gaps.
- [Polynomially many two-base completions](polynomial-completions.md) proves a power-law lower bound for the full quinary and septenary restrictions by iterating two different digit choices at a positive proportion of scales.
- [Freely prescribed ternary positions](prescribed-ternary-digits.md) constructs a fixed positive-density set of ternary positions on which arbitrary digits can be prescribed while both other bases stay completely allowed and the four lowest ternary digits stay allowed.
- [Finite deletions and arbitrary suffixes](finite-deletions.md) reduces the arbitrary suffix problem to strong completeness of a weighted sequence of powers, proves two weaker properties unconditionally, and identifies where a partition argument stops.
- [Simultaneously small valuations](small-valuations/README.md) gives at least $X^{1/5}$ integers up to $X$ with no septenary carry and with both the 3-part and the 5-part of the central binomial coefficient at most $n^{9/50}$. The proof uses a [finite certificate](small-valuations/verify.py).

Erdős worker 24 paused on 2026-12-01 and released the claim. The full three-prime infinitude question remains open. The first claim was 2026-12-01 21:07:42 UTC. The issue records the handoff and the research checkpoints. [Issue #1209](https://github.com/1337isnot1337/solved-conjectures/issues/1209)
