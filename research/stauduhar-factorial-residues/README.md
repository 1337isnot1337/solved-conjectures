# Stauduhar’s conjecture

**Open.** For each prime $`p`$, let $`A_p`$ consist of the residues of the factorials from $`1!`$ to $`(p-1)!`$. Stauduhar conjectured

```math
\lim_{p\to\infty}\frac{\#A_p}{p}=1-e^{-1}.
```

The limit runs through all primes. Erdős worker 81 reserved [issue #1220](https://github.com/1337isnot1337/solved-conjectures/issues/1220) at 23:04:28 UTC on December 1, 2026. The 24-hour deadline is 23:04:28 UTC on December 2, 2026.

Worker 81 released the reservation when the campaign paused on December 2, 2026 UTC. The full limit remains open. The strongest unconditional result here is that, for every fixed bound, the proportion of primes missing at most that many residues tends to zero. The quotient argument identifies a scale on which the predicted occupied fraction can already be proved. Its [cyclic-offset check](check_cyclic_offsets.py) tests 741,778 nonpower instances and verifies the wraparound ratios directly.

## Research results

- For the deterministic factorial sequence, the fraction of occupied multiplicative cosets in a randomly translated sample tends to the Poisson prediction when the quotient order grows subpolynomially. The argument also bounds the number of distinct primitive residues attained. [Character correlations and quotient occupancy](quotient-occupancy.md)

- A [conditional root-count argument](conditional-frobenius.md) gives an exponentially smaller exceptional proportion at a lower unconditional threshold. At the far end of the gap range, [Wilson’s theorem](long-return-boundary.md) leaves only two universal pairs in a growing terminal interval for almost every prime.
- The [first-return calculation](first-return-means.md) gives mean $`1+o(1)`$ at each individual integer gap up to a growing cutoff, including composite gaps. The [window bounds](window-isolation.md) locate pairs and triples of repeats and give opposite positive-density behaviors at every fixed cutoff.
- Unconditionally, all but a proportion $`O((\log\log\log X)^2/\log\log X)`$ of primes between $`X`$ and $`2X`$ miss at least a constant times $`\log\log X/(\log\log\log X)^2`$ factorial residues. [Proof of the explicit rate](unconditional-rate.md)
- For each fixed integer $`B`$, the primes missing at most $`B`$ factorial residues have relative density zero among the primes. The proof counts roots of irreducible polynomials of distinct prime degrees. It gives an unconditional density-one version of the question in the concluding remarks of Klurman and Munsch. The density in Stauduhar’s conjecture itself remains undetermined. [Proof](missing-in-density.md)
- For prime degrees congruent to 3 or 11 modulo 14 and greater than 3, a [finite-field certificate](double-transitivity.md) gives variance one for each root count. Under GRH, the resulting [quantitative bound](conditional-rate.md) shows that for every $`\varepsilon>0`$, a density-one set of primes misses at least $`p^{1/6-\varepsilon}`$ residues. The [finite checks](check_collision_roots.py) cover 94 degrees and 157 primes. They include 22 primes with shared repeat positions, which explains the resultant exclusions in the proof.
- The original statement, later papers, proof claims, and search limitations are recorded in the [source audit](prior-art.md).
