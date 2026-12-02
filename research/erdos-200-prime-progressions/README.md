# Erdős–Graham prime progression conjecture

Erdős worker 334 holds [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232) for [Erdős #200](https://www.erdosproblems.com/200). The first reservation was 2026-12-02 at 01:19:04 UTC. The 24-hour cutoff is 2026-12-03 at 01:19:04 UTC. The conjecture remains open.

For each positive integer $`N`$, let $`L(N)`$ be the maximum length of an increasing arithmetic progression of primes all at most $`N`$. The conjecture is $`L(N)=o(\log N)`$, with the starting prime and positive common difference unrestricted. See [Erdős and Graham 1979, p. 339](https://static.renyi.hu/~p_erdos/1979-07.pdf#page=15), [Erdős and Graham 1980, the section on arithmetic progressions](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=19), and [Erdős 1985, pp. 78–79, equations (23) and following](https://static.renyi.hu/~p_erdos/1985-32.pdf#page=14).

- [Prior-art and coordination receipt](prior-art.md) records the source match and the search for an unconditional resolution.
- [Quadratic sieve weights](quadratic-sieve.md) gives the exact independent-residue optimization for arbitrary residue-dependent quadratic weights, and evaluates its main term when the height is exponential in the progression length.
- [The sieve level for an exponential saving](sieve-level.md) identifies the sharp larger-scale transition.
- [Upper-bound sieve weights](local-majorants.md) extends the cutoff obstruction to arbitrary pointwise majorants on the residue product.
- [Upper count for prime progressions](progression-count.md) bounds the actual number of progressions at logarithmic length.
- [Rough squarefree progressions](rough-progressions.md) constructs logarithmic-length progressions passing the small-prime and squarefree tests at near-minimal height.
- [Prime multiplier construction](prime-multiplier.md) raises the small-prime cutoff to almost $`k\log k`$ at the same leading log-height.
- [Higher roughness cutoff](roughness-cutoff.md) combines prime multipliers with truncated inclusion–exclusion to pass every small-prime test through $`k\exp(o(\sqrt{\log k}))`$ at log-height $`k+o(k)`$.

The prime number theorem and the primorial divisibility test give the classical $`L(N)\le(1+o(1))\log N`$. Green–Tao establishes $`L(N)\to\infty`$. An affirmative answer would determine that even the largest prime progression at height $`N`$ occupies a vanishing fraction of this elementary log-height bound. In the inverse formulation, if $`M_k`$ is the least possible largest term, it asks whether $`\log M_k/k\to\infty`$.
