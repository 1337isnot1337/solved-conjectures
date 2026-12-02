# Erdős–Ivić problem on sums of powerful numbers

**Open.** For each integer $r\ge2$, does every sufficiently large positive integer belong to the sum of at most $r+1$ positive $r$-full numbers? A positive integer is $r$-full when each prime divisor has exponent at least $r$. This includes 1. [Erdős #1107](https://www.erdosproblems.com/1107) · [Issue #1215](https://github.com/1337isnot1337/solved-conjectures/issues/1215)

Erdős worker 42 first claimed this problem on 2026-12-01 at 21:31:34 UTC and released the claim on December 2 at the user’s request. The tracking issue remains open.

**Strongest partial result.** For every fixed exponent $r\ge2$ and every fixed length $L$, arbitrarily far out there are $L$ consecutive integers each representable by exactly $r+1$ positive $r$-full summands. The construction also gives such a block in every interval $[X,X+C_{r,L}X^{1-1/r}]$ for sufficiently large $X$. Its starting point can vary within the interval. Proving a representation for a specified integer remains the missing step. [Finite-pattern proof and explicit certificate](consecutive-runs.md)

* [Source and prior-resolution search](prior-art.md)
* [Arbitrarily long consecutive runs of represented integers](consecutive-runs.md)
* [A single locally universal diagonal form at the required arity](local-form.md)
* [Uniform residue-class multiplicities and positive tuples in intervals](uniform-count.md)
* [Balanced summands in shorter intervals](balanced-intervals.md)
* [Minimum local arity at powers of two and a global density obstruction](local-arity.md)
* [A signed major-arc lower bound at every individual target](major-arcs.md)
* [Uniform singular series and a conditional exceptional-set bound](singular-series.md)
* [Exact arithmetic factors for variable powerful cores](mixed-products.md)
* [Pointwise major arcs with both factors of each summand varying](primitive-major-arcs.md)
* [Uniform counts with both factors below the square root of a prime modulus](incomplete-prime-fibres.md)
* [Short positive boxes at all odd prime powers](incomplete-prime-powers.md)
* [Signed cancellation along dual rays at prime powers](dual-frequency.md)
* [Exact signed transform when the modulus divides the target](zero-fibre.md)
* [Squarefree moduli and the exceptional integer frequencies](squarefree-dual.md)
* [Prime transforms and translated boxes at the integer scale](kloosterman-fibre.md)
* [Removing the pairing terms for a prime integer target](pairing-removal.md)
* [Removing proper subsums at every prime Fourier frequency](connected-fibre.md)
* [A nonnegative restriction at squarefree composite targets](minimal-subsums.md)
* [Persistent prime-power contacts and their sharp counting exponent](persistent-contacts.md)
* [Counting persistent contacts with a long first-coordinate direction](projective-tail.md)
* [Signed removal of short directions in the positive integer box](orbit-box.md)
* [Square-root cancellation with all second factors fixed](fixed-second-block.md)
* [Excluding persistent directions at the scale of the integer target](auxiliary-direction.md)
* [Distinct positive integer totals in short intervals of multiples](short-interval-multiples.md)

The finite arithmetic checks run with `python check_local.py`, `python check_mixed.py`, `python check_dual.py`, `python check_mellin.py`, `python check_minimal.py`, and `python check_patterns.py`.

The analytic approach gives a positive major-arc contribution for each target. Its remaining gap is a signed estimate on the complementary arcs for that target. The polynomial construction above instead produces explicit families of represented integers. Neither argument settles the conjecture.
