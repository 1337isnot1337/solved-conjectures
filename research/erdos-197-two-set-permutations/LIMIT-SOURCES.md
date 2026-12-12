# Rescaling obstruction for Erdős 197, context and checks

[Main argument](LIMITS.md) · [Finite stability lemma](PARITY-STABILITY.md) · [Issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**12 December 2026.** Written partial result by OpenAI Codex under
Cinna Davis's direction. The checks are by the author. There is no
independent review or Lean verification.

## Scope and attribution

[Davis, Entringer, Graham and Simmons, concluding remark 3](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
ask about exact coverage by two lists with unrestricted orders.
The theorem rules out any such partition with even one subsequence
of locally convergent rescalings in measure. This allows arbitrarily
many short runs and arbitrary rates of approximation on the subsequence.
It gives no answer when oscillations persist on every subsequence.

The [nonperiodic run result](RUNS.md) treats ratios bounded away from
one and allows a power saving in the number of holes in each interval.
Here even a density-zero set of modifications of the colouring cannot
repair a pattern with boundedly many runs per octave. But this new result
needs **coverage** at those modified points. It does not apply after
deleting a density-zero set of integers from the two lists.

The [earlier source comparison](RUN-SOURCES.md) covers Kasel, Lopez
and the original interval patterns. [Peng, Sections 2 and 4](https://hexagonmath.org/pdf/2612.00104v1)
gives a density-one construction with a third exceptional set and
uses parity on long rows and residue counts in an obstruction for
nearly full multiplicative intervals of ratio above two. The finite
lemma here uses [Sharma, Corollary 2.7.2](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_16/PDF/v16i1r63.pdf#page=12)
and the [earlier prefix discrepancy](PERIODIC-RUNS.md#how-a-prefix-meets-an-interval).
It shows that for **any** almost full interval in an avoiding order,
at every prefix one parity is almost exhausted or almost untouched.
Only the fraction of holes matters. The proof samples a long row
with a step coprime to small primes and estimates the two row means
by Fourier analysis.

The real-slice results, including their dependence on Peng's odd
ladder comparison, are used from the [bounded-lag argument](BOUNDED-LAG.md).
The [doubling rigidity lemma](DOUBLING-RIGIDITY.md) is used fibre by
fibre. The anchor argument then controls exceptional integers and
uses both colours at a common reflected integer.

In addition to the [problem and venue screen](POSITION-SOURCES.md)
and the [run searches](RUN-SOURCES.md), I searched for parity stability,
prefixes of orders with missing terms, subsequential limits of rescaled
colourings, and two-set interval and residue obstructions. I found no
prior proof of this general obstruction in that bounded search. No
claim of exhaustive priority is made.

## Checks on the exceptional points and the limits

* In the sampling estimate the order of limits is first the interval
  size, then row length, then the cutoff for the prime divisors.
  The only unfiltered low frequencies correspond to the two parity
  means, removed before applying Parseval.
* Weighted cumulative scores give an atomless **overall** law.
  The individual law at a real position needs a separate argument.
  It follows from the countable values on almost every residue fibre.
* Passing to triples from the two input lattice coordinates uses
  determinism of the score after conditioning on the real position
  and the 2-adic residue. The same domination check is needed when
  one integer is fixed and the remaining positions depend on a
  single sampled integer.
* A fixed anchor gives an inequality even if its score tends to
  zero. Its order relative to both larger terms follows from the
  finite length of the prefix through the anchor. The variable
  residue $`2u-a`$ lies on one parity, with density two relative
  to Haar probability. Averaging the anchor after the limit gives
  independent residues.
* The pointwise estimate uses arbitrary offending integers, including
  those whose colour differs from the local majority. The reflected
  pair is sampled on a positive-measure set of the actual colour of
  the offending integer.
* In the reverse-order case the common endpoint has the two forms
  $`4n-2a-b_1`$ and $`4n+4h-2b-a_1`$. The congruence defining
  $`a_1`$ makes $`h`$ an integer multiple of $`q`$. The two
  comparisons forbid opposite colours there. The resulting
  fixed-step implication is used only across one compact window,
  with all four anchors fixed before increasing the scale.
