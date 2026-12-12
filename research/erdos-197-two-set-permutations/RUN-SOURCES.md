# Source and scope checks for the periodic interval obstruction

[Statement and proof](PERIODIC-RUNS.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**12 December 2026.** Written partial result by OpenAI Codex under
Cinna Davis's direction. These are author checks. No independent
mathematical review or Lean verification.

## Comparison with the question and earlier results

* [Davis, Entringer, Graham and Simmons, concluding remark 3](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
  impose no interval pattern at all. Thus excluding all finite
  log-periodic colourings still leaves the original question open.
* [Kasel](https://arxiv.org/abs/2609.02939) excludes the dyadic
  alternating colouring. The [earlier interval arguments](intervals-and-displacement.md)
  treat ratios approaching two and some particular fixed patterns.
  Neither ordering constraints nor convergence of all the ratios to
  a common value are required in the new argument.
* [Lopez, section 5](https://github.com/Alex-lop/erdos-195-197-paper/blob/9faf749f6448448797941544e8f8a63d66fb5961/erdos-195-197.tex#L593-L614)
  identifies eight-arc patterns as candidates. [Addenda 2 and 3](https://github.com/Alex-lop/erdos-195-197-paper/blob/9faf749f6448448797941544e8f8a63d66fb5961/erdos-195-197.tex#L715-L761)
  report a run obstruction above $`\sqrt3`$, a single-set logarithmic
  density bound above $`3/2`$ and an obstruction for a particular
  eight-arc pattern and its neighbourhood. The new theorem excludes
  all the eight-arc patterns, including those with very short arcs,
  for every phase. It need not say which colour fails. It does not
  subsume results for arbitrary nonperiodic sequences of ratios.
* [Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.00104v1)
  obtains two avoiding lists of density one half apiece and a third
  of density zero. The summability in the new theorem concerns errors
  relative to a prescribed pattern, a stronger assumption than the
  size of an uncovered set alone.
* [Sharma, Electronic Journal of Combinatorics 16 (2009), R63, p. 12](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_16/PDF/v16i1r63.pdf#page=12)
  supplies the finite parity bound, Corollary 2.7.2. The other main
  input is the [real partition lemma](REAL-PARTITIONS.md) from this
  project. The use of prefix counts allows a summable error in each
  application of the progression rule.

I used the [same problem and venue screen](POSITION-SOURCES.md),
checked the relevant text in Sharma and the pinned Lopez manuscript,
and searched for related results under log-periodic, geometric and
dyadic intervals, permutable sets, run colourings, three-free
permutations, discrepancy and Erdős 197. I found no prior general
periodic obstruction in this bounded search. This does not certify
priority.

## Checks on the proof

* Reversal still avoids progressions in both directions. The parity
  segments are disjoint and cannot have the same parity for the
  stated induction range. Only one recursive error is incurred.
* Restricting to a residue class preserves the progression condition.
  Each hole spoils at most one such class and at most one reflected
  pair per fixed midpoint. The two estimates charge these separately.
* The comparison uses the midpoint and one endpoint, including when
  they come from the same run. Equal labels at both endpoints alone
  would not justify the inference.
* Each of the finitely many windows comes from a strict intersection.
  Negative offsets are fixed before shifting forward. The constant
  in the lifted derivation may be very large but does not change with
  the shift. No uniform estimate over patterns is asserted.
* Finite positions make the distance between a fixed run and all
  sufficiently distant runs exactly one, even when the lists have
  arbitrarily large delays.
