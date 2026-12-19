# Scope, prior results and checks

[Results](README.md) · [Construction](proof.md) · [Projection estimates](fibers.md)

## What is being approximated

* [Paul Erdős, 1994, section 1.3, page 263](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-2/mp05-2-261-269.pdf#page=3) asks about a large proportion of sums up to each cutoff with bounded representation function. [Problem 749](https://www.erdosproblems.com/749) uses lower asymptotic density. Our logarithmic result changes **both** conditions. Even the lower density for the constructed set is zero.
* [Terence Tao, 6 April 2026, 21:24, second edit](https://www.erdosproblems.com/forum/thread/749) asks for a constant independent of the number of close scales, with a self-sum occupying a positive fraction of each interval and bounded counts for each pair of sets. Our estimate controls the whole union but permits omissions and a growing cap.
* Aron Bhalla proved the [upper-density variant](https://drive.google.com/file/d/1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y/view) and gave a [two-scale construction](https://drive.google.com/file/d/1EaD7gTN0aLN-97JwATrUycpzg2bs6NZW/view) using a common outer modulus. We follow that use of common moduli within an interval of exponents.
* [Asaka Astronage, Theorem L, version 1](https://hexagonmath.org/pdf/2612.00888v1) gives all sufficiently large sums with a worst-case bound of order at most $`\log n/\log\log n`$. We invoke the theorem on the shortest ranges. The [prefix estimate and transfer](../scales.md) we use higher in the construction are the earlier project adaptation of Astronage's planes, fiber estimates, triangular shifts and correction for carries. A power saving in cardinality is crucial, as illustrated by the [worst-case triangular obstruction](../../erdos-turan-additive-basis/TRIANGULAR-STAGE-OBSTRUCTION.md).
* The [earlier project result](https://github.com/1337isnot1337/solved-conjectures/blob/90c7b65f4/research/erdos-749-lower-density/scales.md) has a fixed bound on sparse exponents and a bound linear in the number of equally spaced exponents when retaining all of them. The new step is the choice of terminal deletions at each subdivision, giving a saving simultaneously in omissions and representation counts. The infinite version changes the radix and depth with the epoch and includes the entire past in the final low digit test. The [logarithmic count project](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-66-logarithmic-bases/README.md) aims at counts comparable to the logarithm itself, a different objective.

## Search on 12 December 2026

I checked the original passage, the problem and forum, the two notes of Bhalla, Astronage's paper, the formal problem statement and related records, including [the upper-density submission](https://github.com/TheJustinSunPrize/awards/pull/431). The [venue screen](../../../docs/prior-art-venues.md) included searches of project and public issue and PR records, cached theorem and formal-library listings including Mathlib, arXiv and indexed papers, DataCite including Valency, Open Math Agents, Principia, aiXiv, the Omega records, personal repositories, Hexagon, Palomar and discovery trackers. I compared both catalogues and research material, initially at `c568ea65d` and `892d3a78e` with research refreshed to `f805e7e90`, including [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379) and the [earlier project source comparison](../README.md).

Terms included Erdős 749, the lower-density formulation, dense sumsets, bounded representation counts, many close scales, logarithmic density, thin additive bases and sublogarithmic counts. I found no earlier full solution or match for these quantitative claims in this bounded search. Semantic Scholar and OpenAlex rate limits prevented complete citation checks. Filename or indexed searches can miss equivalents, especially in fresh manuscripts. No claim of exhaustive priority.

## Checks and limitations

I checked the following points in the argument.

1. A missing terminal segment of length $`g-1`$ leaves a gap of $g$ to the next starting exponent. For partial periods the missing proportion can only decrease.
2. Increasing $h$ does not require a prime threshold depending on $h$ in the quoted estimate. The last exponential moment has a negative term of fixed size times $`\log p`$ even when $h$ grows.
3. The old set in a transfer is the union of all completed earlier groups. Its size bound uses the induction on the representation cap of this union. The finer mixed charges occur only inside a group. An upper estimate using only pairwise bounds would be insufficient.
4. All high summands are positive. Truncation cannot remove a summand needed for a sum at or below the endpoint. At a change of epoch the previous radix may be different, so the proof uses an inequality between radices.

From the repository root run `python3 -I -O -B research/erdos-749-lower-density/close-scales/check.py`. The [checker](check.py) compares the enumeration of surviving exponents with a recursive construction, testing 186,384 initial segments and 2,700 cuts. It checks 4,088 epoch transitions by integer arithmetic. It tests the projection inequalities on 62,955 combinations of a set and two moduli and the extraction of large fibers on 48,387 pairs of small sets and moduli. [Existing checks](../check_scales.py) handle both carries in the transfer.

These checks concern finite instances. The asymptotic estimates rely on the proof and its cited dependencies. No independent mathematical review, external refereeing or Lean verification of these results.
