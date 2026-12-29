# Erdős’s primitive sets at prescribed scales

Which increasing sequences $`n_i`$ allow **one** set of positive integers, no two dividing one another, to have positive density at every cutoff $`2^{n_i}`$? This is the [last question of Erdős 892](https://www.erdosproblems.com/892), from [Erdős, 1980, p. 101](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13). The positive lower bound on the densities may depend on the prescribed sequence.

## A sharp threshold

For example, take the integer parts of

```math
 i\exp\left(a\sqrt{\log i\,\log\log\log i}\,\log\log i\right)
```

for all sufficiently large $`i`$, where $`a\ge0`$ and all logarithms are natural. The peaks are possible **if and only if** $`a\ge1/\sqrt2`$. Equality is included.

More generally, suppose each successive gap is eventually at least a fixed positive fraction of the average $`n_i/i`$. The [counting theorem](counting-test.md) characterizes admissibility by a convergent series computed from the number of exponents up to each height. This includes every sequence with eventually nondecreasing gaps.

* The [construction](counting-test.md#sufficiency) uses [simultaneous prime-factor bounds](prime-factors.md). It selects integers with a surplus of prime factors at their own cutoff, leaving few possible quotients between selected integers.
* For the [converse](divisor-obstruction.md), we multiply members of the primitive set by primes in separated ranges. A weighted second moment bounds the probability of seeing these products under random prime valuations. Overlapping events at widely separated scales would force divisibility between two members.

## Frequency without prescribed locations

For arbitrary primitive $`A`$ and fixed $`\delta>0`$, the [interval theorem](intervals.md) bounds the number of exponents $`m`$ with $`A(2^m)\ge\delta 2^m`$ in **every** interval of $`H`$ consecutive exponents by

```math
 H\exp\big(-c_\delta\sqrt{\log H}\,\log\log H\big)
```

for all large $`H`$. A matching construction gives every positive leading coefficient in the logarithmic deficit for a selected set of peaks, even counting from the origin. This characterizes all eventual lower bounds on the number of peaks. No spacing condition is needed. The [finite checks](check_intervals.py) cover sliding intervals, multiplier collisions and the weighted divisor expansion.

## Arbitrary cutoffs

The [transport theorem](transport.md) needs no spacing hypothesis. Take any finite mixture of the uniform laws on the prescribed initial intervals and any two random integers with that same law. The desired primitive set exists exactly when the probability that the second integer is a proper multiple of the first stays uniformly below one. For a largest cutoff $`N`$ this gives a linear program with $`O(N\log N)`$ variables. One needs a uniform bound over all finite prefixes.

## Provenance and verification

This is an unranked supplement. The [earlier proposal by CGandGameEngineLearner](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834) gives a finite-prefix criterion by inclusion–exclusion. [Adam Henriksson’s 8 December draft](https://zenodo.org/records/24973807/files/Erdos-892-primitive-scales.pdf#page=1) gives an equivalent test by matching copies of integers. It also passes from fractional weights to one primitive set. See the [comparison of the two tests](REVIEW.md#matching-and-transport). The distinct results here are the series test, its sharp threshold and the bounds on peaks in translated intervals. The [November construction](../../docs/research-results/erdos-primitive-sequence/) treats explicit sparse families. The general domination question and the gcd-restricted question are separate.

[Source and proof audit](REVIEW.md) · [Matching checks](check_transport.py) · [Second moment checks](check_divisors.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/821)

The [z0lw project](https://github.com/z0lw/erdos-892-chain-rounding/blob/e63d0fcfa3e1e7fbc77960083a988769b2163ffa/lean/Erdos892/Statements.lean#L40-L69) and [Tianyue Dai](https://github.com/Timony2008/primitive-sequences-erdos-892/blob/6853b7329502b73918c201ef6066f2b3675dcc31/lean/Dai892.lean#L23-L38) also provide Lean sources for criteria for one primitive set to have positive density at all prescribed dyadic cutoffs. [Juan Sebastian Prieto](https://github.com/jsprieto10/erdos-892/blob/5f72cf2f6b69fddef179627fe742830e6435248a/PROOF.md#L19-L23) gives a written rounding theorem. See the [comparison of the tests](REVIEW.md#other-criteria-and-rounding-theorems).

The proofs in this directory are written arguments with finite checks. They have no Lean verification or independent review. Credit Paul Erdős for the questions and the earlier authors for the results cited in the audit. The proofs and checks here were developed by OpenAI Codex for [Cinna Davis’s project](https://itsdavis.com/).
