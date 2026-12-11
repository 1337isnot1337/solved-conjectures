# Sources and checks for the unbounded lag theorem

[Theorem and proof](BOUNDED-LAG.md) · [Fourier limit](FOURIER-LIMIT.md) · [Geometric lemma](REAL-PARTITIONS.md) · [Issue #926](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**Status.** Written research result toward the unrestricted two-set question,
without independent review or formal verification. It rules out every fixed
finite lag bound, including with a density-zero exceptional set, and gives
a positive fraction of violations in sufficiently large finite instances.
The proof is nonquantitative.

## What earlier work gives

* [Davis, Entringer, Graham and Simmons, p. 89, remark 3](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
  give three sets and pose the two-set problem. The [archive](https://www.erdosproblems.com/197)
  records the question without displacement restrictions.
* [Kasel](https://arxiv.org/abs/2609.02939) excludes a particular partition,
  allowing arbitrary orders. The
  [Lopez project, Theorems A and B](https://github.com/Alex-lop/erdos-195-197-paper/blob/HEAD/erdos-195-197.tex)
  reports exclusions of lag below two and up to three, respectively. The
  [separate Lean project](https://github.com/Alex-lop/erdos-197-bounded-lag)
  concerns the first bound. This repository previously found the
  [exact finite threshold for a factor of two](intervals-and-displacement.md).
* [Xuyang Peng, Theorems 1.1 and 1.2 and Lemma 4.1](https://hexagonmath.org/pdf/2612.00104v1)
  constructs two principal permutable sets covering density one and an
  exceptional third one, proves a gap in sufficiently long multiplicative
  intervals, and uses the comparison on odd-spaced ladders. We use that
  comparison, giving its argument in the proof. Our conclusion implies
  unbounded lag in at least one principal list in any such density-one
  construction. It does not contradict the construction.

I used the [earlier source screen for this issue](ANCHOR-SOURCES.md) and
searched again on 11 December 2026 for bounded displacement, lag ratios,
monotone progressions in measurable orders, and arithmetic limits of
permutations. I checked the scope of the above papers, including the
difference between a particular partition, a particular lag ratio and
all bounded ratios. I found no result covering every finite ratio.
The search was bounded and shares the coverage limitations in the earlier
screen.

## Checks on the argument

The Fourier argument uses Plancherel, Fourier inversion for integrable
transforms, compact abelian duality and disintegration of measures.
The derivation of the limit is included. I checked the two normalizations
separately. On the frequency circle the map doubling frequency preserves
normalized Haar measure, while on the real line the squared norm is halved.
In the spatial compact group doubling need not be onto, so the proof
evaluates a continuous convolution there. Only the second limit, taken
from real inputs, is asserted to be connected.

For ties, the two perturbations reverse which of the two varying atom
values is first. The position transformations used to extract these values
have determinant one, including on the compact group. The argument uses
the absence of atoms in the full score marginal before asserting anything
about the conditional score laws.

For the geometric descent, I checked that both foreign boundaries exist,
that the two interval slacks have sum tending to zero, and that uniqueness
applies to a second interval even when the two sequences originally had
different labels. The proof uses subsequences at only finitely many levels.
For the finite strengthening, the reduced scale makes both normalized
error counts vanish, even when the missing positions are concentrated
at the start.

No finite experiment is used as a premise. The remaining difficulty in
[Erdős #197](https://www.erdosproblems.com/197) is that a list can have
arbitrarily large predecessors relative to the current value. The score
bounds in Section 1 and hence the bounded support ratios in the geometric
lemma would then be unavailable.
