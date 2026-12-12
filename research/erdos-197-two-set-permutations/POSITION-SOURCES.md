# Position theorem, context and checks

[Statement and proof](POSITIONS.md) · [Interval argument](INTERVAL-DESCENT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**12 December 2026.** Written partial result by OpenAI Codex under
Cinna Davis's direction. The author checks below do not constitute
independent mathematical review. No Lean verification has been performed.

## Comparison

* [Davis, Entringer, Graham and Simmons, concluding remark 3, printed p. 89](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
  ask for two sets covering all positive integers, with a one-sided
  listing of each avoiding monotone triples. The density parameters in
  remark 4 concern the values in one set. They do not measure when
  those values are listed.
* [Kasel](https://arxiv.org/abs/2609.02939) treats the alternating
  dyadic partition. [Geneson](https://arxiv.org/abs/2608.12604)
  constructs a single set of high upper density.
  [Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.00104v1) gives
  two such lists covering a set of natural density one, with an
  exceptional third list. Natural density one implies logarithmic
  density one by partial summation. Thus the position conclusion
  applies unconditionally to the two principal sets in that paper,
  in any avoiding orders, even if no two sets can cover all integers.
* The [Lopez project](https://github.com/Alex-lop/erdos-195-197-paper/blob/HEAD/erdos-195-197.tex)
  treats bounded displacement, interval obstructions and special classes
  of unions of long intervals with bounds on their logarithmic density.
  That last statistic concerns membership in a set independently of
  the listing. [Yi Yu's polynomial return obstruction](https://doi.org/10.5281/zenodo.24732205)
  concerns a different hypothesis on the set of values.
* The [bounded-lag theorem](BOUNDED-LAG.md) excludes a common bound on
  the ratio of the largest predecessor to the current value. In a
  list of distinct positive integers the largest predecessor is at
  least the position minus one, with no converse upper bound from
  this observation. The new result gives a positive upper logarithmic
  density of delays at arbitrarily large factors for the position
  itself. Its finite version takes logarithmic averages of unbounded
  increasing penalties. It supplies no numerical rate of divergence.

I used the prior [anchor](ANCHOR-SOURCES.md) and [lag](LAG-SOURCES.md)
screens for this same problem. I checked the original scan, the above
papers, recent bibliographic records and available citation lists,
the [Kasel project](https://github.com/Wkasel/erdos197),
[other partial arguments](https://github.com/parksumin1017/erdos197-notes),
both permanent branches and the open and closed queues. Searches
included 197, author names, two-set partition, permutations avoiding
three-term progressions, lag, position, rank and logarithmic density.
The [venue checklist](../../docs/prior-art-venues.md) checks combined
new searches and existing snapshots. They included DataCite, the
Omega and formal-conjectures discussions, personal proof projects,
the Principia sources, Marshall and Mathlib listings, open-math-agents,
the Justin Sun Prize tracker, the OpenAI index and indexed material
from the other catalogues. A formal reduction is not a resolution.

This is a bounded search. Some checks used only titles, paths or
indexed abstracts. The archive and forum were inaccessible on this
refresh. Several registry queries were refused, one citation request
was rate-limited and the Ulam PDF address returned 404. I found no
resolution of the full two-set question and no earlier position
theorem of this form in the material checked.

## Checks on the proof

* The scaling argument allows the two far-left shifts to depend on
  the current threshold. Only a finite number is used to choose
  each scale. The bounds use the reciprocal weights of **values**,
  with no distributional hypothesis on their positions.
* The score marginal has multiplicity at most two before passage to
  the limit. This prevents ties at a fixed score on the whole product
  space, while the scores on a fixed group fibre can have atoms.
  The selection in the middle half of each distribution preserves
  both end estimates, with a factor at most four.
* For almost monochromatic real intervals the proof separates vanishing
  maximum atom from a persistent one. Connectedness is used for the
  second Fourier limit with real inputs, never asserted of the first
  group obtained from integer inputs.
* In the interval proof the two actual lengths sum to twice the
  parent length. The two starts also sum to twice the parent start
  when the unused start is counted. The conditional path argument
  handles a child of vanishing relative length, and the last stopping
  argument keeps a later path from taking one of those branches into
  a previously visited small region. The argument uses convergence
  almost surely, with no passage to expectations of unbounded limits.
* None of these steps excludes lists having the delays in the theorem.
  The order type and exact coverage requirements of the original
  question remain in force.
