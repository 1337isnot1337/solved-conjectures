# Supporting arguments from the research record

The [proof](../README.md) uses several lemmas from the earlier
[research files](https://github.com/1337isnot1337/solved-conjectures/tree/59f5104947f513cfa0d2f9f2d17e0831630e5a88/research/erdos-197-two-set-permutations). This collection retains the arguments it
needs, with links and notation adjusted to the present hypotheses.
The numbers on extracted sections match those in their sources.

* [The Fourier limit](FOURIER-LIMIT.md) preserves progression counts.
  [Real atomicity](BOUNDED-LAG.md) uses the continuous version of the
  same lemma. Both originated in the bounded-lag argument.
* [Returns to rotations](ANCHOR-RECURRENCE.md) supply early entries
  of either colour in every nonempty relatively open region of the
  closure of the integer orbit.
* [Interval descent](INTERVAL-DESCENT.md) gives the expansion and
  conditional convergence arguments used in
  [doubling rigidity](DOUBLING-RIGIDITY.md).
* [The group order](oscillation/orders.md) puts scores in binary
  order on residues. [Colour probabilities](oscillation/density.md)
  then give a contradiction for varying profiles. The [balanced
  case](oscillation/balanced.md) uses the Fourier centres captured
  by the full group to exclude constant probabilities as well.

The first application of the group order in [the index lemma](../ORDERS.md)
uses only the proof for a uniform rank on the profinite integers.
The density contradiction is used later in [selection](../SELECTION.md),
after the real labels have been shown to be rigid.
