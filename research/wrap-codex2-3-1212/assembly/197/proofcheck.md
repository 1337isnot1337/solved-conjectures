### Points where a weaker transfer would fail

1. A null set of bad progressions in the full product need not be
   null on a prescribed slice. For the strict rule we first use
   separated open score intervals and continuity in the step. For
   adjacent ties we fix the step first and perturb in the full
   product. This also justifies step zero, where taking two distinct
   adjacent values and repeating the second is enough to exclude
   residual randomness. The real atomicity argument uses a new
   continuous-input limit. The crossing proof there only needs the
   newly uniform score marginal, so its use is independent of real
   atomicity in the first model.
2. In [packing](https://github.com/1337isnot1337/solved-conjectures/blob/e338512e56a242007747b6b82bc568000108acf3/results/erdos-197-two-set-permutations/PACKING.md), a gap need not initially have an
   incident run on both sides. The upper bound counts at most one
   exterior contribution from either side. Saturation requires both.
   The alternatives where the hull reaches an endpoint of the
   surrounding interval are included in the boundary count. For the
   completed hull, the left branch forces $`2a=b`$ and the right
   branch forces $`2b-1=a`$. These leave just the middle third.
3. Labels on a line may all have zero unconditional probability.
   Countability is used on typical lines, followed by Fubini.
   For the varying arcs we first use one common interior interval in
   a fixed short bin. This gives countably many scores in the real
   variable **for almost every fixed index**. It does not assert a
   countable global score range. The subsequent propagation uses
   steps in one of countably many fixed flows. A line with a slope
   chosen separately on each residue is never substituted into an
   almost-everywhere assertion about arbitrary lines.
4. The dyadic-chain choice uses both kinds of obstruction in
   [selection](https://github.com/1337isnot1337/solved-conjectures/blob/e338512e56a242007747b6b82bc568000108acf3/results/erdos-197-two-set-permutations/SELECTION.md). On a single repeated edge, one needs
   the phase inequality before integrating since the averaged
   probabilities can both be half. On a longer path, one needs
   both colours near zero, which follows only after using two
   differently coloured repeated edges. The earlier geometric
   [rigidity proof](https://github.com/1337isnot1337/solved-conjectures/blob/e338512e56a242007747b6b82bc568000108acf3/results/erdos-197-two-set-permutations/background/DOUBLING-RIGIDITY.md) allows empty
   children. Its supermartingale calculation uses lengths **before**
   enlargement. At any fixed depth it passes to descendants only
   when the conditional probability stays bounded below. This
   accounts for the possibly vanishing left child.
5. In the residue-order argument the row estimate can be seen
   directly on a central third of a longer row by the same odd
   comparison used in the last anchor argument. In the balanced
   case the uniform exceptional-point test uses compactness of
   limiting scores. The rescaled finite scores can extend slightly
   beyond that interval, but their distance from it tends uniformly
   to zero. The transfer to many shifts charges errors at the start
   of the row only.
6. The scale in [the reduction](https://github.com/1337isnot1337/solved-conjectures/blob/e338512e56a242007747b6b82bc568000108acf3/results/erdos-197-two-set-permutations/REDUCTION.md) is chosen **after**
   the modulus and finite list of early entries. This ensures the
   prefix bound relative to the new period even when no bound on
   ranks is available. In the last proof the two early red entries
   are used with consecutive middle integers to make both reflected
   distances odd and the reflected values opposite in parity.
   The intermediate blue entry is subject only to the order
   prohibition, with no assumption of an early rank.
7. In [the last comparison](https://github.com/1337isnot1337/solved-conjectures/blob/e338512e56a242007747b6b82bc568000108acf3/results/erdos-197-two-set-permutations/BLOCKS.md), an almost-sure inequality
   for independent residues is first converted to an inequality
   of essential bounds. The equality sets at a common boundary
   are disjoint by the strict comparison at identical residues.
   The actual coupled residue $`2z-\alpha`$ has density at most
   two, which is the reason for the lower probability $`1/3`$
   in (8). The two reflections need no joint sampling assumption.
   Each conclusion holds for almost all of the same pairs of
   indices and residues. Their intersection has positive measure
   after restriction to a sufficiently deep but fixed branch.
