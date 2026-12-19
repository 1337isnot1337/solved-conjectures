# Selecting labels at successive doubles

Fix a typical residue $`z`$ in the second alternative of
[the dichotomy](CELLS.md#3-from-measurable-wave-sets-to-intervals),
so there is at least one eligible colour at almost every positive
real position. We show that at this residue **each colour has a
single score wherever possible**, independently of position and
phase. Write $`p_C(x)`$ for its phase-averaged probability as before.

## 1. The obstruction on a finite path

Consider positions $`2^kt`$ for $`k\in\mathbb Z`$ and $`1\le t\lt2`$.
For almost every $`t`$ all the preceding almost-everywhere conclusions
about a position and its double apply at every index. In particular
we may use [the diagonal inequality](MODEL.md#3-the-anchor-inequality)
with $`v=0`$. We may also assume each eligible label at a position has
that position as a density point of its real set, by countability
at fixed residue. We will use the same convention for wave points
and their neighborhoods, taking a countable base of open intervals.

The desired selections take one eligible label per position with
unequal consecutive labels. If some finite path admits no such choice,
take a shortest one. Its endpoints must have singleton lists of eligible
labels, since a two-choice endpoint could always be added. Each interior
list must have two choices, since at a singleton the shorter paths on
its two sides could be joined. Starting at the left, every edge must
carry the current forced choice over as one of the choices in the next
list. Otherwise any selection of the remaining shorter path could
follow the forced prefix. Thus the forced choice changes to the other
colour at each interior vertex. The last singleton repeats the forced
label from its predecessor. In particular each edge repeats a label
common to its two lists, and these edge colours alternate.

Across any such edge both probabilities of the repeated colour are
exactly $`1/2`$, since they are at least half by eligibility and sum
to at most one by the diagonal inequality.

## 2. A single edge

Suppose the two endpoints $`x,2x`$ have just the same eligible label
of colour $`C`$. The opposite colour $`B`$ is a wave at both points.
By [local ineligibility](CELLS.md#3-from-measurable-wave-sets-to-intervals),
there is an open interval $`I`$ about $`x`$ on which, and on whose
double $`2I`$, only $`C`$ is eligible almost everywhere. We can take
the same $`C`$ label throughout both intervals by
[reflection](CELLS.md#1-eligible-labels-and-reflection) and the
density point convention. The diagonal inequality gives half masses
throughout both, and $`B`$ is a wave there.

Replace $`I`$ by $`I'=(2I-I)\cap(0,\infty)`$. Propagation from wave
intervals excludes $`B`$ eligibility on $`I'`$ and on $`2I'`$.
Hence $`C`$ is eligible there, its label remains unchanged by the
interval result, the diagonal inequality gives half masses again,
and $`B`$ is a wave again. Iteration exhausts the positive half-line.
Thus $`C`$ has one label and its phase support is the complementary
half-circle to the wave of $`B`$ on this whole line. The character is
fixed by the wave interval result. This contradicts the **pointwise
in phase** diagonal inequality. For any two half-circles of the same
character, the first and the doubling preimage of the second have
intersection of measure $`1/4`$, since doubling maps the first
uniformly over the whole circle. Both colour probabilities are one
there.

## 3. At least two edges

For each colour there is now a label with density points at some
$`a,2a`$. Its reflection set (3) in [the preceding step](CELLS.md)
contains an initial interval $`(0,\epsilon)`$. Indeed in the integral
at zero, positions close to $`a`$ and their doubles belong to the
label simultaneously with positive measure. Truncate and use
continuity. Thus near zero all possible scores of each colour are
fixed, say $`c_R,c_B`$. For each colour we have
$`p_C(s)+p_C(2s)\le1`$ for almost every sufficiently small $`s`$,
by the diagonal inequality when both are positive and trivially
otherwise. Summing gives equality for each.

Consequently the eligible set of each of these two labels occupies
at least a third of every sufficiently short initial interval.
Indeed at least one of $`s,2s`$ is eligible for that colour, so
integrating the sum of its eligibility indicators on $`(0,h/2)`$
gives $`h/2`$ as a lower bound and $`3/2`$ times its measure in
$`(0,h)`$ as an upper bound. Also any repeated label on an edge
must have the score $`c_C`$ of its colour, by the same reflection
at zero and this positivity.

For any density point $`y`$ of that eligible label, its reflection
set contains $`2y`$ as an interior point. Indeed there is positive
measure of small $`s>0`$ of that label with $`y+s/2`$ of the same
label, by the one-third bound and density at $`y`$. Reflect the
former about the latter. In particular take the last edge from
$`y`$ to $`2y`$ and the **preceding** edge's colour. This preceding
label is eligible at $`y`$ and is forced wherever that colour is
possible near $`2y`$. At $`2y`$ its mass is half, since the last
edge gives half for the other colour. It must therefore be eligible
there too, contradicting the singleton endpoint.

All uses here of a conclusion almost everywhere on an open set at
a path vertex are legitimate simultaneously. For each of the
countably many labels discard the null set of exceptions inside its
reflection set, and use the same deletion at every dyadic multiple.

## 4. Rigidity and passage to orders

There is no finite obstruction. Compactness of the product of the
finite choices yields a selection on the whole chain. It is measurable
by an explicit rule. Enumerate the indices, at each stage choosing
the first possible colour that permits extension on every finite
interval containing the prescribed indices. These tests are countably
many and measurable, including in the residue.

The selected labels obey both hypotheses of
[doubling rigidity](background/DOUBLING-RIGIDITY.md). Distinct labels of
one colour cannot be obtained by reflecting two positions of one
label into the other by the reflection rule. Consecutive doubles
have different labels by construction. Thus there is one selected
label per colour, and doubling interchanges the selected colour sets.
For either selected set $`A`$ and **every** $`s>0`$, there is positive
measure of $`y`$ with $`y,2y-s\in A`$, by the small translation
argument in [that lemma](background/DOUBLING-RIGIDITY.md#getting-a-tail-with-changing-labels).
Therefore the reflection rule forces the selected score on every
possible occurrence of its colour almost everywhere. Denote it by
$`f_C(z)`$.

If almost every residue has this alternative, the two functions
$`f_C`$ satisfy the group progression prohibition on the profinite
integers. Here are the details of transferring it. For almost every
residue progression and almost every real progression where the
corresponding three selected sets all have colour $`C`$, there is
positive measure of phase progressions where all three colours are
possible. This follows by the convolution argument of
[Section 1](CELLS.md#1-eligible-labels-and-reflection), since each
phase support has measure at least half. Also the real progressions
in question have positive measure. As in the
[group order proof](background/oscillation/orders.md#4-the-group-order),
each of the three selected sets repeats under multiplication by
four and occupies half of $`[1,4]`$ in logarithmic measure. If the
middle and last sets differ, a positive measure of middle points
have their double in the last set. This persists under small positive
subtractions from the double. The first set meets arbitrarily short
initial intervals in positive measure. If the first and middle differ
reverse the row, and if all agree use small steps on a bounded
positive-measure part of their common set. The strict score prohibition
in the full model now gives the claimed group prohibition.

Each colour has positive integrated weight at almost every residue,
so the Haar law of its score is equivalent to its weighted score law,
Lebesgue measure on an initial interval. The continuous increasing
normalization, binary order and typical score conclusion of
[the group order proof](background/oscillation/orders.md#4-the-group-order)
therefore apply. They yield both binary orders on the original full
model, depending only on the dyadic residue, with the same estimate
for the finite scores. The [density argument](background/oscillation/density.md)
and [balanced case](background/oscillation/balanced.md) explicitly allow
the full phase group and rule this out.

It follows that a positive Haar measure of residues must have the
other alternative, with both colours waves on the entire real
half-line.
