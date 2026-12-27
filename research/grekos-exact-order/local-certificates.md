# Local certificates for Grekos’s typical deletion order

The [proposed proof for all orders](general-order.md) in [#3151](https://github.com/1337isnot1337/solved-conjectures/pull/3151) uses two tests for absence of short representations. The first works modulo a period. The second is an exact equality between heights, with signed offsets. Each test concerns a **candidate**, a fixed list of classes of summands. The words and digits of its individual occurrences can vary independently subject to their class rules.

**What Lean now checks.** For a candidate satisfying the specified bounds and local rules, absence is equivalent to a refutation on a bounded number of word positions and digits. Fixing the corrected target at a bounded set of digits preserves absence under every allowed change elsewhere. There is also a separate proof of the paired height calculation, including coverage of the entire clipped interval by the two guarded rows.

These results address parts of [#1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620). The [endpoint theorem](GrekosExactOrder.lean) still assumes `GrekosExact.GapExtension h`. The [finite certificate criterion](GrekosExactCertificate.lean) describes what must be constructed at each stage. **The existence of all those certificates remains a written argument for review.**

## The two applications

Fix $`h\ge4`$ and put $`m=h-1`$. A candidate has at most $`m-1`$ occurrences in the construction. At a given scale let $`Q`$ be the radix, $`L`$ the number of positions, $`d_{ij}`$ the digit of slot $`i`$ at position $`j`$, $`e_j`$ the corrected target and $`a_*`$ the correction for the top digits. The [equation](GrekosComposeModel.lean) is

```math
\sum_{j=0}^{L-1}\left(\sum_i d_{ij}-e_j\right)Q^j
  \equiv a_*Q^L\pmod{TQ^L}.
```

At the middle scale use $`Q=F`$ and the positive modulus factor $`T`$ from [the carry tests](general-order.md#carry-tests). At the upper scale use $`Q=B`$ from that proof and $`T=0`$, so the congruence becomes equality. The two checks use different class lists, digit bounds and words. The letters for the local counts and widths below apply only within their respective sections.

### Digit schedules

The Lean proofs in [GrekosScheduleReset](GrekosScheduleReset.lean),
[GrekosScheduleSample](GrekosScheduleSample.lean),
[GrekosScheduleBlocks](GrekosScheduleBlocks.lean) and
[GrekosScheduleSpace](GrekosScheduleSpace.lean) cover the
[identifier and scheduling rules](general-order.md#identifiers-and-digit-schedules).
They use the reset intervals from [GrekosFourResets](GrekosFourResets.lean)
and generalize the pair sampling proof in [GrekosSixSample](GrekosSixSample.lean).

Write $`m=h-1`$. A block has $`B`$ resets and one special digit, with
$`B=m(m+1)`$ in the middle and $`B=m`$ at the upper scale. Every full
middle block realizes each pair of slots by the Chinese remainder theorem.
In fact **every $`m+1`$ consecutive digits** contain a simultaneous reset for
a candidate with at most $`m-1`$ occurrences in nonsingleton rows. Each
occurrence blocks at most one of $`m`$ consecutive reset offsets, since
its row has length at least $`m`$. A special digit can interrupt the
sequence once, and restarting the cycle keeps it in phase since each
length divides $`B`$. Thus every interval left after splitting at the resets
has at most $`m`$ digits, including both intervals at a truncation. At $`h=4`$
the special digit 12 and slots 0 and 1 blocked at digits 13 and 14 show
why four consecutive digits can be necessary.

For the guard use $`K=\binom{2m}{2}`$ probe positions, allowing empty
positions. Choose one differing bit for each pair of distinct identifiers
among the at most $`2m`$ occurrences. Treat all identifiers in an unversioned
row as a single zero word. A slot missing from each version now gives a
choice for every occurring pair of row and sampled value. Compatible
constant prescriptions on specified rows can be imposed across **all**
sampled values. In particular a disjoint tuple of at most $`m-1`$ coarse
labels can use the first missing slot on each of its rows. Singletons
are omitted because they are always nonfree.

For identifier length $`b`$, word length $`w`$, row widths $`l_r`$ and candidate
degrees $`d_c`$, the full number of guard and reading labels is

```math
 (b+1)^K \prod_r l_r^{2^K} + \sum_c \sum_{j=1}^{d_c} w^j .
```

This counts the full tables, including unused entries, and ordered monomials
with repeated indices. Each label needs one special position. The complete
list fits in $`L`$ positions exactly when the displayed count times $`B+1`$
is at most $`L`$. With fixed row and candidate lists, positive widths and
$`d_c\le m-1`$, the theorem `GrekosSchedule.schedule_eventually` proves this
for $`L=2^x`$ at all sufficiently large $`x`$, uniformly over $`b\le x^I`$ and
$`w\le x^E`$ for arbitrary fixed natural exponents $`I,E`$.

These statements concern the labels and their positions. The required
identification of rows sharing a selection, the class and word data,
polynomial bounds for the supplied lengths, and the use of the schedules
inside the gap construction remain separate obligations.

### Carry tests at both scales

For fixed decoded words and pins, the
[window lemma](GrekosGuardWindows.lean) joins adjacent tests at a
shared reset whose digit total is fixed. That total may be a signed
offset. The tests include the carry at each end of the window, so the
same proof handles consecutive resets and a string of length zero.
`GrekosGuard.finite_window_iff` represents a test on $`r`$ digits by
$`r+1`$ bounded integer carries. Enlarging the digit sets preserves a
successful test when the target digits in that window stay fixed.

The [digit equations](GrekosGuardDigits.lean) use
`GrekosFour.carries_iff` for the signed place-value identity. The
[interval criterion](GrekosGuardIntervals.lean),
`GrekosGuard.candidate_iff`, starts with independent signed integer
intervals for the individual candidate slots. With at most $`h-1`$
slots, all slot and corrected target digits of magnitude at most $`2Q`$,
and radix $`Q>200h`$, the carry bound is $`100h`$. If every run of $`w`$
places contains a simultaneous reset, the candidate exists exactly
when all windows of at most $`w+1`$ places pass. The terminal condition
is congruence modulo $`T`$ in the middle and equality upstairs, obtained
by taking $`T=0`$. The two [reset schedules](GrekosScheduleReset.lean)
give $`w=m+1`$, hence at most $`m+2`$ digits in each test.

This result takes the corrected target digits, the fixed slot intervals
and their bounds as input. It does not construct the identifiers or
derive these inputs from a validator computation.

### Joint verification of decoded words

[Occurrence assignments](GrekosVerifyAssignment.lean), [restricted readings](GrekosVerifyLocal.lean)
and [bounded refutations](GrekosVerify.lean) formalize the local-to-global step.
A digit with spacing $`s`$, carry bound $`b`$ and reading at most $`p`$ determines at
most one reading and outgoing carry when $`2b<s`$ and $`sp+2b<Q`$ for radix $`Q`$.
For $`k`$ versioned words, fix the header positions $`H`$ and the prescribed header of
each occurrence. Equal headers and repeated words are allowed. Given readings through
degree $`k`$ with empty reading $`k`$, `GrekosVerify.absent_iff` proves that a full
assignment is impossible exactly when at least one of the following holds.

* Some window of at most $`\max(0,2k-1)`$ positions admits no decoded multiset.
* The prescribed header multiset disagrees with a reading on $`H`$.
* A single test fails for every matching on one window containing $`H`$. If a probe
  reads at most $`B`$ positions, this window needs at most $`|H|+k!B`$ positions.

The last case collects one failing probe for each header-preserving permutation.
The exact tests must be invariant under these permutations and equivalent to
passing all their probes once lower-ranked conditions hold. The probes themselves
can vary with the matching. Checking all words against their own headers and
taking possible sums of independent digit sets are invariant. Enlarging digit sets
for missing pins gives an exact family of probes if one probe recovers all actual
sets simultaneously on the interval. These are semantic statements. Constructing
the specific verifier, encoding its histories and bounding its running time remain
parts of the written argument.

### Bounded refutations and pinning for one signed candidate

The [candidate model](GrekosComposeModel.lean) gives each of $`k`$
versioned occurrences a binary word with its prescribed class header.
Equal headers and repeated words are allowed. The other slots have
known intervals. A solution chooses one assignment of words passing
every local word condition and one legal signed digit per occurrence
and position, satisfying the middle congruence or the upper equality.

The [probe lemma](GrekosComposeProbes.lean) assumes that a digit probe
on a genuine word can only widen the true interval, and that some probe
recovers it exactly. The exact probe can depend on the digit, occurrence
and word. Choosing these independently recovers a whole window. The
[composed tests](GrekosComposeTests.lean) check all words at a given
address before interpreting the pin fields. They derive the permutation
and probe conditions of `GrekosVerify.Valid` from these local rules.

At a monomial digit a [finite search](GrekosComposeReadings.lean)
over the $`k+1`$ counts and bounded outgoing carries recovers the count
forced by any solution, including the fixed signed contributions.
`GrekosCompose.absent_iff` proves that absence is equivalent to a bounded
refutation using these readings. No table of counts is assumed.

The [pinning theorem](GrekosComposePins.lean) keeps the class data and
tops fixed. If this candidate is absent, it stays absent for every
bounded replacement of the corrected target digits agreeing on a fixed
set of at most

```math
 (w+1)+\sum_{t=0}^k\binom{C_0}{t},\qquad
 C_0=\max\{2k-1,\ |H|+k!\max(a,(w+1)kb)\}
```

positions, with truncated subtraction at zero. Here $`w`$ denotes the
reset gap bound, $`H`$ the header positions, and $`a,b`$ the bit bounds
for a word condition and a single slot digit probe, respectively. The schedule
allows $`w=m+1`$ at both scales.

These results assume the digit bounds, resets, monomial displays,
word conditions and local probe laws. Instantiating these inputs for
the computation histories and constructing the actual identifiers
at both scales remain written steps.

## Paired endpoints and guarded heights

The `GrekosHeight` modules verify the arithmetic of
[paired endpoints](general-order.md#paired-endpoints),
[guarded lifts](general-order.md#guarded-lifts-at-clipped-endpoints)
and the final nonfree upper digit in the omission argument.

* [`joint_bound`](GrekosHeightPair.lean) uses an injection of the
  $`m+1`$ positions of one long type into two tuples of length $`p=m-1`$.
  Only $`m-3`$ positions can remain outside the full slots.
  At order four all positions are full. The mark equality in
  `order_four` uses the hypothesis that a different mark would leave
  a fixed position. The complementary tuple attains its entire interval
  by [the interval sum lemma](GrekosSixLift.lean).
* [`guarded_cover`](GrekosHeightCover.lean) derives the
  [clipped width](GrekosHeightClip.lean), including the $`4mH`$ bound.
  It constructs [both anchors](GrekosHeightAnchor.lean) with integer
  fields $`QJ_i,D\alpha_i,e_i`$ in the displaced case. It chooses
  [capacities](GrekosHeightRows.lean) before the
  [digit selectors](GrekosHeightDigits.lean). For arbitrary selectors
  the completed sums are exactly the clipped interval. Every such sum
  has its opposite height in the same complementary tuple.
  [`stable_tests`](GrekosHeightRadix.lean) gives a common threshold for
  any finite family of the signed radix comparisons.
* [`perturb_rigid`](GrekosHeightPerturb.lean) allows repetitions and
  proves equal multiplicities within each row on cancellation.
  [`displaced_discrepancy`, `nominal_discrepancy` and `guard_digit`](GrekosHeightGuard.lean)
  give the two discrepancy estimates and exclude cancellation modulo
  the radix with the stated carry bound.

These results take the incidence, inherited weights, admissible balanced
profile, complementary ranges and scale conditions as inputs.
The construction of the low and middle models, simultaneous choice of
a nonfree guard and propagation of the carry remain in the written proof.

## Scope and credit

The [construction and its order of choices](general-order.md#verification-and-the-order-of-choices) must still realize the word and probe hypotheses for actual identifiers at both scales, establish the computation and length bounds, and assemble a protected extension with coverage and an omission for every previous stage. The [verification script and finite checks](general-order.md#lean-verification-and-finite-checks) distinguish these obligations from the checked statements.

The question is due to [Grekos, p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7) and is also stated by [Plagne, Problem 4](https://gaceta.rsme.es/abrir.php?id=549#page=9). The [proof history](general-order.md#strategy-and-credit) records Cinna Davis’s order-growth and finite extension work and mk03133-netizen’s complete-row argument. The local arguments build on the [order-four](order-four.md), [order-five](order-five.md) and [order-six](order-six.md) constructions. Clear1nsight used OpenAI Codex for the arguments, formalization and checks.
