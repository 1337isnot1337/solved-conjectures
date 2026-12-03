# Two fixed half orders that cannot be merged

Roma-Shem's Theorem A′ constructs a signed list in which each surviving
monotone four-term progression has two negative and two nonnegative
terms. Its accompanying deterministic Python construction reports
$`(-7,-2,3,8)`$ in its original merge. Here are two progressions showing
that every merge preserving both half orders of that Python construction
has a monotone four-term progression. The claim concerns the recurrence
at the pinned commit, including its seed choices. The general
existence question and other choices of half orders remain open.
[Pinned construction and source note](https://github.com/Roma-Shem/erdos-195-partial-results/tree/6faddd71969dee745cd08fc55bd640a51ec30f87)

Write $`x\prec y`$ for occurrence order. The fixed negative order has
$`-7\prec-2\prec-15\prec-33`$. The fixed nonnegative order has
$`21\prec3\prec8`$. If the progression $`(-7,-2,3,8)`$ is to be avoided,
we must put $`3\prec-2`$. If the reverse of the progression
$`(-33,-15,3,21)`$ is to be avoided, we must put $`-15\prec3`$.
Together with $`-2\prec-15`$, these conditions make a cycle.

## Checking the half orders

The first four stages of [the Python recurrence](https://github.com/Roma-Shem/erdos-195-partial-results/blob/6faddd71969dee745cd08fc55bd640a51ec30f87/experiments/sym_construct.py)
give the following prefix.

```math
0,-1,1,-7,-3,-11,-5,-2.
```

The first three stages append $`0,-1,1`$ respectively. Stage 4 runs
the negative-side update on the mirrored prefix $`(-1,0,-2)`$, using
$`\sigma(x)=-1-x`$. The mirrored support starts at $`\{0,1\}`$.
The saturation rule $`x\le2y+2`$ at the root with even first adds
$`2,4`$ from $`y=1`$. The even node's preference for residue 2 modulo 4
adds $`6,10`$ from $`y=4`$. These are all the additions. The comparator
puts the new points in the order $`6,2,10,4,1`$ in mirrored coordinates.
In particular 6 precedes 1 because the root favors even values. In
original coordinates, this gives $`-7\prec-2`$.

Stage 5 appends nonnegative entries. Its seed includes $`[0,11]`$ and
its saturation bound is $`x\le2y+11`$. The root favors odd values and
the odd depth-one node favors residue 1 modulo 4. The root is already
branching at stage 3, so it keeps the odd-first preference obtained by
the flip after stage 1. The odd depth-one node has only the residue
3 modulo 4 in the old support at stage 3, from $`-1`$, so that step
flips its preference to residue 1. The node is branching at stage 5
because the old support includes $`1`$ and $`-1`$. The seed supplies
$`3,8`$. The root adds $`21`$ from the seed value $`6`$, and the odd
node adds $`33`$ from the seed value $`11`$. The comparator therefore
puts $`21\prec3\prec8`$.

Stage 6 appends negative entries. In mirrored coordinates its seed
includes all nonnegative integers below the stage-5 positive maximum.
As that maximum is at least 33, the seed includes $`14,32`$, which
were absent from the negative half. The even depth-one node in
mirrored coordinates favors residue 2 modulo 4. After stage 2, this
node flips to that preference because its old class in $`(-1)`$ was
empty. It is branching at stages 4 and 6 because the mirrored old
prefix contains $`0,-2`$, so the preference persists. Since
$`14\equiv2\pmod4`$ and $`32\equiv0\pmod4`$, stage 6 puts 14 before
32, or $`-15\prec-33`$ in original coordinates. Stage 4 already listed
$`-2`$, completing the negative chain.

For a computational check, run `python3 experiments/sym_construct.py 5`
on the pinned revision. The stage-6 comparisons use only the seed and
the single old branching node above, so the much larger stage-6
saturation need not be generated. No finite search is used in the proof.

## An obstruction to matching all reciprocal comparisons

For positive integers $`b,u`$, let the two half orders define

```math
R_+(b,u)=[\,2b+u\prec b\,],\qquad
R_-(u,b)=[\,-(2u+b)\prec -u\,].
```

The two negatives and the two positives in
$`(-(2u+b),-u,b,2b+u)`$ have opposite numerical orientations in
occurrence order if $`R_+(b,u)=R_-(u,b)`$. So exact matching makes
this progression safe for every interleaving. For each fixed $`u`$,
however, only finitely many $`b`$ can satisfy $`R_-(u,b)`$, because
the negative integer $`-u`$ has only finitely many predecessors.
Exact matching would make the same finiteness condition hold for
$`R_+(b,u)`$. [The mirrored comparison approach in the source notes](https://github.com/Roma-Shem/erdos-195-partial-results/blob/6faddd71969dee745cd08fc55bd640a51ec30f87/notes/t2_analysis.md#6-a-second-route-mirror-the-negatives-instead-of-sorting-them)

Suppose the positive half order can be part of a signed listing
that avoids monotone four-term progressions with exactly one negative
term. For each fixed $`u\ge1`$, there can be only finitely many
$`b`$ with

```math
b\prec 2b+u\prec3b+2u.
```

Each such $`b`$ must precede $`-u`$ to avoid the progression
$`(-u,b,2b+u,3b+2u)`$. In fact, for any two gaps of opposite parity,
at least one of those gaps $`u`$ has infinitely many positive
reversals $`R_+(b,u)`$.

To see this, suppose both gaps have only finitely many reversals.
Given sufficiently large positive $`c`$, choose the gap $`u`$ of
the same parity as $`c`$ and put

```math
b=(c-u)/2,\qquad d=(3c+u)/2.
```

Then $`b\prec c`$ by the absence of large reversals for that gap,
and $`d\prec c`$ because $`b\prec c\prec d`$ would be one of the
finitely many triples above. The value $`d`$ exceeds $`c`$, so we can
use it as the next $`c`$ and repeat. This creates infinitely many
strictly decreasing occurrence positions in the positive half order,
a contradiction. In particular all gaps in at least one parity
class have infinitely many positive reversals.

Thus exact reciprocal matching is incompatible with one-negative
avoidance. If progressions with exactly one positive term are
also avoided, reflection $`x\mapsto-x`$ gives the corresponding
condition for the negative half. An interleaving can still supply the required cross-order
comparison when a reciprocal pair disagrees. The proof leaves open
whether some pair of half orders admits such an interleaving for all
progressions.
