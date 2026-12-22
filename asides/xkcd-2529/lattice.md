# Three estimates about the underlying walk

[Back to the question](README.md) · [How the estimates are used](limits.md) · [Lean verification](verification.md)

The marble problem needs three special cases of earlier work on self-avoiding walks. Here is a guide to their proofs in Lean. All three statements in [the input definitions](../../lean/Conjectures/Asides/Xkcd2529Inputs.lean) are proved in the project. The arguments use finite sums. They do not require a probability space of infinite paths.

Give each walk $`w`$ weight $`\mu^{-|w|}`$, where $`|w|`$ counts steps and $`\mu`$ is the connective constant. The weight of a family is the sum of these weights. At each length $`n`$ this bounds its uniform probability from above, since $`c_n\ge\mu^n`$. Cutting into pieces makes the weights multiply. Dropping intersection constraints between pieces gives an upper bound.

## Why both patterns are frequent

This is a special case of [Kesten’s pattern theorem](https://doi.org/10.1063/1.1704022). The occupancy argument follows the idea in [Michael James Gilbert’s dissertation](https://archive.math.arizona.edu/mgilbert/mgilbert-dissertation.pdf), Chapter 4, especially Lemma 4.3.19. We need the [two particular words](../../lean/Conjectures/Asides/Xkcd2529Slots.lean) in a specified orientation. Fix one word.

1. **Make an insertion possible.** In the rectangle $`[-2,7]\times[-2,5]`$ of lattice sites, [two routes](../../lean/Conjectures/Asides/Xkcd2529Box.lean) allow a path between any ordered pair of distinct boundary sites to contain the word. Use the appropriate part of the perimeter and a connector through the interior. Consequently a short part of a walk from its first to last visit to a translate of this rectangle can be [replaced safely](../../lean/Conjectures/Asides/Xkcd2529Occupancy.lean) if those endpoints are on the boundary.
2. **Count the ways back.** With a fixed length cap, each edit destroys only a bounded number of available edits and creates only a bounded number of occurrences. Record a new occurrence, the offset to the edit, the removed piece relative to its start, and the length of the replacement. This determines the preimage. After $`j`$ insertions into a walk that originally lacked the word there are $`O(j)`$ inverse choices. Starting with linearly many possible edits, for a sufficiently small positive fraction of $`n`$ edits the forward multiplicity still has order $`n`$. [Iterating the resulting count](../../lean/Conjectures/Asides/Xkcd2529Stage.lean) beats the growth in the number of longer walks. The [initial family has exponentially small weight](../../lean/Conjectures/Asides/Xkcd2529Abundant.lean).
3. **Find enough editable parts.** Induct on the maximum number of visits to any translate of the rectangle, while forbidding the word. The base case excludes even a single edge. If the weight at one fixed block length is small, [cutting into blocks](../../lean/Conjectures/Asides/Xkcd2529Repeat.lean) shows that walks with almost all blocks satisfying this restriction have exponentially small weight. When increasing the allowed occupancy by one, a block breaking the old restriction must contain every visit to some translate. Discard the two end blocks. The first and last visits now supply the endpoints in step 1. Charge the first visit, which cannot be the last vertex of the block. This gives distinct edits and closes [the induction](../../lean/Conjectures/Asides/Xkcd2529Sparse.lean).
4. **Count occurrences.** Once the cap exceeds the size of the rectangle only the forbidden word matters. Apply the block estimate once more. Each block escaping the restriction supplies a distinct occurrence. Doing this for each word and taking the smaller constants proves [the frequency estimate](../../lean/Conjectures/Asides/Xkcd2529Frequency.lean).

## Why displacement is sublinear

This proves the square-lattice case of [Duminil-Copin and Hammond’s sub-ballisticity theorem](https://arxiv.org/abs/1205.0401). We also use the reconstruction idea in Section 5.2 of [Arikök, Panagiotis, Pischke and Powell](https://arxiv.org/abs/2610.40520). The proof here replaces the infinite-bridge argument by finite weight estimates.

### Irreducible bridges

A bridge starts at a unique lowest point and ends at a highest point. A renewal time is a cut at which the past stays at or below the cut height and the future strictly above it. Count the initial cut but omit the terminal one. A nonempty bridge with no interior cut is irreducible.

Write $`B_n`$ for the weight of bridges of length at most $`n`$ and $`I_n`$ for that of irreducible bridges up to that length. At each fixed length the weight of bridges is at most one. Indeed, concatenations of arbitrarily many bridges of that length inject into walks, and taking roots gives the claim. Hence $`B_n\le n+1`$. Factoring at [the first return to a renewal time](../../lean/Conjectures/Asides/Xkcd2529Atom.lean) gives $`B_{n+k}\ge1+I_k B_n`$, so $`I_k\le1`$.

Let $`m_k`$ be the weighted sum of lengths of irreducible bridges of length at most $`k`$. If $`m_k+k(1-I_k)\le C`$ for all $`k`$, the [renewal inequalities](../../lean/Conjectures/Asides/Xkcd2529Renewal.lean) give $`B_n\ge n/C`$ by induction. Also [the mass](../../lean/Conjectures/Asides/Xkcd2529Moment.lean) at height at most $`h`$ is at most $`h+1`$, by induction on height.

### A bend that can be recovered

Under that boundedness hypothesis, measure the excess $`Z=\max(\pm x-y)`$ along a bridge relative to its start, or in reversed displacements from its end. Fix one of the four choices. Let $`P_s`$ be the weight, among bridges of length at most $`n`$, with $`Z\gt s`$. Splitting off an irreducible piece at the chosen end and [pairing it with its horizontal reflection](../../lean/Conjectures/Asides/Xkcd2529Drift.lean) gives the [balance inequality](../../lean/Conjectures/Asides/Xkcd2529Balance.lean) for $`R\le n`$,

```math
I_R P_{s+4R}
\le 2R I_R(P_s-P_{s+4R})+2 B_n(m_n-m_R).
```

For the positive part of $`Z-s-2R`$, a piece of length at most $`R`$ gives a mean decrease of at least one above the band, and no increase below. Inside the band bound the increase by $`2R`$. A longer piece costs at most twice its length. This accounts for the three terms.

The bounded increasing sequence $`m_R`$ has small tails and $`I_R\to1`$. Choose $`R`$ large and sum over successive bands. The differences telescope, so there is a fixed buffer beyond which each tail has weight at most $`B_n/8`$. Thus [at least half the weight](../../lean/Conjectures/Asides/Xkcd2529Cone.lean) satisfies all four inequalities with this buffer. [Pad both ends](../../lean/Conjectures/Asides/Xkcd2529Pad.lean) with a fixed number of vertical steps. Now the walk stays between the two strict diagonal cones from its ends, except at their apices.

Take three such bridges. Choose the middle one with length at most $`m`$ and the outer two with heights greater than $`2m`$ and lengths at most a fixed multiple of $`m`$. By the two mass bounds each choice has weight at least a constant times $`m`$ for large $`m`$. Rotate the middle one clockwise through a right angle. The cones keep the pieces disjoint. Given the resulting bridge and the length of its last piece, remove that piece. The first bend is [the unique maximum](../../lean/Conjectures/Asides/Xkcd2529Bend.lean) of $`y-x`$ in what remains. Thus [the map is injective and preserves weight](../../lean/Conjectures/Asides/Xkcd2529Stick.lean). The outputs have weight $`O(m^2)`$ including the length label, while the inputs have weight at least a constant times $`m^3`$. This contradiction proves [unbounded truncated mean](../../lean/Conjectures/Asides/Xkcd2529Infinite.lean).

### Turning height into renewal times

For any $`v\gt0`$, unboundedness gives a small $`t\gt0`$ such that weighting each bridge by the additional factor $`\exp(t(2r/v-n))`$, with $`r`$ its renewal count, gives total weight at most $`n+1`$ up through length $`n`$. This follows by factoring off the first irreducible piece. At length $`n`$, having $`r\ge vn`$ is therefore [exponentially rare](../../lean/Conjectures/Asides/Xkcd2529FrequentCuts.lean).

A [zigzag](../../lean/Conjectures/Asides/Xkcd2529Zigzag.lean) runs from a last maximum down to a last minimum with the past below the peak and the future above the valley. Their time intervals are disjoint. Each level below the terminal height is [covered by a renewal or by a zigzag span](../../lean/Conjectures/Asides/Xkcd2529Levels.lean). Unfolding one zigzag creates a renewal and increases height by twice its span. If there are linearly many zigzags, linearly many have bounded length. For each such unfold, the new renewal and the length recover the original. Unless the output has many renewals, choose the renewal threshold small enough that the number of inverse choices is at most half the number of forward choices. [Iteration](../../lean/Conjectures/Asides/Xkcd2529Contraction.lean) makes [many zigzags exponentially rare](../../lean/Conjectures/Asides/Xkcd2529ManyZig.lean).

Now suppose height at least $`2vn`$ is exponentially rare. Start at height at least $`vn`$. With at most $`vn/2`$ renewals, [unfolding all zigzags](../../lean/Conjectures/Asides/Xkcd2529AllZig.lean) reaches height at least $`2vn`$. For sufficiently few zigzags, the [two small sets of endpoint times](../../lean/Conjectures/Asides/Xkcd2529Records.lean) needed to invert this operation cost less than half the exponential saving in the exponent. This proves the same rarity at speed $`v`$. [Iterate from speeds above one](../../lean/Conjectures/Asides/Xkcd2529Speed.lean).

Finally a walk reaching height $`vn`$ contains a [bridge segment](../../lean/Conjectures/Asides/Xkcd2529Segment.lean) of at least that height. Stop at a maximum and start at the last minimum before it. Sum over cut times and bound the other pieces using $`c_j=\mu^j e^{o(j)}`$. Rotations give [the displacement estimate](../../lean/Conjectures/Asides/Xkcd2529Subballistic.lean) in every direction.

## Why the logarithmic count error is smaller than a square root

This is the consequence of sub-ballisticity used by [Hutchcroft](https://arxiv.org/abs/1708.09460). Split at a lowest vertex and [make two strict half-space walks](../../lean/Conjectures/Asides/Xkcd2529Lowest.lean) by adding one upward step to each. [Unfold each](../../lean/Conjectures/Asides/Xkcd2529Unfold.lean) into a bridge. A set of distinct positive spans with sum equal to the height records the folds. The number of sets with sum at most $`h`$ is at most

```math
e^{th}\prod_{j\ge1}(1+e^{-tj})\le\exp(th+1/t)\qquad(t\gt0).
```

[The proof uses a finite product](../../lean/Conjectures/Asides/Xkcd2529Partitions.lean). At height at most $`vn`$, take $`t=1/\sqrt{vn}`$, obtaining $`e^{2\sqrt{vn}}`$. Taller bridges have exponentially small weight, absorbing the full $`e^{2\sqrt n}`$ possible records. Sum over the split times, then take $`v`$ arbitrarily small. [The resulting estimate](../../lean/Conjectures/Asides/Xkcd2529Excess.lean) is $`\log c_n-n\log\mu=o(\sqrt n)`$.
