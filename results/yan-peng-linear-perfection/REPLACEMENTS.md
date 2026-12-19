# Filling the deleted slots

[Transversal theorem](PAIR.md) · [Step lemma](STEP.md) · [Deletion estimates](CLEANUP.md)

Fix an outcome and deletions satisfying the [preceding estimates](CLEANUP.md). We use independent uniform variables at the free slots, taking values in their original lists of size $`D`$. The old slots keep their retained assignments. Here $`\epsilon=s^{-20r}`$ and $`l=\lceil\rho s\rceil`$.

## 1. The bad events

We use the [weighted local lemma](WITNESSES.md). First take the [ordinary tests on the completed slots](LOADS.md). In their certificates drop any with a false prescription on an old slot. In all remaining ones, remove the old prescriptions from their supports, keeping the weights. The covering property is unchanged. Both at a test index and at a free variable the probability sum with weights is at most $`s^{-6}`$ by the deletion condition: the actual split is one of those counted there. A certificate with no remaining variables can be included.

Add the following prohibitions, using ordinary certificates of weight one. In each case a prohibition depending on several possible value patterns can be expanded as a union of atomic assignments on the indicated variables, with a common test index.

* Forbid making $`l`$ new choices of the same color. For each set of $`l`$ eligible free slots at a color forbid the simultaneous choice of that color. At most $`\epsilon D`$ slots offer it. The total probability for a given color is at most $`\epsilon^l`$. Through a fixed free slot the sum is at most $`\epsilon^{l-1}`$ after summing over its $`D`$ possible colors.
* Forbid realizing any mark with at least two free slots. Through a fixed free slot the sum of probabilities is at most $`\epsilon`$ by the second deletion estimate, taking its position as root.
* Forbid realizing two different marks with the same sole free slot in one block. The probability sum through that free slot is at most $`\epsilon`$ by the last deletion estimate.
* Say a free slot hits a position if a mark realized with this sole free slot contains an old slot at that position. Forbid $`l`$ distinct free slots hitting the same position. Each hit depends only on its own replacement variable. At a given position the sum of their probabilities is at most $`\epsilon`$, by the second deletion estimate. At a given free slot the sum over positions is at most $`r s^{4r}`$ by the last deletion estimate. Thus at a position the prohibitions have probability sum at most $`\epsilon^l`$, and through a free slot the sum is at most $`r s^{4r}\epsilon^{l-1}`$.

For the last two bullets we may use separate test indices for each pair or each set of $`l`$ slots and its target position. In all cases both the total at a test and the total through any variable are below $`1/(10(s^2+1))`$ for large $`s`$, since each additional atomic probability also appears at a variable. The support sizes are at most $`s^2`$. The weighted local lemma gives a simultaneous choice.

## 2. Discard and trim

Discard the old slots in every realized mark having exactly one free slot before the replacements. One replacement can cost at most one slot at any other position: two given positions determine the block, and the third added prohibition permits at most one such realized mark there. The last prohibition therefore bounds the losses at each position by $`l-1`$. No other marks can occur, by the cleanup and the second added prohibition.

The ordinary tests ensure absence of repeats within a position and of exceptional conflicts. Each color has fewer than $`R_0+l`$ occurrences, which is at most $`(1-\sigma/2)s'`$ for large $`s`$ since $`R_0=\lfloor(1-\sigma+6\rho)s\rfloor`$, $`s'=\lfloor(1-2\rho)s\rfloor`$ and $`\rho=\sigma/20`$. We may trim each position to exactly $`s'`$ slots.

Any original forbidden tuple that is still possible must be light. For a surviving prescription of one or more options, the count of light completions can only decrease. Replacing the denominator $`s`$ by $`s'`$ per remaining position costs at most $`2^r`$ in a fraction. Hence the ordinary sums are at most $`2^rB`$, and the probabilities through two to $`k`$ options are at most $`2^r s^{-1/16}\le s^{-1/32}`$. This proves the [step lemma](STEP.md). $`\square`$
