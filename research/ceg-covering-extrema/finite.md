# Intersecting block systems at the boundary

When h = q = 1, write k = d+1. Then n = r+k, and k ≤ r. We need only 2 ≤ k ≤ 7 by the [product comparison](boundary.md). Taking complements of edges gives the following exact test.

**Test.** There must exist pairwise intersecting k-sets on n points with empty total intersection such that every (k−1)-set lies in one of them.

Indeed the empty intersection means there is no isolate. The shadow condition makes the original transversal number at least k. Some k-set is missing since n ≥ 2k and the blocks intersect, so it is exactly k. Pairwise intersection prohibits a cover by two edges, and the general bound supplies a cover by three. Conversely these conditions are necessary for exceptionality.

At n = 2k the parity example works whenever r = k ≥ 3. For n > 2k the following table records the current coverage.

| k | Witness orders above 2k | Excluded from this order onwards |
| --- | --- | --- |
| 2 | none | 5 |
| 3 | 7 | 8 |
| 4 | none | 9 |
| 5 | 11 | 12 |
| 6 | 13 | 14 |
| 7 | 15 | 17 |

This leaves just k = 7, n = 16. The first two exclusions are elementary, as shown in [the boundary argument](boundary.md#reading-the-table). For the rest the proof below uses small checked refutations.

## Why only the first excluded order is needed

Given a family at a larger order, pick two points outside a block and identify them. Keep the images of size k and take **all** one-point extensions of images of size k−1. Intersections are preserved. Every (k−1)-set lifts to one of the same size, so is covered after identification. The identified point is absent from the chosen block. Every other point was absent from some block whose image still has an extension avoiding that point if an extension is needed. Thus no common point is introduced. Repeat until the indicated order.

## Normal form for the exclusions

For the instances below, n = 2k+s with s ≥ 1, and k ≥ s+2. We may impose several blocks and nonblocks before testing satisfiability. This paragraph justifies all such restrictions.

Fix a block B. Every (k−1)-set outside B has to extend by a point of B. Regard every possible extension point as a colour of this set. For at least one B, at least two colours occur. Otherwise associate the unique colour to each block. Blocks sharing at least k−2 points have at least k−1 points outside their union. A common outside (k−1)-set extends to meet both blocks, forcing their colours to agree. The graph of blocks joined when they share at least k−2 points is connected. To see this, connect a (k−1)-subset of one block to a (k−1)-subset of any other by one-point exchanges and take a containing block at each step. A unique common colour would contradict empty total intersection.

Take a B with at least two colours. On the (k−1)-sets outside B, one-point exchanges again give two adjacent sets admitting different colours. Let A be their union, of size k, and let S consist of the s remaining points. Call the (k−1)-sets A minus a single point the rows, indexed by the omitted point. Their colour lists have at least two colours in total.

**No s+1 colours hit all the row lists.** Suppose X in B, of size s+1, hits every list. We may take X to contain at least two occurring colours. If only one occurred in X it would hit all rows by itself, and we could replace an unused colour by another occurring colour. Now consider the (k−1)-set

```math
S\cup(B\setminus X).
```

It cannot extend by a colour of X, since a row completed by a different colour in X would be disjoint from that extension. Nor can it extend by a point of A, since the row missing that point has a colour in X. This contradicts coverage.

Index the points of B from 0 to k−1 and those of A as a₀ through aₖ₋₁. Choose distinct rows and distinct colours in sequence, each new row avoiding all previously chosen colours. This is possible through s+2 choices. Label them in the order chosen, so row j has colour j and no colour less than j, for 0 ≤ j ≤ s+1.

For the **last** choice use the displayed set with X the first s+1 colours. It must extend by a point of A, because at least two colours in X already occur. The row missing that point avoids X, and can serve as the last row. This forces the displayed set with aₛ₊₁ appended to be a block.

For **s = 2**, make one more choice before the last. After labelling rows and colours 0,1, use X consisting of 0,1 and any third colour c. The same argument chooses row 2 and its colour, different from c. Then choose the last row as above. The colour c is either 3 or can be labelled 4, as k ≥ 5 in the instances using this step. Thus at least one of the two prescribed extensions by a₂ is present. This is the only additional disjunction.

## Reproducible checks

Run `python3 verify.py` in this directory. [The verifier](verify.py) uses only the Python standard library.

For seven points use the translates of the block with points 0,1,3 modulo seven. For the other witnesses, [the orbit list](orbits.txt) gives the order and hexadecimal bit mask of each representative, point zero in the low bit. At orders 11 and 13 translate every point cyclically. At order 15 translate only the first seven points, fixing the other eight. The check expands the lists, verifies block sizes, the empty common intersection and every pairwise intersection, and counts all distinct (k−1)-subsets covered.

| Order | Number of blocks | Size of shadow |
| --- | --- | --- |
| 7 | 7 | 21 |
| 11 | 66 | 330 |
| 13 | 338 | 1287 |
| 15 | 1470 | 5005 |

For an exclusion, one Boolean variable per k-set in lexicographic order indicates its presence. In addition to the normal form, put in a negative binary clause for each disjoint pair, and a positive clause for all k-sets through each (k−1)-set. The verifier reconstructs the clauses and checks [the deduction lists](certificates) without a solver. Each line gives the next clause number, its literals ending in zero, and a list of earlier clause numbers ending in zero. To infer a clause, assume every one of its literals false. Each indicated clause except the last must then have one remaining literal, which must be true. The last must be false. The final inference produces the empty clause.

The lists were obtained using CaDiCaL 2.1.2 with LRAT output, then [LRAT-TRIM](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12) to trim and independently check the traces. Deletions have been omitted. For example, `python3 verify.py 14 6` emits the input in DIMACS format. Symmetry was used to find positive examples but the verifier checks the actual expanded families.
