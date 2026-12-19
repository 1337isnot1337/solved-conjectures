# Intersecting blocks at the boundary

For h = q = 1, write k = d+1. Then n = r+k and k ≤ r. By the [product comparison](boundary.md), only 2 ≤ k ≤ 7 can matter. We prove the following exact test for those k.

An exceptional system exists if and only if there are pairwise intersecting k-sets on n points with empty total intersection covering every (k−1)-set. Indeed, take block complements as the original r-edges. The empty intersection means there is no isolated point. Covering every (k−1)-set makes the original transversal number at least k. Some k-set is missing since n ≥ 2k and the blocks intersect, so it is exactly k. Pairwise intersection prohibits a cover by two edges, and the general bound supplies a cover by three. These conditions are necessary by the same argument in reverse.

At n = 2k the [parity construction](boundary.md#the-divisibility-obstruction-giving-examples) works whenever r = k ≥ 3. Above 2k the complete list is as follows.

| k | Orders admitting the block family above 2k | Impossible from |
| --- | --- | --- |
| 2 | none | 5 |
| 3 | 7 | 8 |
| 4 | none | 9 |
| 5 | 11 | 12 |
| 6 | 13 | 14 |
| 7 | 15 | 16 |

## Reduction to the first impossible order

Given a family at a larger order, identify two points outside a block. Keep the images of size k and take all one-point extensions of images of size k−1. Intersections are preserved. Every (k−1)-set lifts to one of the same size, so it is covered after identification. The identified point is absent from the chosen block. Every other point was absent from some block whose image still has an extension avoiding that point if an extension is needed. Thus no common point is introduced. Repeat until the indicated order.

The first two exclusions follow from the [elementary pair and triple arguments](boundary.md#reading-the-table). For the last three we give a uniform counting argument.

## The colour count

Let n = 2k+2. Suppose 5 ≤ k ≤ 7. Take an inclusion-minimal transversal T of the **blocks**. Such a set has at most k points if we start with a block and remove redundant points. It has at least two since the total intersection is empty. Let U be its complement. Give each (k−1)-set in U all the colours in T by which it extends to a block. Every list is nonempty because T meets all blocks. Every point of T is used because T is minimal.

First take a (k+1)-set J in U whose lists together contain at least two colours. Such a J exists since two (k−1)-sets in U can be joined by successive one-point exchanges. Either a single list has two colours or one encounters a change of colour along the way. Call the union of lists on J its palette, of size m. Call the k-subsets of J its rows.

**Every pair of palette colours is missed by some row.** Given two such colours x,y, take the k−1 points outside J and outside the pair. This set must extend to a block. The extension cannot be x, since a block obtained by adding y to a (k−1)-subset of J would be disjoint. Likewise it cannot be y. Thus it extends by a point z of J. The row omitting z now misses x and y, or a block in this row completed by one of them would be disjoint.

**Every row sees at least four colours.** First, a row seeing only one colour would force that colour on every row, because any two rows share a (k−1)-set. This contradicts the preceding pair property. If a row R sees two or three colours, put all of them in a three-set X outside R, padding if necessary. The k−1 points outside both R and X must extend to a block. They cannot extend by an element of X since R has at least two different colours. Nor can they extend by any z of R, since R minus z has an extension in X. This contradicts coverage.

Counting the missed pairs gives

```math
\binom m2 \le (k+1)\binom{m-4}{2}.
```

This is impossible for 4 ≤ m ≤ 6, since even at m = 6 the right side is at most eight and the left side is fifteen. Thus k = m = 7 and T has seven points. This proves both the k = 5 and k = 6 exclusions. It also shows that **every block** for k = 7 is itself a minimal transversal, since the argument applies to any minimal transversal contained in it.

Now take any block as T. Its complement has nine points. Every eight-subset of this complement has all seven colours. Indeed if one eight-subset had just one colour, every other one would share a monochromatic seven-subset with it. The row argument rules this out for any eight-subset with at least two colours, and one such subset exists.

Two blocks cannot share six points. Otherwise take the first as T and let J be the eight points outside their union. Every extension of a six-subset of J must meet both blocks with the single added point, leaving only six possible colours. Hence each six-set occurs in exactly one block. Fix any five points. The blocks containing them would pair up the eleven remaining points, an impossibility. This finishes the exclusion at 16 points.

## The nine-point check

For four-sets covering triples on nine points, take a block 0123. A triple disjoint from it must extend by a point of it, so we can take 0456 as another block. Some block G avoids 0. It meets both 123 and 456. After interchanging these triples if necessary, the two intersection sizes are (1,1), (1,2), (1,3) or (2,2). Points within each of 123, 456 and 78 can be permuted freely. Thus one representative per case suffices.

The function `nine` in [the verifier](verify.py) exhausts these four cases. It keeps the uncovered triples and the blocks meeting all blocks selected so far. At each step choose an uncovered triple with the fewest available extensions and try each extension in turn. Any completing family must use at least one of them. Each choice removes at least this triple, so the recursion terminates. A branch succeeds exactly when no triples remain. No branch succeeds in any of the four cases.

## Constructions and replay

The block families at orders 7, 11, 13 and 15 are specified by the representatives in [the verifier](verify.py). A hexadecimal digit denotes a point, starting at zero. For the first three orders take the images under maps x ↦ ax+b modulo the order, with arbitrary b and with a from the indicated list. At order 15 use two copies of the seven residues, labelled 0 through 6 and 7 through 13. Act on these independently by maps x ↦ ax+b modulo seven with a in the set of 1,2,4. Fix point 14.

| Order | Multipliers | Representatives | Blocks | Covered subsets |
| --- | --- | --- | --- | --- |
| 7 | 1 | 1 | 7 | 21 |
| 11 | 1,3,9,5,4 | 2 | 66 | 330 |
| 13 | 1,3,9 | 15 | 533 | 1287 |
| 15 | 1,2,4 on each copy | 11 | 1435 | 5005 |

Run `python3 verify.py` in this directory. Only the Python standard library is needed. The verifier expands the representatives, tests the block sizes, empty common intersection and every pairwise intersection, and counts the distinct (k−1)-sets covered. It also checks the nine-point exclusion and the short parameter table. Symmetry restricted the search for examples only. The required properties are checked on the expanded families.
