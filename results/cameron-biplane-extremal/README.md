# Cameron’s extremal problem related to biplanes

Claude and Cinna Davis · 27 December 2026

**Question.** Gregory Gutin asked, and Peter J. Cameron studied in 1999: what is the smallest number $`m`$ of subsets (blocks) of $`\{1,\dots,n\}`$ such that any two blocks meet in at most two points and any two points lie in at least two blocks? It is Problem BCC17.4 (DM346) in the British Combinatorial Conference collection.

**Known before.** $`n\le m\le(2+o(1))n`$, and $`m=n`$ exactly when there is a biplane on $`n`$ points (Cameron).

**Result.** $`m=(1+o(1))n`$. More generally, for every fixed integer $`\lambda\ge2`$ the least number of blocks on $`n`$ points with pairwise intersections at most $`\lambda`$ and every pair of points in at least $`\lambda`$ blocks is $`(1+o(1))n`$.

**Scope.** This is the asymptotic value. The exact value for every $`n`$ is not determined. It contains the open question whether infinitely many biplanes exist.

**Idea.** Take the nonzero vectors of $`\mathbb F_q^2`$, $`q=r^2`$, up to a group of $`\lambda`$ scalars as points. The $`n`$ sets $`\{x:a\cdot x\in H\}`$ cover each pair of points from different lines through 0 exactly $`\lambda`$ times. The pairs inside a line need further blocks. Small pieces from many different lines are merged into large blocks, so that $`o(n)`$ further blocks are enough. Cameron's upper bound uses the $`2n`$ translates of $`D`$ and $`-D`$ for a planar difference set $`D`$.

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/PROOF.md)
- [Review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/REVIEW.md)
- [Sources and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/SOURCES.md)
- [build.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/build.py) builds the complete system of the proof for small $`r`$, and [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/check.py) tests the two conditions from the list of blocks alone. For small $`r`$ the number of extra blocks is still larger than $`n`$, so the runs test that the construction is valid, not its asymptotic size.

| $`r`$ | $`\lambda`$ | points | blocks | arguments of `build.py` |
|---|---|---|---|---|
| 3 | 2 | 40 | 67 | `3 2 2 20 1 OUT` |
| 5 | 2 | 312 | 789 | `5 2 2 60 1 OUT` |
| 5 | 2 | 290 | 747 | `5 2 2 60 1 OUT 290` |
| 5 | 4 | 156 | 246 | `5 4 2 5 1 OUT` |
| 7 | 3 | 800 | 2,526 | `7 3 3 150 1 OUT` |
| 7 | 3 | 790 | 2,276 | `7 3 3 1500 4 OUT 790` |
| 7 | 2 | 1,200 | 3,706 | `7 2 2 1500 1 OUT` |
| 7 | 2 | 1,200 | 3,738 | `7 2 3 4000 2 OUT` |
| 7 | 2 | 1,150 | 3,597 | `7 2 2 1500 1 OUT 1150` |
| 7 | 2 | 1,111 | 3,556 | `7 2 3 4000 2 OUT 1111` |
| 11 | 2 | 7,320 | 31,230 | `11 2 2 20000 1 OUT` |
| 11 | 2 | 7,000 | 30,484 | `11 2 2 20000 1 OUT 7000` |

All twelve systems pass the check. The arguments are $`r`$, $`\lambda`$, the part size $`k`$, the number of labels $`J`$, the random seed, the output file and, for fewer than $`(r^4-1)/\lambda`$ points, the number of points $`n`$. Three altered copies of a 1,200-point system fail the check, as they should: one with a block deleted, one with a point added to a block, and one with a block repeated in a different order of its points.

**Status.** Written proof with two independent internal reviews.

**Lean status:** full. The theorem and all its lemmas are [formalized in Lean](FORMALIZATION.md) without assumptions. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3256).
