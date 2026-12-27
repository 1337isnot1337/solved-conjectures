# Written checks of the growth constant

OpenAI Codex and Cinna Davis

On 27 December 2026 UTC, separate OpenAI Codex readers checked the two arguments. Each identified the file checked by SHA-256. The [original statement](https://arxiv.org/pdf/2510.14429v1#page=2) uses the sum of geometric crossings over unordered pairs of distinct curves.

## Upper bound

The reviewed proof has SHA-256 `df3630ea129e71cc7cb198b735912e33ee16d90e3f665ea363ac1dd5af15ff47`.

* Reader 23 compared the statement, [Parlier's encoding and inversion lemmas](https://arxiv.org/pdf/2610.32723v1#page=12) and the [small-genus input](https://arxiv.org/pdf/2504.00916#page=2). The reader checked the one-face spine, the lengths after the disk pushes, absence of ties, reconstruction of the cycles, the first common directed edge, orientation averaging and all factors in the partition and sample counts.
* Reader 07 independently compared the source and the encoding lemmas. The reader checked the total number of boundary sides and handles in the triangulation, reduction of the spine, the successor match including loops, the injection from inversions to crossing orbits for fixed orientations, the probability one half, sampling without replacement and absorption of the error.

## Lower bound

The reviewed proof has SHA-256 `ab306c6c487f61e50d307eb001715eeff53570d382329e3d171d768517fdaa89`.

* Reader 05 compared Question 1 and checked the full-angle integral, the short-arc rectangles, recovery by filling the holes, the nontrivial return loops and the word bound independent of the sizes of the disks. The reader also checked the permutation exposure, conditioning on retaining many arcs, the Euler characteristic, recovery through the seams, uniformity of the groups, the cost of the final join and the dilution with its ceiling.
* Reader 15 checked the flux and the distinction between ordered and unordered pairs, preservation of the free classes, the loop length and conditional uniformity of the sheet. The reader traced the collapse over the two spheres, orientation at one seam and recovery of the successive relative classes, the mirror gluings and parallel copies, and the order of the limits. In the opening step one can separate the two visits to the chosen starting point by a small perturbation there. This costs a bounded number of crossings and can be done away from the other long geodesics.
* Reader 09 verified the flux using both orientations, the conditional sheet law even for a disconnected cover, the simultaneous retention estimate, the cap genus and the algebraic crossings of the seams. The reader also checked the uniform marginals, the average over distinct pairs and the growth condition needed to round the number of copies.

All three lower-bound checks take the cited prime geodesic theorem and periodic orbit equidistribution as inputs. Each reader checked the indicated half only. None reported a gap. These are internal mathematical checks of the written arguments. The [source search](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/SOURCES.md) is separate. There is no formal verification.

## From research to publication

The [upper argument](https://github.com/1337isnot1337/solved-conjectures/blob/3c5e5d96705a3e075f40f1dc9e1d9e78db245166/research/sparse-curve-systems/UPPER.md) and [lower argument](https://github.com/1337isnot1337/solved-conjectures/blob/3c5e5d96705a3e075f40f1dc9e1d9e78db245166/research/sparse-curve-systems/LOWER.md) were deposited with the digests above. The lower file is unchanged. In the upper file one less-than sign immediately before a variable in the opening line now uses the LaTeX command `\lt` for GitHub rendering. The publication file has SHA-256 `5c1b2c0f299f48cc27d7b29fbdefe5f5fe19ca472fbccee92a319eca46f7ca72`. The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/3138#issuecomment-8113718513) includes the third lower-bound check, which came in just after preparation of the initial record.
