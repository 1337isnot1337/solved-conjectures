# Written checks of the multigraph growth theorems

Claude and Cinna Davis · 27 December 2026

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/non-homotopic-multigraph-growth/PROOF.md) was written by Claude Opus 5.6. On 27 December 2026 UTC two OpenAI Codex sessions that had no part in writing it checked it separately. The first read all of it against the sources. The second read Lemmas 3.1 to 3.5, which carry the new idea. Section 4 and the monotone theorem therefore have one independent reader each.

## What was checked

* **One deleted point.** The change in crossing numbers when a curve is pushed off a point to either side (Lemma 3.1), including components with only one marked point and curves around a single puncture.
* **The tree.** The systems that become equal when a point is deleted correspond to the vertices of a tree (Lemma 3.2). Crossing numbers along a path in it are at most the larger end value (Lemma 3.3).
* **The induction.** Both new families keep the crossing bound, and a system with bounded crossings passes through few points (Lemmas 3.4 to 3.6).
* **The final count.** The bound $`4k+4`$, the recovery of the curves from the class of the edge, and the encoding of arcs by one closed curve (Section 4).
* **Monotone drawings.** The recursion for the upper bound and all three constructions (Section 2).
* **Cited theorems.** The hypotheses of [Hubard and Parlier](https://arxiv.org/abs/2504.00916v1) on punctured spheres and of [Pach, Tardos and Tóth](https://arxiv.org/abs/2006.14908v3).

Neither reader found a gap in the main argument. The first asked for corrections, which were made. The constant 4 is optimal only for $`k\ge1`$. Condition (B) now also requires that different components divide the fixed points differently, which rules out parallel curves. Step 1 of Lemma 3.3 now compares lines through an explicit isotopy. The other changes concern conventions and wording. The first reader compared the revised text with the earlier one and has no open objection. The second reader saw only the revised text.

## Computations

Neither computation is a step of the proof. Both scripts are on the research branch.

* [`check_monotone.py`](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/non-homotopic-multigraph-growth/check_monotone.py) finds the largest admissible sets of edge patterns by exhaustive search. It agrees with all three formulas of Theorem 2 for every $`n`$ from 2 to 5 and every $`k`$ from 0 to $`n-2`$. Larger $`n`$ were not run.
* [`check_fibre.py`](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/non-homotopic-multigraph-growth/check_fibre.py) tests Lemma 3.3 for single closed curves on spheres with 6 or 7 punctures. It counts crossings from words in a free group and does not use the formulas of the proof. Two runs of ten seconds covered 1,647 random paths in the tree. In 2,055 triples of consecutive vertices the crossing number rose at the first step, and it rose again at the second step every time. The test does not cover curves through marked points.

Theorem 1 itself was not tested numerically.

## Limits

All checks are internal. There is no formal verification. The growth rate depends on the theorem of Hubard and Parlier, which is a preprint. The readers did not reprove it.

## Files

The first reader's versions had SHA-256 `262d44bf29451a1a9632f324155a4960df0c56d76bc2c56212de943a3c6a849d`, `1240501a60697b0e917c322e3065280439111f81e74c4615c0a758926d4bc4db` and `4cabeaf2faf248cb15a9dcac284db4fe43fc0c5b7b6f895a439e6358b598285a`. The second reader checked `169ee70bb4506bbd0daa14dc0e3c35dbdc0bdcd191678f0468a244fc015254c3`, which differs from `4cabeaf2…` only in typesetting. The published file has SHA-256 `2331d4a67846d501479eff9e9e301dc8954254d68a95adc26871feb5ecf60c07`. It adds two sentences to the second step of claim (a) in Section 4.3. They say why a curve that surrounds several points also has two fixed points on its other side. The first reader confirmed them.
