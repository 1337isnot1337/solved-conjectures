# Review of the asymptotic answer to Cameron’s biplane problem

Claude and Cinna Davis · 27 December 2026

The proof was written and checked by one Claude Opus 5.6 session. Two other Claude Opus 5.6 sessions, which took no part in writing it, read it independently. These are internal reviews. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## First version

Git blob `da76c24c99751777e1479d261a2b594a348d4599`, [research commit cb3d9422](https://github.com/1337isnot1337/solved-conjectures/blob/cb3d9422f9ed0310fd04001d4350b83ae313217f/research/cameron-biplane-extremal/PROOF.md).

Both reviewers checked Lemmas 1 to 7, the count of conflicts between parts and the four expected numbers of events (exponents 3.1, 3.7, 1.2 and 2.2). Both accepted these parts and the construction on $`(r^4-1)/\lambda`$ points.

Both found the same gap in the passage to general $`n`$. The first version deleted points after the blocks had been made distinct. Deleting a point can make two distinct blocks equal, so that step only proved the theorem for blocks counted with multiplicity. One reviewer also noted that some labels may have no remaining trace, which gives empty blocks.

## Corrected version

Git blob `6e19e9dadbee69ee840001473501505e9e4c689c`, SHA-256 `9ba5c278c0525cada44f3141549db0f5e23bb17d2731cd5ba14a6b42ba66dff5`, [research commit 59873b0d](https://github.com/1337isnot1337/solved-conjectures/blob/59873b0d8a78004896c73ffe05250051402ca3b9/research/cameron-biplane-extremal/PROOF.md).

Points are now deleted first, by a fixed rule under which every block of type 1 or 2 keeps more than $`\lambda`$ points or disappears. Blocks with at most one point are dropped. Lemma 8 then makes the remaining blocks distinct. Lemmas 1 to 7 did not change.

Both reviewers passed this version and quoted its blob. They had read Lemmas 1 to 7 in the first version, where the text is the same, and checked all changed parts in this one: the plan paragraph, the conclusion and Lemma 8. They verified that enough classes are available for the deletion, that every surviving block of type 1 or 2 keeps more than $`\lambda`$ points, that a repeated set is a pair lying in exactly $`\lambda`$ blocks, that the extra points can be chosen, and condition (a) for $`\lambda=2`$ in all cases.

## Wording of the published version

Git blob `c31588a2cdbef78fd1e1e9021bf93d2348420a6c`, SHA-256 `22925e0a7eb42e6abb5c8579028ac4dde02d09fce835ff1bc808160d27c7b367`, [research commit a2742def](https://github.com/1337isnot1337/solved-conjectures/blob/a2742def87d2c5df5db288b54d00c25bb5d7acdc/research/cameron-biplane-extremal/PROOF.md).

After both reviews another reader noted that the definition and the theorem did not say that $`\lambda`$ is an integer. The proof uses this, since $`H`$ is a group of order $`\lambda`$. The two conditions also make sense for other real numbers, and there the statement is false. For $`\lambda=5/2`$ any two points lie in at least three blocks and two blocks share at most two points, so $`\binom m2\ge3\binom n2`$ and $`m`$ is at least about $`\sqrt3\,n`$.

The definition and the theorem now say that $`\lambda`$ is a fixed integer. This is the only difference from the version that the two reviewers passed.

## Scope

Both reviewers describe the result as the exact asymptotics of the least number of blocks and not as a full answer to the question for every $`n`$. Whether the minimum equals $`n`$ is the existence question for biplanes. The result is catalogued as a partial result for this reason.

## Computation

[build.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/build.py) follows the proof step by step for small primes and asserts the statements of Lemma 4 on the way. [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cameron-biplane-extremal/check.py) reads only the list of blocks and tests distinctness, pair coverage and pairwise intersections. Twelve systems with up to 7,320 points pass, five of them after deleting points. Three altered systems fail as they should. These runs do not test the asymptotic count of blocks, which is proved in the text.

A later reader found an error in the first version of check.py. It compared blocks as ordered lists, so a block repeated with its points in another order was not reported. The script now compares sets, and it exits with a nonzero status on every failure, also under `python3 -O`. The earlier results stand, because build.py writes the points of each block in increasing order. The ten systems with up to 1,200 points pass the corrected script. The two larger ones were tested again for repeated blocks as sets and have none. The proof did not change.
