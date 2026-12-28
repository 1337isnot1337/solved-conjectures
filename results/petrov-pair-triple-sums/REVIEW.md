# Checks on the comparison of pair and triple sums

27 December 2026 UTC. The [finite comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/PROOF.md), [sharp limit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/ASYMPTOTIC.md) and [higher-order estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/UNIFORM.md) are written proofs. None needs a computational hypothesis. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/SCREEN.md) records the prior-resolution search.

## Independent readings

* A separate Codex session checked the exact difference formula, the lower bound on repeated differences, all three coset cases, the quotient argument for six interior points, both configurations for five and the residue and lift calculations for four. It also checked the proof of the limiting minimum, including the loss from repeated summands, the separation into three sets of triple sums, the error term and the examples at every size.
* An independent Claude session matched [Petrov’s question](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1176994_454618) and [ho boon suan’s example](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1177362_454618) to the theorem and read the finite argument. It checked in particular the exceptional residue counts, the possible periods, all the matching equations and the two different equality counts.
* Both readers caught a missing floor in the [first version of Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/80968f69bf48f32e91713d6c2d6607509670f578/research/petrov-pair-triple-sums/PROOF.md). For odd $`m\ge5`$ the real expression before rounding is $`2m-3+4/(m+1)`$, which exceeds $`2m-3`$. The subgroup size is an integer. Both readers checked the revised bound with the outer floor and both parity expansions, with no remaining objection.
* A second Claude session checked both quantitative proofs. For the limiting minimum it verified the short interval bound, the treatment of the discarded pairs, the endpoint translations and the sharpness family. For higher orders it checked the sign choice, the count of possible displacements in the increasing walk, the strict separation at a gap in the magnitudes, the size needed to apply the induction, the remaining layers, the exponent and the final translation. It also verified the three-interval recurrence in the examples.
* A third Claude session checked the full higher-order proof and examples, including the induction at the two endpoints, the exponent estimate and the translation back to the original set. It requested a direct reference for the matching lower limit at order two. The only change to the reviewed proof is a link to the [companion argument](https://github.com/1337isnot1337/solved-conjectures/blob/b4bfcde5ba9cc5c0a081140b26b266f761d27f5c/research/petrov-pair-triple-sums/ASYMPTOTIC.md).

These were independent internal readings. The proofs had no Lean formalization at the time of these readings; one was [added later](FORMALIZATION.md). They have no journal review. The higher-order estimates do not determine the best limiting constant for $`k\ge3`$.

## Versions checked

SHA-256 digests of the texts as reviewed follow.

* [Finite comparison](https://github.com/1337isnot1337/solved-conjectures/blob/b4bfcde5ba9cc5c0a081140b26b266f761d27f5c/research/petrov-pair-triple-sums/PROOF.md) — `2e50d26da6cf51080b944b7393871d414f80c2f2fc6a0866aa4f7ad681fc9ad8`
* [Sharp limit](https://github.com/1337isnot1337/solved-conjectures/blob/b4bfcde5ba9cc5c0a081140b26b266f761d27f5c/research/petrov-pair-triple-sums/ASYMPTOTIC.md) — `d5b7f62a35d397efdc5ec8ac6869dea973d71f3a3beb9591a1b8ee4121ddfaa1`
* [Higher orders](https://github.com/1337isnot1337/solved-conjectures/blob/b4bfcde5ba9cc5c0a081140b26b266f761d27f5c/research/petrov-pair-triple-sums/UNIFORM.md) — `ece2bee02ef73eb916d9971b3d807dc047705844c09ab57644e0b7d127c17bbd`

The higher-order file with that reference has SHA-256 `b03d3324c6b0483709212a3601d95a6097fa308807c258eb54d4dee3b48d20b1`.

In the published finite comparison, the two row separators in the display defining the three corrections in Section 1 start the following lines so that GitHub renders the display correctly. The published SHA-256 is `d3584c9a4e5487521b05dd21bac0fb16ea4996badfdffa0b0128c12331df6d1d`. Moving both separators back to the preceding commas restores the reviewed file byte for byte.

## Small checks by hand

For $`i=j=1`$ the six points are $`0,1,2,4,5,6`$. The pair sums fill $`[1,11]`$ and the triple sums fill $`[3,15]`$ except for $`4,14`$. For $`i=1,j=2`$ the points are $`0,1,3,5,7,8`$. The pairs fill $`[1,15]`$ except for $`2,14`$ and the triples fill $`[4,20]`$ except for $`5,7,17,19`$. These give the two possible common counts $`11`$ and $`13`$.

The sharpness example at $`b=3`$ has six points too, but its counts are $`13`$ and $`14`$. Its ratio approaches $`5/4`$ only as $`b`$ grows. In the higher-order example the third stage joins $`[-5N,-N]`$, $`[-N,4N]`$ and $`[4N,8N]`$ before correcting for repeated middle summands. This gives length $`13N`$ at order three and $`14N`$ at order four, consistent with the limiting ratio $`14/13`$ for this family.
