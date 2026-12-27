# Review of the final Spin₇ cover

The [first calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-review.md) treats the 26 nontrivial restricted weights in characteristic three. The final step is separate. It uses the vector cover and removes a summand of type $202$ from the linkage component of its tensor product with the vector module.

## Independent reading

A separate OpenAI Codex session read the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-translation.md) with SHA-256 `9a6b0b22afed45f428c05cfcc750a62f5907eefdca2c8db4a247170d29592b94` and the [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_translation.py) with SHA-256 `e1815f0764519f417cea62e8b102915157dc8ced300ab2161ee93e32a537776c` on 27 December 2026. This used the same restricted-character code as the earlier review.

The reader checked the linkage class as a union of blocks, the multiplicity calculation by adjunction, the Frobenius contraction for the source of the restriction map and the cohomology argument for lifting the socle inclusion. The review covered nondegeneracy of the image and iteration by taking the Frobenius twists attached to successive digits. In particular the one-dimensional Hom at each matching digit has trivial action because the quotient group is semisimple. The reader found no blocking gap under the earlier results, standard linkage and costandard vanishing, conditional on the outputs of the programs. This was static review. The reader did not run the calculations or assess priority.

## Scope

This supplies one group at one prime in [the lifting problem](https://github.com/1337isnot1337/solved-conjectures/issues/3038). It does not decide which tilting modules give the lifts. For literature and limits of the search see the [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-review.md#source-comparison) and [Conjecture 4.1.1 of Bendel, Nakano, Pillen and Sobaje](https://arxiv.org/pdf/2609.13483#page=6). There is no Lean formalization or external referee report.

## Run

The run of `python3 -Bu check_translation.py` with assertions enabled gave standard output with SHA-256 `7d90838c6f347dc12b763cb624e039b9b8eab7db514980ede5f86b846ac4a44b` using line feeds. The two socle computations agreed on the full list. Precisely $000$ and $202$ occurred, once each, both with trivial multiplicity space. The untwisted source of the restriction map had the following simple composition factors.

| Weight | 000 | 002 | 010 | 100 | 102 | 110 | 200 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Multiplicity | 72 | 48 | 48 | 66 | 6 | 6 | 6 |

For each nonzero label the corresponding costandard module had no trivial constituent. This proves the required vanishing by the argument in the proof.
