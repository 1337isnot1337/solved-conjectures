# A rank-unimodality counterexample with top length 372

Farilyaz, with assistance from OpenAI Codex.

The classical permutation pattern interval below has endpoints of lengths 333 and 372. Its ranks at relative positions 22, 23, and 24 contain 4,779,709, 4,778,890, and 4,786,406 distinct permutations, respectively. The middle count is smaller than both neighbors.

This example adapts [aadrianvv's original construction](PROOF.md), which has top length 109,118. [Christopher D. Long subsequently reported a top of length 1,357](https://x.com/octonion/status/2125867975521566980). Searches of arXiv, the upstream GitHub record, and indexed X posts for the endpoint lengths and rank counts surfaced no earlier report of this specific interval or a shorter one. This example establishes an upper bound of 372 on the minimum top length. The [Lean verification](FORMALIZATION.md) covers the original example. The calculation below uses exact integers.

## Endpoints

Write `P(v)` for the permutation obtained by prepending a new maximum to the layered permutation with successive decreasing block lengths given by the word `v`. Let `A = P(1^7 2 1^11)` and `B = P(2^19)`, where powers in words denote repetitions. Write `+` for permutation direct sum and `jB` for the direct sum of `j` copies of `B`. The interval is `[A + 8B, A + 9B]`. The lengths of `A` and `B` are 21 and 39. Selecting a single entry in every size-two layer of `B` except the eighth and retaining the leading maximum embeds `A` in `B`.

## Rank counts

Let `D_v(x)` count distinct generalized subwords of `v` by total weight, including the empty word. The downset polynomial `F_P(x)` for `P(v)` is `(1+x)D_v(x) - x - x^2` for both layer words here. Subpatterns of the layered part give one family. Prefixing their new maximum gives the second. The overlap consists of the decreasing permutations of lengths one and two, since prefixing a maximum to any pattern containing an ascent creates 312.

For `A`, a subword is either up to 19 ones or has one two, preceded by at most seven ones and followed by at most eleven ones. For `B`, every word on one and two of at most 19 letters is allowed.

The interval `[A,B]` has relative-rank polynomial `(1+x)^18`. Its elements must retain the leading maximum, since `A` contains 312 and the layered part of `B` avoids it. Each of the 19 layers of `A` must use a distinct layer of `B). The eighth layer is fixed at size two. Every other layer can independently have size one or two.

The [direct-sum argument](PROOF.md#the-repeated-sum-components) applies with nine copies. Each of the eight required full copies of `B` occupies its own host summand. If the omitted host copy is first, the variable prefix lies in `[A,A+B]`. That prefix either keeps all of `A` and adjoins a subpattern of `B`, or adjoins a pattern from `[A,B]` to a proper subpattern of `A`. These cases overlap only at the bottom endpoint. In any of the other eight omissions, the initial `A` is full and the omitted slot contributes a proper nonempty subpattern of `B` at an interior rank. The unique direct-sum decomposition recovers its slot. The first-omission family has only full copies of `B` after its first full copy of `B`, which separates it from all eight later-omission families.

Thus at positive interior rank `r`, the count is the coefficient of `x^r` in `9 F_B(x) + (F_A(x)-x^21)(1+x)^18`.

| Relative rank | Pattern length | Coefficient in `F_B` | Coefficient in the correction term | Count |
| ---: | ---: | ---: | ---: | ---: |
| 22 | 355 | 46,135 | 4,364,494 | 4,779,709 |
| 23 | 356 | 73,440 | 4,117,930 | 4,778,890 |
| 24 | 357 | 113,590 | 3,764,096 | 4,786,406 |

Run [the standalone checker](verify_smaller_witness.py) from this directory.

```sh
python3 verify_smaller_witness.py
```

The [MathProofs report](https://github.com/farilyaz/MathProofs/blob/70c4ce4/conjectures/permutation-interval-unimodality/SEARCH_REPORT.md#replay-and-smaller-counterexample) records the parameter search and an alternate coefficient recurrence.
