# Scope and checks for the simultaneous bound

**12 December 2026.** [Proof](SIMULTANEOUS.md) · [Finite checks](check_simultaneous.py) · [Issue 1498](https://github.com/1337isnot1337/solved-conjectures/issues/1498)

## What the result says

Fix a sufficiently small positive fraction $`\delta`$ first. The construction uses **one** coloring for all starts, all lengths $`m\ge\delta^{-100}`$ and all positive common differences at most $`\delta^{-cm}`$. It gives an absolute constant $`c>0`$, with no claim that it matches the leading constant in the earlier [finite result](PROOF.md). The cutoff power is not optimized. It does not answer whether for *fixed* $`\delta`$ one can defeat every exponential forcing bound.

For the primary formulation, [Erdős, 1980, pp. 90–91](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=2) counts the terms in the more frequent class. [Erdős and Graham, 1979, printed p. 331](https://users.renyi.hu/~p_erdos/1979-07.pdf#page=7) describe one class exceeding the other and print a strict signed inequality without absolute value in the display. We bound both signs, so the construction also avoids a strict one-sided excess above the stated discrepancy bound. The primary survey PDF hashes in that order are

```text
e2280c6cbba6bfecedb5c5134ce827c59695dccd7f3377d42658cbc30b8db3cf
298bf0af9cae3cf23c8a9c66ab139fa417af7f1f52250493cc66fd3e553fe42a
```

The [earlier source screen](CHECKS.md) and the [Cohen screen](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/README.md#search-record-december-11-2026) describe the two starting points. The uniform conclusion at a fixed positive minority is different from a guarantee of $`k^{9/10}`$ terms in a block of length $`2k`$. The [September OpenAI paper](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) solves the monochromatic problem. The binary coding, refined cuts and sparse changes there underlie the approach. The simultaneous grids, box geometry and outer local lemma come from the [repository proof for Cohen's question](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/PROOF.md). The changes here enable a constant probability of a change and ensure the stronger conclusion on a positive fraction of disjoint blocks.

The [December 12 search](https://github.com/1337isnot1337/solved-conjectures/issues/1498#issuecomment-7649018595) also checked the combination of common difference, Cohen, fixed minority, proportional discrepancy and almost-monochromatic progressions. It found no earlier proof of this simultaneous bound or resolution of the fixed-interior question. Coverage is bounded. OpenAlex was rate limited, Ulam returned 404, direct Wikipedia access returned 403, and some checks used indexes or capped search results.

## Author checks

- At the first level the rounded input is exact. All arguments using the small rounding error work there with error zero. The target range starts at step one.
- The low-level period count uses **key** periods. It is independent of the periods of the dilated labels. For short returns, the actual key words and equality patterns suffice when we quantify over every assignment to the distinct tuples.
- In the few-label argument we first condition on the other levels. We do not condition on the event bounding positive keys. The two failure bounds are added. First occurrences suffice without assuming independence at repeated positions.
- The entropy calculation on a block for the intermediate levels charges a constant contribution only $`O(\log(1/p))`$ times. For the larger levels the estimate counts changes on the whole word before restricting to disjoint blocks. Counting the larger levels separately inside each block would lose the needed uniform bound.
- The local lemma counts tests through a specified tuple. It does not pay for every possible value of the inactive tail. Pointwise convergence preserves each finite condition, including those at negative starting points.

Run `python3 -I -O -B check_simultaneous.py` in this directory. Exact integer checks cover 810 first-grid paths, including 30 with repeated keys, and 7,808 paths across nested grid boundaries. They use small illustrative grids. The earlier `python3 -I -O -B verify.py` check here still passes. The [upstream grid checker](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/verify.py) passed on 4,400 words including 60 cut crossings. None of these finite checks certifies the asymptotic probability bounds.

This is a written partial result with author checks. There is no independent mathematical review, external refereeing or Lean verification.
