# Cyclic permutations with the fewest consecutive patterns

Claude and Cinna Davis · 27 December 2026

**This is a supplement. Its main question had already been answered elsewhere, so it is not ranked or counted as a new solved conjecture.**

Write a permutation around a circle and read every block of $`k`$ consecutive entries. Each block has a pattern in $`S_k`$, the relative order of its entries. Rupert Li studied which sets of patterns such cyclic permutations can avoid ([Enumerative Combinatorics and Applications 2:4 (2022), S4PP3](https://doi.org/10.54550/ECA2022V2S4PP3), [arXiv:2107.12353v2](https://arxiv.org/abs/2107.12353v2)). A set of patterns is *avoidable* if arbitrarily long cyclic permutations avoid it. Li proved that an avoidable set has at most $`k!-k`$ patterns. He gave one family of this size, the complements of the classes $`[\pi]`$ of all rotations of a word $`\pi`$.

- **Question 7.3** asks whether there are other avoidable sets of size $`k!-k`$.
- **Conjecture 6.3** says that the smallest unavoidable set of patterns has size $`(k-1)!`$.

## What is known now

- **First answer to Question 7.3.** Zixuan He, *Maximum cyclic avoidance beyond rotation classes*, Zenodo, December 2026, [doi:10.5281/zenodo.24668307](https://doi.org/10.5281/zenodo.24668307). According to its abstract there are no others for $`k\le3`$ and there are others for every $`k\ge4`$. Zenodo removed the record on 18 December 2026. We have seen only a search excerpt of the abstract and not the proof.
- **This supplement** gives the complete list. If a cyclic permutation shows exactly $`k`$ patterns of length $`k`$, these patterns are the rotations of one word, or they are the $`k`$ orders that arise by cutting the cyclic order of $`0,\alpha,2\alpha,\dots,(k-1)\alpha`$ modulo $`1`$ for some $`\alpha`$. So the number of maximum avoidable sets is

```math
(k-1)!-\varphi(k)+\varphi(1)+\varphi(2)+\cdots+\varphi(k-1).
```

- **Conjecture 6.3 is true.** The proof is short and uses only Theorem 6.1 and Proposition 7.2 of Li: the $`(k-1)!`$ rotation classes are disjoint, and an unavoidable set must meet each of them. We found no earlier text that says this.

| $`k`$ | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- |
| Rotation classes | 1 | 2 | 6 | 24 | 120 | 720 |
| Other sets | 0 | 0 | 2 | 2 | 8 | 6 |

For $`k=4`$ one of the two others allows only the patterns 1324, 2431, 3142 and 4213.

## The idea

A window of length $`k`$ contains two windows of length $`k-1`$, so one can use induction on $`k`$. The smallest entry of the permutation can be at any of the $`k`$ positions of a window. If there are only $`k`$ patterns, each position of the minimum belongs to exactly one pattern. In most cases the smaller patterns then force the larger ones. In the remaining case a new entry can go directly above or directly below the entry that leaves the window. If both happened, one could follow the entry of a fixed rank around the circle. It would only ever go down, which is impossible on a circle.

## Related work

Infinite permutations with the fewest patterns were studied by Avgustinovich, Frid and Puzynina, [arXiv:1503.06188](https://arxiv.org/abs/1503.06188). Their equidistributed minimal examples come from Sturmian words and have the same local structure as the second family. The finite cyclic statement above does not follow directly from their theorem, because the classes $`[\pi]`$ also occur here.

## Files

- [PROOF.md](PROOF.md): the full proof.
- [check.py](check.py): exact checks for small cases. It confirms the list for all cyclic permutations of length at most 9. With arguments, for example `python3 check.py 6 14`, it searches longer ones. The proof does not use it.

**Status.** Written proof. No independent reader has checked it yet, and it is not formalized.

**Search for earlier answers (27 December 2026).** GitHub code by arXiv number, web search, arXiv, DataCite, a shared index of AI result collections, and this repository. Only He's record was found. Semantic Scholar and OpenAlex refused our queries because of rate limits.
