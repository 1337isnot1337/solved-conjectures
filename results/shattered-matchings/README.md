# Every maximal intersecting family shatters a matching of size about n/3

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3328)

Take $`n`$ points and a family of subsets in which any two sets meet. Suppose the family is *maximal*, so no further set can be added. A *matching* is a collection of disjoint pairs of points. The family *shatters* the matching if, however one point is chosen from each pair, some set of the family contains exactly the chosen points among all points of the pairs.

Frankl and Pach asked how large a shattered matching can be guaranteed in every maximal intersecting family ([Problem 15](https://arxiv.org/pdf/2005.04880v1#page=10), Moscow J. Comb. Number Theory 10(1), 2021).

**The guaranteed size is $`(1/3+o(1))n`$.** If the pairs are replaced by disjoint sets of $`r`$ points, for a fixed $`r\ge2`$, it is $`(1/(2r-1)+o(1))n`$. More precisely, it is at least $`\lfloor n/(2r-1)\rfloor`$, and the error term in the upper bound is a smaller power of $`n`$.

## Why one third

*Lower bound of $`\lfloor n/3\rfloor`$.* If a matching of size $`k`$ is not shattered, then the family contains a set of $`k`$ points, one from each pair. If $`n\ge3k`$, a second matching fits into the remaining points. If it is not shattered either, the family contains two disjoint sets, which is impossible.

*Asymptotic upper bound.* We need a family that contains, for each matching of size slightly above $`n/3`$, one point from each pair. Order the points at random and choose the larger point of each pair. Among the highest points, a typical matching covers slightly more than two thirds of the points and almost all of these are chosen. A second matching that uses a different order chooses about half of its points there, which is slightly more than one third. Together this is more than everything, so the two chosen sets meet.

Some matchings are not typical for a given order. So the proof uses many orders. Each matching has only a few orders that are bad for it, and a tournament on the orders picks one that avoids all conflicts.

## Families of sets with n/2 points

Frankl and Pach first studied maximal intersecting families of sets with exactly $`n/2`$ points. For even $`n\ge28`$ they proved in [Theorem 2](https://arxiv.org/pdf/2005.04880v1#page=2) that the guaranteed size is between $`n/4`$ and $`\frac n2-\frac12\log_2n+1`$, and asked to close the gap. The lower bound holds for every even $`n\ge4`$. At $`n=2`$ a maximal intersecting family consists of one singleton, so it cannot realize both choices from the only pair. The guarantee is zero.

The same method gives the upper bound $`(2/7+o(1))n`$. This is a [partial result](SLICE.md). The gap between $`1/4`$ and $`2/7`$ stays open, and so does their Problem 16, which asks the same for $`r`$-element sets.

## Two smaller questions from the paper

A [separate note](SEPARABLE.md) settles two counting questions.

- Frankl and Pach call a family *$`t`$-separable* if some $`t`$ points can be told apart in both directions, pair by pair, by sets of the family. They ask to close the gap in their bounds for the number of sets that forces this. Dilworth's theorem gives the exact number, which is one more than the product of the numbers $`\lfloor(n+i)/(t-1)\rfloor+1`$ for $`0\le i\le t-2`$.
- Their Problem 17 was already answered by a theorem of Füredi and Quinn from 1983. The note says how and gives a short proof.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3683) with Claude Opus 5.6.

**Lean status:** full. The numbered results of the proof and both notes are [proved in Lean](FORMALIZATION.md). The gap for $`n/2`$-element sets stays open.

The [main proof](PROOF.md), the [proof for n/2-element sets](SLICE.md) and the [note](SEPARABLE.md) are written and have passed [independent internal reviews](REVIEW.md). A [finite check](check_small.py) tests the shattering criterion and the lower bound on every maximal intersecting family for $`n=2`$ through $`6`$, and the formulas of the note on all families for $`n=2`$ through $`4`$. It does not test the asymptotic upper bounds, which concern large $`n`$. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/shattered-matchings/check_small.py
```
