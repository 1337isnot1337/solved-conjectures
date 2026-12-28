# Intersecting families with distinct set sizes can exceed every multiple of √n

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3270)

Fix a fraction $`\theta`$ strictly between 0 and 1. In a *hierarchically closed $`\theta`$-intersecting family*, any two sets, and any three sets, meet in exactly $`\theta|A|`$ points for one of the sets $`A`$ involved. Suppose also that no two sets have the same size. How many sets can there be on $`n`$ points?

Balachandran, Bhattacharya, Kher, Mathew and Sankarnarayanan expected $`O(\sqrt n)`$ and asked for a proof ([Question 4.4](https://arxiv.org/pdf/2211.02540v3#page=17), Electron. J. Combin. 30(4), 2023, P4.37). As a first step they asked whether the number is $`o(n)`$ (Question 4.5).

**The exact order is $`\sqrt{n\log\log n}`$ for every rational $`\theta\in(0,1)`$.** So the answer to Question 4.4 is no, and the answer to Question 4.5 is yes.

- The upper bound uses only intersections of two and three sets. The examples satisfy the condition for any number of sets. So the same order holds for the paper's $`r`$-closed families with every $`r\ge3`$, with constants that depend only on $`\theta`$.
- A second theorem confirms a belief stated [on page 16 of the paper](https://arxiv.org/pdf/2211.02540v3#page=16). Families of *exceptional* sets, in which any two sets meet in $`\theta`$ times the larger set, have $`O(\sqrt n)`$ members.

## Where the double logarithm comes from

If every pair of sets meets in $`\theta`$ times the smaller set, then the sets have disjoint *petals*. Petals of $`m`$ different sizes need about $`m^2`$ points, which gives $`\sqrt n`$. To do better, a typical point has to lie in many petals at once.

Suppose a point lies in the petals of sets with sizes $`a_1\lt a_2\lt a_3\lt\dots`$. The petals of two such sets share $`\theta`$ times the difference of the sizes, and the condition on three sets makes these shared parts nested. A second-moment count then shows that the difference $`a_{k+1}-a_1`$ is roughly the square of $`a_k-a_1`$, measured in units of the smallest difference. So a typical point lies in $`O(\log\log n)`$ petals. A construction that glues copies of a smaller example along lines of an affine plane attains this rate.

## Scope

The constants are not optimised. The exact maxima in the paper's Problems 4.1 to 4.3, where sizes may repeat, stay open. So does the linear upper bound that is conjectured for families with a condition only on pairs of sets.

## Verification

**Lean status:** full.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3664) with Claude Opus 5.6.

The [proof](PROOF.md) is written and has passed [independent internal reviews](REVIEW.md). Theorems 1 and 2 are [proved in Lean](FORMALIZATION.md). A [finite check](check_construction.py) builds complete examples with up to 513 sets, tests all pairs and triples, and tests the lemmas of the upper bound on them. The proof does not use it. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/distinct-size-fractional-families/check_construction.py
```
