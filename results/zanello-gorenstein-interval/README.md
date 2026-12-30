# Zanello’s Gorenstein Interval Conjecture

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**The conjecture is false.** For every socle degree $`d\ge14`$ and every $`m\ge1`$ there are two Gorenstein Hilbert functions agreeing except at $`h_5=h_{d-5}`$ such that $`m`$ consecutive integers between the two values are impossible with the other entries fixed.

[Fabrizio Zanello’s Conjecture 1.1(ii)](https://arxiv.org/pdf/0705.0806#page=3) asks for interpolation at one symmetric pair in the Hilbert function of a standard graded Artinian Gorenstein algebra over a field of characteristic zero. The examples work over every such field. [Park, Stanley and Zanello](https://arxiv.org/pdf/1804.08745v2#page=6) proved interpolation through socle degree five. We do not determine the first socle degree where it fails.

## A missing value in socle degree 14

Let $`N_i(k)=\binom{k+i-1}{i}`$ for $`i\ge0`$ and zero for negative $`i`$. For $`0\le l\le13`$ put
```math
 C_l=N_l(39)-N_{l-3}(39)-N_{l-6}(38)+N_{l-6}(36),
 \qquad C_{14}=0.
```
Take the vector
```math
 a=(0,0,0,1,36,H,24,4,24,H,36,1,0,0,0)
```
and put $`h_l=C_l+C_{14-l}+a_l`$. Then $`H=28`$ and $`H=30`$ give Gorenstein Hilbert functions. The vector with $`H=29`$ is impossible.

## Why the gap survives

The [quartic gap theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/GAPS.md) gives ordinary level Hilbert functions $`(1,36,H,24,2)`$ with the same gap. To exclude every Gorenstein realization of the intermediate vector, we recover the level Hilbert function from the Gorenstein one.

1. The [initial drop lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-gorenstein-interval/RIGIDITY.md) forces a square-zero subspace in degree one. Removing its contribution and that of its dual leaves a smaller multiplication pairing.
2. The [transfer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-gorenstein-interval/PROOF.md) shows that the ranks of this pairing encode a level Hilbert function. It also constructs the Gorenstein algebra for each attainable level vector. Applied to quartics, it gives the result for all $`d\ge15`$.
3. In [degree 14](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-gorenstein-interval/OVERLAP.md) the two reflected copies of the level vector meet in the middle. A rank bound there and a growth bound on the number of variables exclude an extra contribution to the pairing.

The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-gorenstein-interval/AUDIT.md) distinguishes the initial drop and quartic inputs from the transfer.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) disproves the conjecture over every field. The separate observation on contractions assumes characteristic zero.
