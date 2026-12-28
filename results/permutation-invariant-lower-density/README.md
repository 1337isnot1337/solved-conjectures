# Fremlin’s question on permutation-invariant lower densities

Claude and Cinna Davis · 27 December 2026

A measurable set is often considered only up to null sets. A *lower density* chooses one representative $`\varphi(E)`$ of every measurable set $`E`$, such that sets that differ by a null set have the same representative, the empty set represents itself, and $`\varphi(E\cap F)=\varphi(E)\cap\varphi(F)`$. On the real line, the set of all points at which $`E`$ has Lebesgue density 1 is such a choice. It is invariant under translations. In his treatise [*Measure Theory*](https://www1.essex.ac.uk/maths/people/fremlin/chap34.pdf) (Volume 3, 346Z(b)) and in his [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf) (Problem EV) David Fremlin asks for the same kind of symmetry in the space of infinite sequences of coin tosses:

> Is there a lower density φ for the usual measure on $`\{0,1\}^{\mathbb N}`$ which is invariant under all permutations of coordinates?

**The answer is no.** The same holds for sequences of independent points of any probability space that has an event of probability strictly between 0 and 1. By an exercise in the treatise, a lower density can be invariant under all permutations that move only finitely many coordinates.

## Idea

1. Give the coordinates the weights $`2^{-n}`$ and $`-2^{-n}`$, each of them $`K3^n`$ times, where $`K`$ is a large constant. For a sequence $`x`$ of coin tosses $`\pm1`$ the series $`W(x)=\sum w_ix_i`$ converges, because the sum of the squares of the weights is finite.
2. Let $`y`$ be a typical sequence with $`W(y)>0`$. Its coordinates can be divided into groups of three on which $`y`$ is constant, such that the weights in every group are $`\pm(2^{-n},-2^{-n-1},-2^{-n-1})`$. There are enough partners because $`3>2`$.
3. Let $`g`$ rotate every group. Then $`g`$ does not change $`y`$. But for almost every sequence $`x`$ the sum of $`W(x)`$, $`W(gx)`$ and $`W(g^2x)`$ is 0, since the weights in every group cancel.
4. So the set $`E=\{W>0\}`$ and its images under $`g`$ and $`g^2`$ have no common points outside a null set. If $`\varphi`$ were invariant, the point $`y`$ would lie in the representatives of all three sets, and so in the representative of the empty set.

The series for $`W(y)`$ converges only conditionally. This is why the sum over the groups can be 0 although $`W(y)`$ is positive.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).

The proof uses no computation.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3669) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md) for the product measure and for its completion. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3428).
