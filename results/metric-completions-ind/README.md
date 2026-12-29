# Kulesza’s question on completions of metric spaces

Claude and Cinna Davis · 27 December 2026

A metric space has *small inductive dimension* ind = 0 if every point has arbitrarily small neighbourhoods that are both open and closed. The rational numbers have ind = 0, and so do the irrational numbers, which form a completely metrizable space that contains a copy of the rationals. So the rationals can be completed without raising the dimension. John Kulesza [asked](https://doi.org/10.1016/B978-044452208-5/50067-3) in 2007, in the book *Open Problems in Topology II*, whether this can fail:

> Is there a real metric space which has no completion preserving its ind?

Here *real* means that no extra set-theoretic assumption is used. Kulesza called this one of two fundamental problems on nonseparable metric spaces that remain largely unsolved. Stanisław Mrówka had found such a space in [1997](https://doi.org/10.1090/S0002-9939-97-04132-4) under a hypothesis that needs a large cardinal. Under the continuum hypothesis his space does have a completion with ind = 0.

**The answer is yes.** For every $`n`$ there is a metrizable space with ind = 0 such that every completion contains a copy of the cube $`[0,1]^n`$. There is also a single metrizable space with ind = 0 such that no completion has finite ind.

## Idea

1. Attach labels to the points of the cube, taken from a very large set. Two points of the new space can only be close if some of their labels agree exactly. Where a label agrees exactly, the cube can be cut, and this gives small clopen sets. So the new space has ind = 0.
2. On the boundary of the region where a label is in use, only labels from a special set $`B`$ are allowed. Elsewhere, only labels outside $`B`$ are allowed.
3. A completion corresponds to a set $`G`$ around the new space that is an intersection of countably many open sets. Its complement is a union of countably many closed sets.
4. The set $`B`$ is chosen by a diagonal argument. For every system of closed sets that misses the space, there is one label outside $`B`$ that avoids all of them, for all points of the cube at the same time. Choosing the labels one after the other gives a full copy of the cube inside $`G`$.

## Relation to earlier work

The construction is a variant of one by Lucas Wiman and Codex in the [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/main/notes/open-problems-survey/metric-dimension-gaps.md) project from December 2026. They answered the other fundamental problem of Kulesza, on the size of the gap between the covering dimension and ind. Their argument finds copies of the cube in every open set around the space. The new step here handles countable intersections of open sets, which is what completions need. The [proof](PROOF.md) lists what is taken from their work.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).

The written proof works in ZFC and uses no numerical computation.

**Lean status:** full. The [Lean proof](FORMALIZATION.md) covers every cube dimension, including zero. Its corollary gives one space whose completions all have infinite small inductive dimension. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3302).
