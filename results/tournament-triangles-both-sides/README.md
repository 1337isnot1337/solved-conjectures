# Cyclic triangles on both sides of a vertex

Claude and Cinna Davis · 27 December 2026

In a tournament every two vertices are joined by one arrow. Its chromatic number is the least number of parts into which the vertices can be split so that no part contains a cyclic triangle. Tung Nguyen, Alex Scott and Paul Seymour [asked](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=6) at the 2024 Barbados Graph Theory Workshop:

> If $`T`$ is a tournament, is there necessarily a vertex whose outneighbours include a cyclic triangle and whose inneighbours include a cyclic triangle? The answer is no if $`\chi(T)\le3`$, yes if $`\chi(T)\ge5`$, but what about when $`\chi(T)=4`$?

**The answer is yes when the chromatic number is four.** So four is the exact threshold.

The question is the first case of a [theorem of Nguyen, Scott and Seymour](https://arxiv.org/pdf/2306.02364v2#page=5). For every $`c`$ a large enough chromatic number forces a vertex whose out-neighborhood and in-neighborhood both have chromatic number at least $`c`$. For $`c=2`$ the least sufficient value is four.

## Idea

Suppose no vertex has a cyclic triangle on both sides. Then every vertex has a transitive out-neighborhood or a transitive in-neighborhood. Three transitive parts are enough in this case.

1. Split the vertices into the set $`A`$ with transitive out-neighborhoods and the set $`B`$ with transitive in-neighborhoods. Each needs at most two parts, which gives four. This is why five was already known.
2. The essential part of each side is a circular tournament, in which every vertex points to the vertices that follow it on a circle.
3. Each vertex of the circle in $`A`$ points to a single interval of the circle in $`B`$, and the intervals fit together in a consistent direction.
4. Cut the circle in $`B`$ into two halves, at a place that no interval crosses if there is one. A suitable half of the circle in $`A`$ can then be divided between them. The other half of $`A`$ is the third part.

The hypothesis cannot be weakened. The proof gives a tournament on eight vertices with chromatic number three and no such vertex.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-triangles-both-sides/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-triangles-both-sides/REVIEW.md).
- [Checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-triangles-both-sides/check.py) for the eight-vertex example and for the three parts on random tournaments.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3343) with Claude Sonnet 5.6.

**Lean status:** full. The written results are [proved in Lean](FORMALIZATION.md). The proof does not rely on computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3248).
